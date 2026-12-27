//! Division of numbers of any length (little-endian `u64` limbs), as GMP has it (its manual, "Division Algorithms"), with which Lean divides big
//! numbers; quotients and remainders are the same for every input (spec 010 FR2).
//!
//! - By one limb and by two, each limb of the quotient is found by two products with an inverse of the divisor instead of the processor's division (N. Möller
//!   and T. Granlund, "Improved division by invariant integers", IEEE Transactions on Computers 60, 2011). That what comes out is what Lean defines, for
//!   numbers of any length, is proved in `proofs/big-numbers`.
//! - By more limbs: schoolbook division (Knuth's algorithm D, `divrem_school`), which takes `n · (m − n)` limb products for an `m`-limb dividend and an
//!   `n`-limb divisor, and Burnikel and Ziegler's recursive division (C. Burnikel and J. Ziegler, "Fast Recursive Division", MPI-I-98-1-022, 1998) over
//!   the multiplication of [`mul_mag`], which takes a few multiplications of the quotient's size. lean4's tests/elab/lean_nat_gcd.lean divides a 25k-limb
//!   number by a 16.8k-limb one. A quotient of at least as many limbs as the divisor ([`divrem_blocks`]): the dividend is cut into blocks of the (padded,
//!   normalized) divisor's length and divided block by block, each step a two-blocks-by-one division ([`div_2n_1n`]) that recurses on halves. A shorter
//!   quotient ([`divrem_short_quotient`]): the quotient of the top limbs, as many as the quotient's, is the quotient or one above it; one multiplication by
//!   the whole divisor decides.

use super::{
    add_mag, add_to, bit_length, cmp_mag, mul, mul_mag, norm, shl_into, shl_mag, shr_mag, sub_mag,
    trim,
};
use core::cell::Cell;
use core::cmp::Ordering as Ord;
use core::hint::{cold_path, select_unpredictable};

// ----- By one limb -----

/// A number of this many limbs or more is divided by one limb two limbs at a time.
const PAIRS: usize = 8;

/// `⌊(β² − 1) / d⌋ − β` for a `d` whose top bit is set: the inverse by which [`div_2by1`] divides.
pub(super) fn reciprocal(d: u64) -> u64 {
    // (`β² − 1 − β·d`, whose quotient fits a limb)
    (((!d as u128) << 64 | u64::MAX as u128) / d as u128) as u64
}

/// `⌊(β³ − 1) / d⌋ − β²`, the lowest limb first, from the [`reciprocal`] `v` of `d`, which is its high limb: the inverse by which [`div_3by1`] divides.
fn reciprocal_of_pairs(d: u64, v: u64) -> [u64; 2] {
    // (what `β + v` times `d` leaves of `β² − 1`)
    let rest = !v.wrapping_mul(d);
    [div_2by1(rest, u64::MAX, d, v).0, v]
}

/// `(⌊(u1·β + u0) / d⌋, (u1·β + u0) mod d)` for a `d` whose top bit is set, `u1 < d` and the [`reciprocal`] `v` of `d`: two products in the place of a
/// division (N. Möller and T. Granlund, "Improved division by invariant integers", IEEE Transactions on Computers 60, 2011, Algorithm 4).
#[inline(always)]
pub(super) fn div_2by1(u1: u64, u0: u64, d: u64, v: u64) -> (u64, u64) {
    let (below, q) = u1.carrying_mul(v, u0);
    let q = q.wrapping_add(u1);
    let (more, r) = rest(u0, q, below, d);
    (q.wrapping_add(more), r)
}

/// The remainder that the quotient leaves, and how much larger that is than its estimate, whose lowest limb is `q` and which `below` is behind: it's the
/// same or one more, about as often, so that no branch may ask for it; and hardly ever two more.
#[inline(always)]
fn rest(u0: u64, q: u64, below: u64, d: u64) -> (u64, u64) {
    let r = u0.wrapping_sub(q.wrapping_add(1).wrapping_mul(d));
    let same = r > below;
    let r = select_unpredictable(same, r.wrapping_add(d), r);
    if r >= d {
        cold_path();
        return (u64::from(!same) + 1, r - d);
    }
    (u64::from(!same), r)
}

/// `(⌊u / d⌋, u mod d)` for `u = r·β² + u1·β + u0`, a `d` whose top bit is set, `r < d` and its [`reciprocal_of_pairs`]: [`div_2by1`] with `β²` for `β`
/// and `d·β` for `d` ("Single Limb Division" in GMP's manual). The two limbs take about the time of one, as their products don't wait for each other.
#[inline(always)]
fn div_3by1(r: u64, [u0, u1]: [u64; 2], d: u64, [v0, v1]: [u64; 2]) -> ([u64; 2], u64) {
    // `u1` times the inverse, and `u`: all that doesn't wait for `r`
    let (_, x1) = u1.carrying_mul(v0, 0);
    let (y1, y2) = u1.carrying_mul(v1, u0);
    let (x1, carry) = x1.overflowing_add(y1);
    let (x2, x3) = y2.carrying_add(u1, carry);
    // and `r` times the inverse
    let (below, y2) = r.carrying_mul(v0, x1);
    let (q0, q1) = r.carrying_mul_add(v1, y2, x2);
    let q1 = q1.wrapping_add(r).wrapping_add(u64::from(x3));
    let (more, r) = rest(u0, q0, below, d);
    let (q0, carry) = q0.overflowing_add(more);
    ([q0, q1.wrapping_add(u64::from(carry))], r)
}

/// Limb `i` of `a·2^s`, for the `n` limbs `a` and an `s` below 64: it has one more than `a`.
#[inline(always)]
fn shifted_limb(a: &impl Fn(usize) -> u64, n: usize, s: u32, i: usize) -> u64 {
    let below = if i > 0 { a(i - 1) } else { 0 };
    let own = if i < n { a(i) } else { 0 };
    own << s | below >> 1 >> (63 - s)
}

/// The remainder of the number of the `n` limbs `a` by a `d` above 0, whose quotient has `k` limbs as [`digits`] says. Each of these goes to `put`, from the
/// highest one down, when the limb of `a` in its place has been read, and all above it.
#[inline(always)]
fn by_limb(
    a: impl Fn(usize) -> u64,
    n: usize,
    k: usize,
    d: u64,
    mut put: impl FnMut(usize, u64),
) -> u64 {
    // both shifted for the divisor's top bit to be set
    let s = d.leading_zeros();
    let limb = |i| shifted_limb(&a, n, s, i);
    let d = d << s;
    let v = reciprocal(d);
    let mut r = limb(k);
    let mut i = k;
    if k >= PAIRS {
        let v = reciprocal_of_pairs(d, v);
        while i >= 2 {
            i -= 2;
            let q;
            (q, r) = div_3by1(r, [limb(i), limb(i + 1)], d, v);
            put(i + 1, q[1]);
            put(i, q[0]);
        }
    }
    while i > 0 {
        i -= 1;
        let q;
        (q, r) = div_2by1(r, limb(i), d, v);
        put(i, q);
    }
    r >> s
}

/// Divides `a` by a `d` above 0: the remainder. (Inline, for the compiler to find the inverse of a `d` that it knows.)
#[inline(always)]
pub(super) fn div_limb(a: &mut [u64], d: u64) -> u64 {
    let k = digits(a, &[d]);
    let cells = Cell::from_mut(a).as_slice_of_cells();
    let r = by_limb(
        |i| cells[i].get(),
        cells.len(),
        k,
        d,
        |i, q| cells[i].set(q),
    );
    if let Some(above) = a.get_mut(k) {
        *above = 0;
    }
    r
}

/// `a mod d`, for a `d` above 0.
pub fn rem_limb(a: &[u64], d: u64) -> u64 {
    by_limb(|i| a[i], a.len(), digits(a, &[d]), d, |_, _| {})
}

// ----- By two limbs and more -----

/// `high·β + low`
fn two(high: u64, low: u64) -> u128 {
    u128::from(high) << 64 | u128::from(low)
}

/// `⌊(β³ − 1) / d⌋ − β` for a `d` whose top bit is set: the inverse by which [`div_3by2`] divides (Möller and Granlund's Algorithm 6).
fn reciprocal_3by2(d: u128) -> u64 {
    let (d1, d0) = ((d >> 64) as u64, d as u64);
    // the largest `v` for which `(β + v)·d1 + d0` is below `β²`: that less `β² − β` is `p`,
    let mut v = reciprocal(d1);
    let (mut p, over) = d1.wrapping_mul(v).overflowing_add(d0);
    if over {
        v = v.wrapping_sub(1);
        if p >= d1 {
            v = v.wrapping_sub(1);
            p -= d1;
        }
        p = p.wrapping_sub(d1);
    }
    // and the largest one for which `(β + v)·d`, with `v·d0` in it, is below `β³`
    let t = u128::from(v) * u128::from(d0);
    let (p, over) = p.overflowing_add((t >> 64) as u64);
    if over {
        v = v.wrapping_sub(1);
        if two(p, t as u64) >= d {
            v = v.wrapping_sub(1);
        }
    }
    v
}

/// The quotient and the remainder of `u·β + u0` by a `d` whose top bit is set, for a `u` below `d` and the [`reciprocal_3by2`] `v` of `d` (Möller and
/// Granlund's Algorithm 5).
#[inline(always)]
fn div_3by2(u: u128, u0: u64, d: u128, v: u64) -> (u64, u128) {
    let (u2, u1, d1, d0) = ((u >> 64) as u64, u as u64, (d >> 64) as u64, d as u64);
    let (below, q) = u2.carrying_mul(v, u1);
    let q = q.wrapping_add(u2);
    // what the quotient `q + 1` leaves, modulo `β²`
    let r = two(u1.wrapping_sub(q.wrapping_mul(d1)), u0)
        .wrapping_sub(u128::from(q) * u128::from(d0))
        .wrapping_sub(d);
    // it's `q` about half of the time, so that no branch may ask for it, and hardly ever `q + 2`
    let same = (r >> 64) as u64 >= below;
    let r = r.wrapping_add(select_unpredictable(same, d, 0));
    let q = q.wrapping_add(u64::from(!same));
    if r >= d {
        cold_path();
        return (q.wrapping_add(1), r - d);
    }
    (q, r)
}

/// [`by_limb`] by a `d` of two limbs, the highest one not 0.
#[inline(always)]
fn by_two(
    a: impl Fn(usize) -> u64,
    n: usize,
    k: usize,
    d: u128,
    mut put: impl FnMut(usize, u64),
) -> u128 {
    let s = d.leading_zeros();
    let limb = |i| shifted_limb(&a, n, s, i);
    let d = d << s;
    let v = reciprocal_3by2(d);
    let mut r = two(limb(k + 1), limb(k));
    for i in (0..k).rev() {
        let q;
        (q, r) = div_3by2(r, limb(i), d, v);
        put(i, q);
    }
    r >> s
}

// ----- By more limbs -----

/// The quotient and the remainder of `a` by a `b` above 0.
pub fn divrem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let (mut q, mut r) = (vec![0; div_room(a, b)], vec![0; a.len().min(b.len())]);
    let (n, m) = divrem_mag_into(a, b, &mut q, &mut r);
    q.truncate(n);
    r.truncate(m);
    (q, r)
}

/// The most limbs that `a / b` can have.
pub fn div_room(a: &[u64], b: &[u64]) -> usize {
    (a.len() + 1).saturating_sub(b.len())
}

/// How many limbs the quotient of `a` by `b` has, or that and a 0 above them.
fn digits(a: &[u64], b: &[u64]) -> usize {
    match (a.last(), b.last()) {
        (Some(x), Some(y)) if a.len() >= b.len() => a.len() - b.len() + usize::from(x >= y),
        _ => 0,
    }
}

/// `a / b` for a `b` above 0 into `q` (at least [`div_room`] limbs, all 0): the result's length.
#[inline(never)]
pub fn div_mag_into(a: &[u64], b: &[u64], q: &mut [u64]) -> usize {
    let (n, k) = (a.len(), digits(a, b));
    let q = &mut q[..k];
    match *b {
        _ if k == 0 => return 0,
        [d] => {
            by_limb(|i| a[i], n, k, d, |i, x| q[i] = x);
        }
        [d0, d1] => {
            by_two(|i| a[i], n, k, two(d1, d0), |i, x| q[i] = x);
        }
        _ => {
            put(&divrem_long(a, b).0, q);
        }
    }
    norm(q).len()
}

/// `a % b` for a `b` above 0 into `r` (at least as long as the shorter one of them, all 0): the result's length.
#[inline(never)]
pub fn rem_mag_into(a: &[u64], b: &[u64], r: &mut [u64]) -> usize {
    let (n, k) = (a.len(), digits(a, b));
    if k == 0 {
        r[..n].copy_from_slice(a);
        return n;
    }
    let r = &mut r[..b.len()];
    match *b {
        [d] => r[0] = by_limb(|i| a[i], n, k, d, |_, _| {}),
        [d0, d1] => {
            let rest = by_two(|i| a[i], n, k, two(d1, d0), |_, _| {});
            (r[0], r[1]) = (rest as u64, (rest >> 64) as u64);
        }
        _ => {
            put(&divrem_long(a, b).1, r);
        }
    }
    norm(r).len()
}

/// [`div_mag_into`] and [`rem_mag_into`] at once: the lengths of both.
pub fn divrem_mag_into(a: &[u64], b: &[u64], q: &mut [u64], r: &mut [u64]) -> (usize, usize) {
    let (n, k) = (a.len(), digits(a, b));
    if k == 0 {
        r[..n].copy_from_slice(a);
        return (0, n);
    }
    let (q, r) = (&mut q[..k], &mut r[..b.len()]);
    match *b {
        [d] => r[0] = by_limb(|i| a[i], n, k, d, |i, x| q[i] = x),
        [d0, d1] => {
            let rest = by_two(|i| a[i], n, k, two(d1, d0), |i, x| q[i] = x);
            (r[0], r[1]) = (rest as u64, (rest >> 64) as u64);
        }
        _ => {
            let (quotient, rest) = divrem_long(a, b);
            put(&quotient, q);
            put(&rest, r);
        }
    }
    (norm(q).len(), norm(r).len())
}

/// Puts `a` into `out`, which is as long or longer.
fn put(a: &[u64], out: &mut [u64]) {
    out[..a.len()].copy_from_slice(a);
}

/// `(⌊a / b⌋, a mod b)` for a `b` of three limbs or more. Short divisors and short quotients divide by Knuth's
/// algorithm D ([`divrem_school`]); long ones by Burnikel and Ziegler's recursive division over
/// [`mul_mag`] ([`divrem_large`]), subquadratic as GMP's `mpz_tdiv_qr` is in Lean.
fn divrem_long(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if cmp_mag(a, b) == Ord::Less {
        return (Vec::new(), a.to_vec());
    }
    if subquadratic(a.len(), b.len()) {
        return divrem_large(a, b);
    }
    divrem_school(a, b)
}

/// Knuth's algorithm D for `a ≥ b` and a divisor of two limbs or more. Returns (quotient,
/// remainder).
fn divrem_school(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(b.len() >= 2 && cmp_mag(a, b) != Ord::Less);
    let n = b.len();
    let s = b[n - 1].leading_zeros();
    // both shifted for the divisor's top bit to be set, a short divisor without an allocation
    let (mut short, mut long) = ([0; BZ_THRESHOLD], Vec::new());
    let shifted: &mut [u64] = match short.get_mut(..n) {
        Some(b) => b,
        None => {
            long.resize(n, 0);
            &mut long
        }
    };
    shl_into(shifted, b, s);
    let b = &*shifted;
    let mut u = vec![0; a.len() + 1];
    u[a.len()] = shl_into(&mut u[..a.len()], a, s);
    let m = u.len() - n;
    let mut q = vec![0u64; m];
    let btop = b[n - 1];
    let bnext = b[n - 2];
    let v = reciprocal(btop);
    for j in (0..m).rev() {
        let (u2, u1, u0) = (u[j + n], u[j + n - 1], u[j + n - 2]);
        // D3: q̂ from the top two limbs (`u2 <= btop`), corrected by the next divisor limb
        let (mut qhat, mut rhat) = if u2 >= btop {
            (u64::MAX, u1 as u128 + btop as u128)
        } else {
            let (q, r) = div_2by1(u2, u1, btop, v);
            (q, r as u128)
        };
        while rhat < 1u128 << 64 && qhat as u128 * bnext as u128 > ((rhat << 64) | u0 as u128) {
            qhat -= 1;
            rhat += btop as u128;
        }
        // D4: u[j..=j+n] -= q̂ · b
        let above = mul::sub_mul(&mut u[j..j + n], b, qhat);
        if u2 < above {
            // D6: add back
            qhat -= 1;
            add_to(&mut u[j..j + n], b);
        }
        // (what is left is below `b`: no limb above it)
        q[j] = qhat;
    }
    trim(&mut q);
    u.truncate(n);
    let mut above = 0;
    if s > 0 {
        for x in u.iter_mut().rev() {
            (*x, above) = (*x >> s | above, *x << (64 - s));
        }
    }
    trim(&mut u);
    (q, u)
}

/// Divisors and quotients below this many limbs divide by Knuth's algorithm D, which is faster at
/// those sizes; it is also the recursion's base case.
pub(super) const BZ_THRESHOLD: usize = 56;

/// Whether [`divrem_large`] divides an `m`-limb dividend by an `n`-limb divisor (`m ≥ n`).
pub(super) fn subquadratic(m: usize, n: usize) -> bool {
    n >= BZ_THRESHOLD && m - n + 1 >= BZ_THRESHOLD
}

/// `⌊a / β^lo⌋ mod β^(hi − lo)`: limbs `lo..hi` of `a` (none past its end), without leading zeros.
fn limbs(a: &[u64], lo: usize, hi: usize) -> &[u64] {
    let hi = hi.min(a.len());
    if lo >= hi {
        return &[];
    }
    norm(&a[lo..hi])
}

/// `hi · β^k + lo` for `lo < β^k`.
fn join(hi: &[u64], k: usize, lo: &[u64]) -> Vec<u64> {
    debug_assert!(lo.len() <= k);
    if hi.is_empty() {
        return lo.to_vec();
    }
    let mut r = Vec::with_capacity(k + hi.len());
    r.extend_from_slice(lo);
    r.resize(k, 0);
    r.extend_from_slice(hi);
    r
}

/// `(⌊a / b⌋, a mod b)` for `a ≥ b` of [`subquadratic`] sizes.
pub(super) fn divrem_large(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if a.len() - b.len() + 1 < b.len() {
        divrem_short_quotient(a, b)
    } else {
        divrem_blocks(a, b)
    }
}

/// The paper's `RecursiveDivision` (§3) for a quotient of at least as many limbs as `b`: `b` is
/// shifted to `nb` limbs with its top bit set, where `nb = j · 2^k ≥ len(b)` halves `k` times
/// down to the base case (`j ≤ BZ_THRESHOLD`); `a` is shifted alike and cut into `t` blocks of
/// `nb` limbs, the top one below `b`, which are divided from the top, two blocks by one.
fn divrem_blocks(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let n = b.len();
    let m = (n / BZ_THRESHOLD + 1).next_power_of_two();
    let nb = n.div_ceil(m) * m;
    let sigma = nb * 64 - bit_length(b);
    let b = shl_mag(b, sigma);
    debug_assert!(b.len() == nb && b[nb - 1] >> 63 == 1);
    let a = shl_mag(a, sigma);
    // room for `a` and one more bit, so that the top block is below `b` (at least β^nb / 2)
    let t = ((bit_length(&a) + nb * 64) / (nb * 64)).max(2);
    let mut q = vec![0u64; (t - 1) * nb];
    let mut z = limbs(&a, (t - 2) * nb, t * nb).to_vec();
    let mut i = t - 2;
    loop {
        // z = [r, block i] with r below b: z < β^nb · b
        let (qi, ri) = div_2n_1n(&z, &b, nb);
        q[i * nb..i * nb + qi.len()].copy_from_slice(&qi);
        if i == 0 {
            trim(&mut q);
            return (q, shr_mag(&ri, sigma));
        }
        i -= 1;
        z = join(&ri, nb, limbs(&a, i * nb, (i + 1) * nb));
    }
}

/// `(⌊a / b⌋, a mod b)` for `b` of `n` limbs with its top bit set and `a < β^n · b` (the paper's
/// Algorithm 1, `RecursiveDivision2n1n`): the quotient's high and low halves, each by a
/// three-halves-by-two division.
fn div_2n_1n(a: &[u64], b: &[u64], n: usize) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(b.len() == n && b[n - 1] >> 63 == 1);
    if n % 2 == 1 || n < BZ_THRESHOLD {
        return if cmp_mag(a, b) == Ord::Less {
            (Vec::new(), a.to_vec())
        } else {
            divrem_school(a, b)
        };
    }
    let h = n / 2;
    // a = [a1, a2, a3, a4] in h-limb digits: [a1, a2, a3] = q1·b + r1, then [r1, a4] = q0·b + r
    let (q1, r1) = div_3n_2n(limbs(a, h, a.len()), b, h);
    let (q0, r) = div_3n_2n(&join(&r1, h, limbs(a, 0, h)), b, h);
    (join(&q1, h, &q0), r)
}

/// `(⌊a / b⌋, a mod b)` for `b` of `2n` limbs with its top bit set and `a < β^n · b` (the paper's
/// Algorithm 2, `RecursiveDivision3n2n`). With `a = [a1, a2, a3]` and `b = [b1, b2]` in `n`-limb
/// digits, the quotient `q̂` of `[a1, a2]` by `b1` (at most `β^n − 1`) is at least `⌊a / b⌋` and
/// at most two above it (Lemma 2, `b` normalized): `a − q̂·b`, computed as
/// `[r1, a3] − q̂·b2` with `r1 = [a1, a2] − q̂·b1`, is brought into `[0, b)` by adding `b`.
fn div_3n_2n(a: &[u64], b: &[u64], n: usize) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(b.len() == 2 * n);
    let (b2, b1) = (norm(&b[..n]), &b[n..]);
    // a < β^n · b puts a1 at or below b1
    let (mut q, r1) = if cmp_mag(limbs(a, 2 * n, a.len()), b1) == Ord::Less {
        div_2n_1n(limbs(a, n, a.len()), b1, n)
    } else {
        // a1 = b1: q̂ = β^n − 1 and [a1, a2] − q̂·b1 = a2 + b1
        (vec![u64::MAX; n], add_mag(limbs(a, n, 2 * n), b1))
    };
    let d = mul_mag(&q, b2);
    let mut r = join(&r1, n, limbs(a, 0, n));
    let mut steps = 0;
    while cmp_mag(&r, &d) == Ord::Less {
        r = add_mag(&r, b);
        q = sub_mag(&q, &[1]);
        steps += 1;
    }
    debug_assert!(steps <= 2, "Lemma 2: q̂ is at most two above the quotient");
    (q, sub_mag(&r, &d))
}

/// `(⌊a / b⌋, a mod b)` for a quotient of fewer limbs than `b`. With `b` shifted to have its top
/// bit set and `k` the shifted quotient's limb bound, `q̂`, the quotient of `a`'s top `2k − 1` limbs
/// by `b`'s top `k` limbs, is the quotient or one above it: with `a'`, `b'` those top limbs (`b'`
/// at least `β^k / 2`, `a' / b'` below `2β^(k−1)`), `q̂ − a / b ≤ a'/b' − a'/(b' + 1) < 4 / β`.
fn divrem_short_quotient(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let s = b[b.len() - 1].leading_zeros() as usize;
    let (a, b) = (shl_mag(a, s), shl_mag(b, s));
    let (n, k) = (b.len(), a.len() - b.len() + 1);
    let (q, r) = if k >= n {
        // the shift added a limb to `a`
        divrem_blocks(&a, &b)
    } else {
        let p = n - k;
        let mut q = divrem_mag(&a[p..], &b[p..]).0;
        let mut qb = mul_mag(&q, &b);
        let mut steps = 0;
        while cmp_mag(&qb, &a) == Ord::Greater {
            qb = sub_mag(&qb, &b);
            q = sub_mag(&q, &[1]);
            steps += 1;
        }
        debug_assert!(steps <= 1, "the top limbs' quotient is at most one above");
        let r = sub_mag(&a, &qb);
        (q, r)
    };
    (q, shr_mag(&r, s))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    /// spec 010 FR2: the Algorithm D refinements (limb borrow chains) and the single-limb path keep `a = q·b + r` with `r < b`.
    #[test]
    fn divrem_identity() {
        let mut rng = Random::new(0x9e3779b97f4a7c15);
        for _ in 0..4000 {
            let (n, m) = (1 + rng.below(24), 1 + rng.below(12));
            let (a, b) = (some_mag(&mut rng, n), some_mag(&mut rng, m));
            let (q, r) = divrem_mag(&a, &b);
            assert_eq!(cmp_mag(&r, &b), Ord::Less, "remainder below divisor");
            assert_eq!(add_mag(&mul_mag(&q, &b), &r), a, "a = q·b + r");
        }
    }

    /// spec 010 FR2, spec 014 FR92: the quotient and the remainder by one limb are those of the compiler's 128-bit division, a limb after the other: for
    /// numbers of no limb up to some more than from how many on two are taken at once, and divisors with any number of zeros above, powers of two and
    /// numbers beside them, and the largest ones.
    #[test]
    fn remainders_by_a_limb() {
        let mut rng = Random::new(0x3f84d5b5b5470917);
        for i in 0..40_000 {
            let n = rng.below(PAIRS + 6);
            let a = some_mag(&mut rng, n);
            let d = match i % 5 {
                0 => u64::MAX - rng.below(3),
                1 => 1 << rng.below(64),
                2 => (1 << rng.below(64)) + 1,
                3 => u64::MAX >> rng.below(64),
                _ => (rng.bits() >> rng.below(64)).max(1),
            };
            let (mut q, mut rest) = (a.clone(), 0);
            for x in q.iter_mut().rev() {
                let two = u128::from(rest) << 64 | u128::from(*x);
                *x = (two / u128::from(d)) as u64;
                rest = (two % u128::from(d)) as u64;
            }
            let mut by_limb = a.clone();
            assert_eq!(div_limb(&mut by_limb, d), rest, "{a:x?} by {d:x}");
            assert_eq!(by_limb, q, "{a:x?} by {d:x}");
            assert_eq!(rem_limb(&a, d), rest, "{a:x?} by {d:x}");
        }
    }

    /// A magnitude of exactly `len` limbs (top limb nonzero), random or with runs of
    /// all-ones and zero limbs, which reach the corner cases of the quotient estimates.
    fn some_mag(r: &mut Random, len: usize) -> Vec<u64> {
        let style = r.bits() % 4;
        let mut v: Vec<u64> = (0..len)
            .map(|_| match (style, r.bits() % 8) {
                (0, _) => r.bits(),
                (1, 0..=5) => u64::MAX,
                (2, 0..=3) => 0,
                (_, 0) => 0,
                (_, 1) => u64::MAX,
                (_, 2) => 1u64 << (r.bits() % 64),
                _ => r.bits(),
            })
            .collect();
        if len > 0 {
            // a top limb with any number of leading zeros
            let top = r.bits() >> (r.bits() % 64);
            v[len - 1] = top.max(1);
        }
        v
    }

    fn check(a: &[u64], b: &[u64]) {
        let expected = if cmp_mag(a, b) == Ord::Less {
            (Vec::new(), a.to_vec())
        } else {
            divrem_school(a, b)
        };
        assert_eq!(
            divrem_mag(a, b),
            expected,
            "{} by {} limbs",
            a.len(),
            b.len()
        );
    }

    /// spec 010 FR2: both recursive paths (long and short quotients) give algorithm D's quotient
    /// and remainder, at and around the threshold, the block size and its halvings.
    #[test]
    fn recursive_division_matches_schoolbook() {
        let mut rng = Random::new(0x243f6a8885a308d3);
        for &n in &[55, 56, 57, 64, 111, 112, 113, 128, 192, 193, 300, 513] {
            for &extra in &[0, 1, 54, 55, 56, 57, 100, 255, 256, 600] {
                for _ in 0..3 {
                    let b = some_mag(&mut rng, n);
                    let a = some_mag(&mut rng, n + extra);
                    check(&a, &b);
                }
            }
            for _ in 0..4 {
                let b = some_mag(&mut rng, n);
                let len = n + n / 2 + rng.below(3 * n);
                let a = some_mag(&mut rng, len);
                check(&a, &b);
            }
        }
    }

    /// spec 010 FR2: dividends built as `q·b + r` divide back into `q` and `r`, for sizes where
    /// algorithm D would be slow, and for the extreme quotients and remainders (`β^k − 1`,
    /// `b − 1`, all-ones divisors) that take the estimates' `a1 = b1` and correction branches.
    #[test]
    fn recursive_division_recovers_quotient_and_remainder() {
        let mut rng = Random::new(0x13198a2e03707344);
        let mut cases: Vec<(Vec<u64>, Vec<u64>, Vec<u64>)> = Vec::new();
        for &(qn, n) in &[
            (56, 56),
            (96, 96),
            (97, 191),
            (700, 900),
            (1500, 1100),
            (3000, 2000),
            (2100, 4100),
            (100, 2500),
        ] {
            for _ in 0..2 {
                let b = some_mag(&mut rng, n);
                let q = some_mag(&mut rng, qn);
                // fewer limbs than b: below it
                let len = rng.below(n);
                let r = some_mag(&mut rng, len);
                cases.push((q, b, r));
            }
            let ones = |k: usize| vec![u64::MAX; k];
            let b = ones(n);
            let b1 = sub_mag(&b, &[1]);
            cases.push((ones(qn), b.clone(), b1.clone()));
            cases.push((ones(qn), some_mag(&mut rng, n), Vec::new()));
            let mut top = vec![0u64; n];
            top[n - 1] = 1;
            cases.push((ones(qn), top.clone(), sub_mag(&top, &[1])));
            cases.push((some_mag(&mut rng, qn), top, vec![7]));
        }
        for (q, b, r) in cases {
            let r = if cmp_mag(&r, &b) == Ord::Less {
                r
            } else {
                sub_mag(&b, &[1])
            };
            let a = add_mag(&mul_mag(&q, &b), &r);
            let (q2, r2) = divrem_mag(&a, &b);
            assert!(q2 == q && r2 == r, "{} by {} limbs", a.len(), b.len());
        }
    }

    /// spec 010 FR2: the three-halves-by-two step's `a1 = b1` branch (`q̂ = β^n − 1`) and its
    /// corrections give algorithm D's quotient and remainder.
    #[test]
    fn three_halves_by_two_with_equal_top_digits() {
        let n = 96;
        let b = vec![u64::MAX; 2 * n];
        // a = b·β^n − 1: a1 = b1, quotient β^n − 1, remainder b − 1
        let a = sub_mag(&join(&b, n, &[]), &[1]);
        assert_eq!(div_3n_2n(&a, &b, n), (vec![u64::MAX; n], sub_mag(&b, &[1])));
        let mut rng = Random::new(0xa4093822299f31d0);
        for _ in 0..200 {
            let mut b = some_mag(&mut rng, 2 * n);
            b[2 * n - 1] |= 1 << 63;
            // a = [b1, a2, a3] with a2 < b2, so that a < β^n · b
            let b2 = norm(&b[..n]).to_vec();
            if b2.is_empty() {
                continue;
            }
            let len = rng.below(b2.len() + 1);
            let mut a2 = some_mag(&mut rng, len);
            if cmp_mag(&a2, &b2) != Ord::Less {
                a2 = sub_mag(&b2, &[1]);
            }
            let a3 = some_mag(&mut rng, n);
            let a = join(&join(&b[n..], n, &a2), n, norm(&a3));
            assert_eq!(div_3n_2n(&a, &b, n), divrem_school(&a, &b));
        }
    }

    /// spec 010 FR2: the inverse of two limbs is the largest `v` for which `(β + v)·d` is below `β³`, and the division by it is right for the largest numbers below
    /// each divisor, too.
    #[test]
    fn three_limbs_by_two() {
        let mut rng = Random::new(0xa4093822299f31d0);
        let limb = |rng: &mut Random| match rng.below(5) {
            0 => 0,
            1 => u64::MAX,
            2 => 1 << rng.below(64),
            3 => u64::MAX << rng.below(64),
            _ => rng.bits(),
        };
        let below_cube = |x: &[u64]| x.len() <= 3;
        for _ in 0..200_000 {
            let high = limb(&mut rng) | 1 << 63;
            let low = match rng.below(4) {
                // (the inverse's first estimate is wrong by the high limb exactly)
                0 => high.wrapping_sub(high.wrapping_mul(reciprocal(high))),
                _ => limb(&mut rng),
            };
            let d = [low, high];
            let wide = two(d[1], d[0]);
            let v = reciprocal_3by2(wide);
            assert!(below_cube(&mul_mag(&[v, 1], &d)), "{d:x?}");
            assert!(!below_cube(&mul_mag(&add_mag(&[v, 1], &[1]), &d)), "{d:x?}");
            let u = match rng.below(3) {
                0 => wide - 1 - u128::from(rng.below(3u64)),
                _ => two(limb(&mut rng), limb(&mut rng)) % wide,
            };
            let u0 = limb(&mut rng);
            let (q, r) = div_3by2(u, u0, wide, v);
            assert!(r < wide);
            let r = [r as u64, (r >> 64) as u64];
            let u = [u0, u as u64, (u >> 64) as u64];
            assert_eq!(add_mag(&mul_mag(norm(&[q]), &d), norm(&r)), norm(&u));
        }
    }
}
