//! Arithmetic on the magnitudes of big numbers: little-endian `u64` limbs without leading zeros
//! (zero has none). Compiled code, the terms, the kernel and `Meta` compute with it, most of them by the
//! numbers of [`number`](crate::number) (spec 014 FR92). Lean computes with GMP in all of them; the
//! results are the same for every input (spec 010 FR2).

use core::cmp::Ordering as Ord;

mod bits;
mod decimal;
mod div;
mod gcd;
mod mul;
mod ntt;
mod pow_mod;
mod sqrt;

pub use bits::{
    append_into, bits_at, count_ones, digits_by_bits, extract_into, keep_low, limbs_for,
    low_mag_into, neg_low, not_low, ones_above, reverse_into, shl_low_into, sub_low_into,
    trailing_zeros,
};
pub use decimal::{decimal_room, from_decimal, from_decimal_into, to_decimal, word_from_decimal};
pub use gcd::{gcd_mag, gcd_wide, gcd_words};
pub use pow_mod::pow_mod_mag;
pub use sqrt::{sqrt_mag, sqrt_mag_into};

/// Takes the leading zero limbs off.
#[inline]
pub fn trim(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

/// `s` without its leading zero limbs.
fn norm(s: &[u64]) -> &[u64] {
    let mut n = s.len();
    while n > 0 && s[n - 1] == 0 {
        n -= 1;
    }
    &s[..n]
}

/// The order of two magnitudes.
pub fn cmp_mag(a: &[u64], b: &[u64]) -> Ord {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ord::Equal
}

/// A number of at most `n` limbs that `f` writes into the room it's given, which has only zeros, and of which it says how many limbs it takes:
/// each function here is one that writes into room that its caller has, and what gives a `Vec` takes the room for it once.
fn made(n: usize, f: impl FnOnce(&mut [u64]) -> usize) -> Vec<u64> {
    let mut r = vec![0; n];
    let n = f(&mut r);
    r.truncate(n);
    r
}

pub fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().max(b.len()) + 1, |r| add_mag_into(a, b, r))
}

/// [`add_mag`] into `out` (at least `max(a, b) + 1` limbs): the result's length.
pub fn add_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let n = a.len();
    if sum(&mut out[..n], a, b) {
        out[n] = 1;
        return n + 1;
    }
    n
}

/// `a - b`, requires `a >= b`.
pub fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len(), |r| sub_mag_into(a, b, r))
}

/// [`sub_mag`] into `out` (at least `a.len()` limbs), `a >= b`: the result's length, without
/// leading zeros.
pub fn sub_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let out = &mut out[..a.len()];
    difference(out, a, b);
    norm(out).len()
}

/// [`sub_mag_into`] for any two numbers: none where `b` is the larger one.
#[inline]
pub fn try_sub_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> Option<usize> {
    if b.len() > a.len() {
        return None;
    }
    let out = &mut out[..a.len()];
    let less = difference(out, a, b);
    (!less).then(|| norm(out).len())
}

/// So many limbs a turn of the loops below takes: what goes from one limb to the next stays in the processor's flag within a turn, and has to be
/// kept for the next one. (What a number has beside whole turns goes by itself first, and up to three turns of four.)
const TURN: usize = 16;

/// `r[i] = step(a[i], b[i], what came from below)` for slices of one length, from the lowest limb up: what goes above the last one. `step` is
/// `u64::carrying_add` or `u64::borrowing_sub`.
#[inline(always)]
fn row(r: &mut [u64], a: &[u64], b: &[u64], step: impl Fn(u64, u64, bool) -> (u64, bool)) -> bool {
    let k = r.len() % TURN;
    let ((r_low, r), (a_low, a), (b_low, b)) = (r.split_at_mut(k), a.split_at(k), b.split_at(k));
    let above = turns::<4>(r_low, a_low, b_low, false, &step);
    turns::<TURN>(r, a, b, above, &step)
}

/// [`row`], in turns of `N` limbs, for what comes from below them.
#[inline(always)]
fn turns<const N: usize>(
    r: &mut [u64],
    a: &[u64],
    b: &[u64],
    mut above: bool,
    step: &impl Fn(u64, u64, bool) -> (u64, bool),
) -> bool {
    let k = r.len() % N;
    let ((r_low, r), (a_low, a), (b_low, b)) = (r.split_at_mut(k), a.split_at(k), b.split_at(k));
    for ((r, &a), &b) in r_low.iter_mut().zip(a_low).zip(b_low) {
        (*r, above) = step(a, b, above);
    }
    let turns = r.as_chunks_mut::<N>().0.iter_mut();
    for ((r, a), b) in turns.zip(a.as_chunks::<N>().0).zip(b.as_chunks::<N>().0) {
        for i in 0..N {
            (r[i], above) = step(a[i], b[i], above);
        }
    }
    above
}

/// [`row`] for an `r` that is `a` itself.
#[inline(always)]
fn row_to(r: &mut [u64], b: &[u64], step: impl Fn(u64, u64, bool) -> (u64, bool)) -> bool {
    let k = r.len() % TURN;
    let ((r_low, r), (b_low, b)) = (r.split_at_mut(k), b.split_at(k));
    let above = turns_to::<4>(r_low, b_low, false, &step);
    turns_to::<TURN>(r, b, above, &step)
}

/// [`turns`] for an `r` that is `a` itself.
#[inline(always)]
fn turns_to<const N: usize>(
    r: &mut [u64],
    b: &[u64],
    mut above: bool,
    step: &impl Fn(u64, u64, bool) -> (u64, bool),
) -> bool {
    let k = r.len() % N;
    let ((r_low, r), (b_low, b)) = (r.split_at_mut(k), b.split_at(k));
    for (r, &b) in r_low.iter_mut().zip(b_low) {
        (*r, above) = step(*r, b, above);
    }
    let turns = r.as_chunks_mut::<N>().0.iter_mut();
    for (r, b) in turns.zip(b.as_chunks::<N>().0) {
        for i in 0..N {
            (r[i], above) = step(r[i], b[i], above);
        }
    }
    above
}

/// `r = step(a, 1)` where `above` says so, and on for as long as something goes above; the limbs past that are those of `a`. What goes above the last
/// one. `step` is `u64::overflowing_add` or `u64::overflowing_sub`.
#[inline(always)]
fn row_up(
    r: &mut [u64],
    a: &[u64],
    mut above: bool,
    step: impl Fn(u64, u64) -> (u64, bool),
) -> bool {
    let mut n = 0;
    while above && n < a.len() {
        (r[n], above) = step(a[n], 1);
        n += 1;
    }
    if n < a.len() {
        r[n..].copy_from_slice(&a[n..]);
    }
    above
}

/// [`row_up`] for an `r` that is `a` itself.
#[inline(always)]
fn row_up_to(r: &mut [u64], mut above: bool, step: impl Fn(u64, u64) -> (u64, bool)) -> bool {
    for r in r {
        if !above {
            break;
        }
        (*r, above) = step(*r, 1);
    }
    above
}

/// `r = a + b` of the length of `r`, that of `a`, for a `b` no longer: the carry out of it.
#[inline(always)]
fn sum(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let (r, r_high) = r.split_at_mut(b.len());
    let (a, a_high) = a.split_at(b.len());
    let carry = row(r, a, b, u64::carrying_add);
    row_up(r_high, a_high, carry, u64::overflowing_add)
}

/// `r += a`, for an `r` at least as long as `a`: the carry out of it.
#[inline(always)]
fn add_to(r: &mut [u64], a: &[u64]) -> bool {
    let (r, high) = r.split_at_mut(a.len());
    let carry = row_to(r, a, u64::carrying_add);
    row_up_to(high, carry, u64::overflowing_add)
}

/// `r -= a`, for an `r` at least as long as `a`: the borrow out of it.
#[inline(always)]
fn sub_from(r: &mut [u64], a: &[u64]) -> bool {
    let (r, high) = r.split_at_mut(a.len());
    let borrow = row_to(r, a, u64::borrowing_sub);
    row_up_to(high, borrow, u64::overflowing_sub)
}

/// `r = a - b` of the length of `r`, that of `a`, for a `b` no longer: the borrow out of it.
#[inline(always)]
fn difference(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let (r, r_high) = r.split_at_mut(b.len());
    let (a, a_high) = a.split_at(b.len());
    let borrow = row(r, a, b, u64::borrowing_sub);
    row_up(r_high, a_high, borrow, u64::overflowing_sub)
}

/// `r = -r`, modulo a power of `β`.
fn negate(r: &mut [u64]) {
    let mut carry = true;
    for r in r {
        (*r, carry) = (!*r).overflowing_add(u64::from(carry));
    }
}

/// `r += x·β^at`, for an `x` whose limbs past the end of `r` are 0.
pub fn add_at(r: &mut [u64], at: usize, x: &[u64]) {
    let r = &mut r[at..];
    let (x, past) = x.split_at(x.len().min(r.len()));
    debug_assert!(past.iter().all(|&x| x == 0));
    let carry = add_to(r, x);
    debug_assert!(!carry);
}

/// [`mul_mag`] into `out` (at least `a.len() + b.len()` limbs): the result's length, without
/// leading zeros. Nothing is allocated for a short number.
pub fn mul_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if b.is_empty() {
        return 0;
    }
    let out = &mut out[..a.len() + b.len()];
    mul::product_into(out, a, b);
    norm(out).len()
}

/// `a · b`.
pub fn mul_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    mul::product(a, b)
}

/// Divides by a single nonzero limb; returns (quotient, remainder).
pub fn divrem_limb(a: &[u64], d: u64) -> (Vec<u64>, u64) {
    let mut q = a.to_vec();
    let r = div_limb(&mut q, d);
    trim(&mut q);
    (q, r)
}

/// Divides `a` by a nonzero limb; the remainder. The divisor is normalized so that each step is a
/// [`div_2by1`] by its reciprocal.
fn div_limb(a: &mut [u64], d: u64) -> u64 {
    let s = d.leading_zeros();
    let d = d << s;
    let v = reciprocal(d);
    // the limbs of `a << s`, top one first (it is below `d`, so its quotient limb is zero)
    let mut r = match a.last() {
        Some(top) if s > 0 => top >> (64 - s),
        _ => 0,
    };
    for i in (0..a.len()).rev() {
        let below = if s > 0 && i > 0 {
            a[i - 1] >> (64 - s)
        } else {
            0
        };
        (a[i], r) = div_2by1(r, a[i] << s | below, d, v);
    }
    r >> s
}

/// `a mod d` for a nonzero limb `d`: [`divrem_limb`]'s steps, without a quotient.
pub fn rem_limb(a: &[u64], d: u64) -> u64 {
    let s = d.leading_zeros();
    let dn = d << s;
    let v = reciprocal(dn);
    let Some(&top) = a.last() else {
        return 0;
    };
    // the limbs of `a << s`, top one first
    if s == 0 {
        let r = a
            .iter()
            .rev()
            .fold(0, |r, &limb| div_2by1(r, limb, dn, v).1);
        return r;
    }
    let (mut r, mut above) = (top >> (64 - s), top << s);
    for &limb in a.iter().rev().skip(1) {
        r = div_2by1(r, above | (limb >> (64 - s)), dn, v).1;
        above = limb << s;
    }
    div_2by1(r, above, dn, v).1 >> s
}

/// `⌊(β² − 1) / d⌋ − β` for a normalized `d` (top bit set): the reciprocal [`div_2by1`] uses.
fn reciprocal(d: u64) -> u64 {
    // (`β² − 1 − β·d`, whose quotient fits a limb)
    (((!d as u128) << 64 | u64::MAX as u128) / d as u128) as u64
}

/// `(⌊(u1·β + u0) / d⌋, (u1·β + u0) mod d)` for a normalized `d` and `u1 < d`, by the
/// precomputed reciprocal `v` (Möller and Granlund, "Improved division by invariant integers",
/// Algorithm 4): two multiplications instead of a 128-bit division.
fn div_2by1(u1: u64, u0: u64, d: u64, v: u64) -> (u64, u64) {
    let q = (v as u128 * u1 as u128).wrapping_add(((u1 as u128) << 64) | u0 as u128);
    let mut q1 = ((q >> 64) as u64).wrapping_add(1);
    let q0 = q as u64;
    let mut r = u0.wrapping_sub(q1.wrapping_mul(d));
    if r > q0 {
        q1 = q1.wrapping_sub(1);
        r = r.wrapping_add(d);
    }
    if r >= d {
        q1 += 1;
        r -= d;
    }
    (q1, r)
}

/// `(⌊a / b⌋, a mod b)`; `b` nonzero. Short divisors and short quotients divide by Knuth's
/// algorithm D ([`divrem_school`]); long ones by Burnikel and Ziegler's recursive division over
/// [`mul_mag`] ([`div`]), subquadratic as GMP's `mpz_tdiv_qr` is in Lean.
pub fn divrem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if cmp_mag(a, b) == Ord::Less {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let (q, r) = divrem_limb(a, b[0]);
        return (q, if r == 0 { Vec::new() } else { vec![r] });
    }
    if div::subquadratic(a.len(), b.len()) {
        return div::divrem_large(a, b);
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
    let (mut short, mut long) = ([0; div::BZ_THRESHOLD], Vec::new());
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

/// `r = a·2^k` for `k < 64` and an `r` as long as `a`: the bits that go above it.
fn shl_into(r: &mut [u64], a: &[u64], k: u32) -> u64 {
    let (Some((&first, high)), Some(&last)) = (a.split_first(), a.last()) else {
        return 0;
    };
    if k == 0 {
        r.copy_from_slice(a);
        return 0;
    }
    r[0] = first << k;
    for ((r, &x), &below) in r[1..].iter_mut().zip(high).zip(a) {
        *r = x << k | below >> (64 - k);
    }
    last >> (64 - k)
}

/// `r = ⌊a / 2^k⌋` for `k < 64` and an `r` as long as `a`.
fn shr_into(r: &mut [u64], a: &[u64], k: u32) {
    let Some((&last, low)) = a.split_last() else {
        return;
    };
    if k == 0 {
        return r.copy_from_slice(a);
    }
    for ((r, &x), &above) in r.iter_mut().zip(low).zip(&a[1..]) {
        *r = x >> k | above << (64 - k);
    }
    r[low.len()] = last >> k;
}

/// `a · 2^k`.
pub fn shl_mag(a: &[u64], k: usize) -> Vec<u64> {
    made(shl_room(a, k), |r| shl_mag_into(a, k, r))
}

/// The most limbs that [`shl_mag`] can have.
pub fn shl_room(a: &[u64], k: usize) -> usize {
    if a.is_empty() {
        0
    } else {
        a.len() + k.div_ceil(64)
    }
}

/// [`shl_mag`] into `out` (at least [`shl_room`] limbs, all 0): the result's length.
pub fn shl_mag_into(a: &[u64], k: usize, out: &mut [u64]) -> usize {
    if a.is_empty() {
        return 0;
    }
    let (w, n) = (k / 64, k / 64 + a.len());
    let above = shl_into(&mut out[w..n], a, (k % 64) as u32);
    if above == 0 {
        return n;
    }
    out[n] = above;
    n + 1
}

/// `⌊a / 2^k⌋`.
pub fn shr_mag(a: &[u64], k: usize) -> Vec<u64> {
    made(a.len().saturating_sub(k / 64), |r| shr_mag_into(a, k, r))
}

/// [`shr_mag`] into `out` (at least the limbs of `a` that a shift by whole limbs leaves): the result's length.
pub fn shr_mag_into(a: &[u64], k: usize, out: &mut [u64]) -> usize {
    let a = a.get(k / 64..).unwrap_or_default();
    let out = &mut out[..a.len()];
    shr_into(out, a, (k % 64) as u32);
    norm(out).len()
}

/// `a &&& b`
pub fn and_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().min(b.len()), |r| and_mag_into(a, b, r))
}

/// [`and_mag`] into `out` (at least as long as the shorter one): the result's length.
pub fn and_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let out = &mut out[..a.len().min(b.len())];
    for ((r, a), b) in out.iter_mut().zip(a).zip(b) {
        *r = a & b;
    }
    norm(out).len()
}

/// `a ||| b`
pub fn or_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().max(b.len()), |r| or_mag_into(a, b, r))
}

/// [`or_mag`] into `out` (at least as long as the longer one): the result's length.
pub fn or_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    of_both(a, b, out, |a, b| a | b)
}

/// `a ^^^ b`
pub fn xor_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().max(b.len()), |r| xor_mag_into(a, b, r))
}

/// [`xor_mag`] into `out` (at least as long as the longer one): the result's length.
pub fn xor_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    of_both(a, b, out, |a, b| a ^ b)
}

/// `f` of the limbs of `a` and `b` into `out`, for an `f` that gives `x` of `x` and 0: the longer one's own limbs above those that both have.
#[inline(always)]
fn of_both(a: &[u64], b: &[u64], out: &mut [u64], f: impl Fn(u64, u64) -> u64) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let out = &mut out[..a.len()];
    let (low, high) = out.split_at_mut(b.len());
    for ((r, &a), &b) in low.iter_mut().zip(a).zip(b) {
        *r = f(a, b);
    }
    high.copy_from_slice(&a[b.len()..]);
    norm(out).len()
}

/// The bits of `a`, 0 for zero.
pub fn bit_length(a: &[u64]) -> usize {
    match a.last() {
        None => 0,
        Some(&top) => (a.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
    }
}

/// Whether bit `i` of `a` is set: none is past its end.
pub fn bit(a: &[u64], i: usize) -> bool {
    a.get(i / 64).is_some_and(|l| l >> (i % 64) & 1 == 1)
}

/// `base ^ e`, zero to the zeroth power being one, as in Lean.
pub fn pow_mag(base: &[u64], e: usize) -> Vec<u64> {
    made(pow_room(base, e), |out| pow_mag_into(base, e, out))
}

/// The most limbs that [`pow_mag`] can have.
pub fn pow_room(base: &[u64], e: usize) -> usize {
    match log2_exact(base) {
        Some(k) => k * e / 64 + 1,
        // (at least one, for a number to the zeroth power)
        None => (bit_length(base) * e).div_ceil(64).max(1),
    }
}

/// [`pow_mag`] into `out` (at least [`pow_room`] limbs, all 0): the result's length. The powers of two are taken out, however big, and come back as a shift;
/// what's odd is squared from the top bit of `e` on, so that every other product is one by the base, and each product takes the room of the one
/// before the last (as GMP's `mpz_pow_ui` does: "Powering Algorithms" in its manual).
pub fn pow_mag_into(base: &[u64], e: usize, out: &mut [u64]) -> usize {
    let base = norm(base);
    if base.is_empty() || e == 0 {
        out[0] = u64::from(e == 0);
        return usize::from(e == 0);
    }
    let twos = twos(base);
    let odd = shr_mag(base, twos);
    if odd == [1] {
        return shl_mag_into(&odd, twos * e, out);
    }
    // (a power of the odd part, and a product of two that's to be one of them, whose lengths make at most two limbs more than it has)
    let room = bit_length(&odd) * e / 64 + 3;
    let (mut few, mut more);
    let (mut r, mut next) = match room {
        0..=32 => {
            few = [0; 64];
            few.split_at_mut(32)
        }
        _ => {
            more = vec![0; 2 * room];
            more.split_at_mut(room)
        }
    };
    // `r = odd^(e >> i)`, in two words for as long as these hold it
    let mut i = e.ilog2();
    let mut n = odd.len();
    match *odd {
        [x] => {
            let mut p = u128::from(x);
            while i > 0
                && let Some(square) = p.checked_mul(p)
                && let Some(q) =
                    square.checked_mul(if e >> (i - 1) & 1 == 1 { x.into() } else { 1 })
            {
                (p, i) = (q, i - 1);
            }
            (r[0], r[1]) = (p as u64, (p >> 64) as u64);
            n = if r[1] == 0 { 1 } else { 2 };
        }
        _ => r[..n].copy_from_slice(&odd),
    }
    while i > 0 {
        i -= 1;
        n = mul_mag_into(&r[..n], &r[..n], next);
        core::mem::swap(&mut r, &mut next);
        if e >> i & 1 == 1 {
            n = mul_mag_into(&r[..n], &odd, next);
            core::mem::swap(&mut r, &mut next);
        }
    }
    shl_mag_into(&r[..n], twos * e, out)
}

/// How often two divides `a`, which isn't 0.
fn twos(a: &[u64]) -> usize {
    let zeros = a.iter().take_while(|&&x| x == 0).count();
    64 * zeros + a[zeros].trailing_zeros() as usize
}

/// `k` where `a` is `2^k`.
pub fn log2_exact(a: &[u64]) -> Option<usize> {
    let (top, low) = a.split_last()?;
    let is = top.is_power_of_two() && low.iter().all(|&x| x == 0);
    is.then(|| 64 * low.len() + top.trailing_zeros() as usize)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    /// A magnitude of up to `max` limbs, with runs of all-ones and zero limbs mixed in.
    fn some_mag(r: &mut Random, max: usize) -> Vec<u64> {
        let n = 1 + (r.bits() as usize) % max;
        let mut v: Vec<u64> = (0..n)
            .map(|_| match r.bits() % 8 {
                0 => 0,
                1 => u64::MAX,
                2 => 1u64 << (r.bits() % 64),
                _ => r.bits(),
            })
            .collect();
        trim(&mut v);
        v
    }

    /// spec 010 FR2: the Algorithm D refinements (reciprocal 2-by-1 division, limb borrow chains) and the
    /// single-limb path keep `a = q·b + r` with `r < b`.
    #[test]
    fn divrem_identity() {
        let mut rng = Random::new(0x9e3779b97f4a7c15);
        for _ in 0..4000 {
            let a = some_mag(&mut rng, 24);
            let b = some_mag(&mut rng, 12);
            if b.is_empty() {
                continue;
            }
            let (q, r) = divrem_mag(&a, &b);
            assert_eq!(cmp_mag(&r, &b), Ord::Less, "remainder below divisor");
            assert_eq!(add_mag(&mul_mag(&q, &b), &r), a, "a = q·b + r");
        }
    }

    /// spec 014 FR92: the remainder by one limb is [`divrem_limb`]'s, for divisors with and
    /// without leading zeros and numbers of no, one and more limbs.
    #[test]
    fn remainders_by_a_limb() {
        let mut rng = Random::new(0x3f84d5b5b5470917);
        assert_eq!(rem_limb(&[], 5), 0);
        for i in 0..4000 {
            let a = some_mag(&mut rng, 9);
            let d = match i % 4 {
                0 => u64::MAX - rng.below(3),
                1 => 1 << (rng.below(64)),
                _ => (rng.bits() >> (rng.below(64))).max(1),
            };
            assert_eq!(rem_limb(&a, d), divrem_limb(&a, d).1, "{a:?} by {d}");
        }
    }

    /// spec 014 FR92: a power of zero or one, which have no odd part to square.
    #[test]
    fn powers_of_zero_and_one() {
        assert_eq!(pow_mag(&[], 0), vec![1]);
        assert_eq!(pow_mag(&[], 5), Vec::<u64>::new());
        assert_eq!(pow_mag(&[0, 0], 5), Vec::<u64>::new());
        assert_eq!(pow_mag(&[1], usize::MAX), vec![1]);
        for e in 0..40 {
            let right = vec![7u64.pow(3) << 10; 1].repeat(e);
            let right = right.iter().fold(vec![1], |r, &x| mul_mag(&r, &[x]));
            assert_eq!(pow_mag(&[7u64.pow(3) << 10], e), right);
        }
    }
}
