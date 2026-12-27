//! Numbers of `w` bits, as `BitVec w` has them, and what's asked for bit by bit: what stays of a number below a bit, complements, bits turned round or
//! counted, digits that are bits. Each goes over the limbs once; `proofs/big-numbers` proves what comes out.

use super::{bit_length, norm, shl_mag_into, shr_mag_into, sub_from, sub_mag_into};
use super::{cmp_mag, twos};
use core::cmp::Ordering;

/// How many limbs `w` bits take.
pub fn limbs_for(w: usize) -> usize {
    w.div_ceil(64)
}

/// `x mod 2^w` in the place of `x`: its length.
pub fn keep_low(x: &mut [u64], w: usize) -> usize {
    let n = x.len().min(w / 64);
    if let Some((top, above)) = x[n..].split_first_mut() {
        *top &= (1 << (w % 64)) - 1;
        above.fill(0);
    }
    norm(x).len()
}

/// `a mod 2^w` into `out` (at least as many limbs as `a` has, or as `2^w` has): its length.
pub fn low_mag_into(a: &[u64], w: usize, out: &mut [u64]) -> usize {
    let n = a.len().min(w / 64 + 1);
    out[..n].copy_from_slice(&a[..n]);
    keep_low(&mut out[..n], w)
}

/// `2^w - 1 - x mod 2^w` in the place of `x` (at least [`limbs_for`] of `w`): its length.
pub fn not_low(x: &mut [u64], w: usize) -> usize {
    for x in &mut x[..limbs_for(w)] {
        *x = !*x;
    }
    keep_low(x, w)
}

/// `-x mod 2^w` in the place of `x` (at least [`limbs_for`] of `w`): its length.
pub fn neg_low(x: &mut [u64], w: usize) -> usize {
    // (`2^w - 1 - (x - 1)`, and from 0 `2^w - 1 - (β^n - 1)`, which has nothing below the bit `w`)
    sub_from(x, &[1]);
    not_low(x, w)
}

/// `(x - y) mod 2^w` for two numbers of `w` bits, into `out` ([`limbs_for`] of `w`, all 0): its length.
pub fn sub_low_into(x: &[u64], y: &[u64], w: usize, out: &mut [u64]) -> usize {
    if cmp_mag(x, y) != Ordering::Less {
        return sub_mag_into(x, y, out);
    }
    sub_mag_into(y, x, out);
    neg_low(out, w)
}

/// `x·2^s mod 2^w` into `out` (one limb more than [`limbs_for`] of `w`, all 0): its length.
pub fn shl_low_into(x: &[u64], s: usize, w: usize, out: &mut [u64]) -> usize {
    // (nothing of `x` from the bit `w - s` on stays)
    let n = x.len().min(limbs_for(w.saturating_sub(s)));
    let n = shl_mag_into(&x[..n], s, out);
    keep_low(&mut out[..n], w)
}

/// The `w` bits of `x` from the bit `s` on into `out` (one limb more than [`limbs_for`] of `w`): the length.
pub fn extract_into(x: &[u64], s: usize, w: usize, out: &mut [u64]) -> usize {
    let n = x.len().min(limbs_for(s.saturating_add(w)));
    let n = shr_mag_into(&x[..n], s, out);
    keep_low(&mut out[..n], w)
}

/// `x·2^s + y` for a `y` below `2^s` and an `x` that isn't 0, into `out` ([`super::shl_room`], all 0): its length.
pub fn append_into(x: &[u64], y: &[u64], s: usize, out: &mut [u64]) -> usize {
    let n = shl_mag_into(x, s, out);
    for (out, y) in out.iter_mut().zip(y) {
        *out |= y;
    }
    n
}

/// `x mod 2^w` with 1 in the bits from there to the bit `v`, in the place of `x` (at least [`limbs_for`] of `v`): its length. (What a number below zero
/// is in more bits.)
pub fn ones_above(x: &mut [u64], w: usize, v: usize) -> usize {
    not_low(x, w);
    not_low(x, v)
}

/// The `w` bits of `x` the other way round into `out` ([`limbs_for`] of `w`, all 0): the length.
pub fn reverse_into(x: &[u64], w: usize, out: &mut [u64]) -> usize {
    // (`x` ends at the top of the room before it's turned round)
    shl_mag_into(x, out.len() * 64 - w, out);
    out.reverse();
    for x in out.iter_mut() {
        *x = x.reverse_bits();
    }
    norm(out).len()
}

/// How many bits of `x` are 1.
pub fn count_ones(x: &[u64]) -> usize {
    x.iter().map(|x| x.count_ones() as usize).sum()
}

/// How often two divides `x`; none for 0.
pub fn trailing_zeros(x: &[u64]) -> Option<usize> {
    let x = norm(x);
    (!x.is_empty()).then(|| twos(x))
}

/// The `k` bits of `x` from the bit `i` on, 0 past its end, for a `k` from 1 to 64.
pub fn bits_at(x: &[u64], i: usize, k: usize) -> u64 {
    let limb = |n| x.get(n).copied().unwrap_or(0);
    let (w, s) = (i / 64, i % 64);
    let below = limb(w) >> s;
    let above = if s == 0 { 0 } else { limb(w + 1) << (64 - s) };
    (below | above) & u64::MAX >> (64 - k)
}

/// The digits of `x` for the base `2^k` (`k` from 1 to 8), the highest one first: one 0 for 0.
pub fn digits_by_bits(x: &[u64], k: usize) -> Vec<u8> {
    let n = bit_length(x).div_ceil(k).max(1);
    (0..n).rev().map(|i| bits_at(x, k * i, k) as u8).collect()
}
