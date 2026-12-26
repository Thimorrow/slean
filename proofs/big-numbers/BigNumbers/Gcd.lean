import BigNumbers.Shifts

/-!
# The greatest common divisor

`gcd_mag` takes the twos out of both numbers first, as GMP does, and gives the smaller power of two back at the end. Two words, or two pairs of them,
take differences and shifts. What it asks for longer odd numbers, `gcd_by`, is taken here for their `Nat.gcd` (Lehmer's steps and half-gcds are each a
matrix of determinant ±1, as `mag/gcd.rs` says), and `rem_limb` for the remainder by one limb.

| here | in the code | as read |
|---|---|---|
| `gcdMag` | `engines/slean-base/src/mag/gcd.rs` `gcd_mag` | `e1dbac45` |
| `twos` | `engines/slean-base/src/mag/gcd.rs` `twos` | `9d198636` |
| `gcdOdd` | `engines/slean-base/src/mag/gcd.rs` `gcd_odd` | `fdcf8a95` |
| `gcdWords`: of 64 bits | `engines/slean-base/src/mag/gcd.rs` `gcd_limb` | `0dda9b1c` |
| `gcdWords`: of 128 bits, and of 64 as soon as both fit | `engines/slean-base/src/mag/gcd.rs` `gcd_words` | `ebabdf10` |
-/

namespace BigNumbers

/-- `trailing_zeros` of a word that isn't 0. -/
def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => if x % 2 = 0 then trailing w (x / 2) + 1 else 0

theorem trailing_right {w x : Nat} (h : 0 < x) (lt : x < 2 ^ w) : ∃ y, x = 2 ^ trailing w x * y ∧ y % 2 = 1 := by
  induction w generalizing x with
  | zero => simp at lt; omega
  | succ w ih =>
    rw [trailing]
    split
    · obtain ⟨y, e, odd⟩ := ih (x := x / 2) (by omega) (by rw [Nat.pow_succ] at lt; omega)
      refine ⟨y, ?_, odd⟩
      rw [Nat.pow_succ]
      have : x = 2 * (x / 2) := by omega
      generalize trailing w (x / 2) = t at *
      rw [this, e]
      grind
    · exact ⟨x, by simp, by omega⟩

/-- `twos`: how often two divides a number, by its lowest limb that isn't 0. (There's one.) -/
def twos (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = 0 then w + twos w xs else trailing w x

/-- **A number is an odd one times as many twos.** -/
theorem twos_right {w : Nat} {xs : List Nat} (hx : Limbs (2 ^ w) xs) (h : 0 < value (2 ^ w) xs) :
    ∃ y, value (2 ^ w) xs = 2 ^ twos w xs * y ∧ y % 2 = 1 := by
  induction xs with
  | nil => simp [value] at h
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    rw [twos]
    by_cases z : x = 0
    · subst z
      simp only [ite_true, value, Nat.zero_add] at h ⊢
      obtain ⟨y, v, odd⟩ := ih lxs (Nat.pos_of_mul_pos_left h)
      exact ⟨y, by rw [v, Nat.pow_add, Nat.mul_assoc], odd⟩
    · simp only [z, ite_false, value]
      obtain ⟨y, e, odd⟩ := trailing_right (Nat.pos_of_ne_zero z) lx
      have le : trailing w x < w := by
        have pos : 0 < y := by omega
        have : 2 ^ trailing w x * 1 ≤ 2 ^ trailing w x * y := Nat.mul_le_mul_left _ pos
        exact (Nat.pow_lt_pow_iff_right (by decide)).1 (show 2 ^ trailing w x < 2 ^ w by omega)
      generalize trailing w x = t at *
      refine ⟨y + 2 ^ (w - t) * value (2 ^ w) xs, ?_, ?_⟩
      · have : 2 ^ w = 2 ^ t * 2 ^ (w - t) := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_add, ← Nat.mul_assoc, ← this, ← e]
      · have : 2 ^ (w - t) = 2 * 2 ^ (w - t - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [this, Nat.mul_assoc]
        omega

/-- **The twos of both numbers are those of their greatest common divisor.** -/
theorem gcd_twos {x y : Nat} (i j : Nat) (hx : x % 2 = 1) (hy : y % 2 = 1) : Nat.gcd (2 ^ i * x) (2 ^ j * y) = 2 ^ min i j * Nat.gcd x y := by
  have odd {x : Nat} (k : Nat) (hx : x % 2 = 1) : Nat.Coprime x (2 ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hx]
    rfl
  rcases Nat.le_total i j with h | h
  · rw [Nat.min_eq_left h, show 2 ^ j = 2 ^ i * 2 ^ (j - i) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc, Nat.gcd_mul_left,
      (odd _ hx).symm.gcd_mul_left_cancel_right]
  · rw [Nat.min_eq_right h, show 2 ^ i = 2 ^ j * 2 ^ (i - j) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc, Nat.gcd_mul_left,
      (odd _ hy).symm.gcd_mul_left_cancel]

/-- What's left of a number without its twos has the same divisors in common with an odd one. -/
theorem gcd_odd_part {w d v : Nat} (h : 0 < d) (lt : d < 2 ^ w) (hv : v % 2 = 1) :
    Nat.gcd (d >>> trailing w d) v = Nat.gcd d v ∧ (d >>> trailing w d) % 2 = 1 ∧ d >>> trailing w d ≤ d ∧ d = 2 ^ trailing w d * (d >>> trailing w d) := by
  obtain ⟨y, e, odd⟩ := trailing_right h lt
  have s : d >>> trailing w d = y := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_eq_mul_right (Nat.two_pow_pos _) e
  have g := gcd_twos (trailing w d) 0 odd hv
  rw [← e, Nat.min_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul] at g
  exact ⟨by rw [s, g], by rw [s]; exact odd, Nat.shiftRight_le _ _, by rw [s]; exact e⟩

/-- `gcd_odd`, and `gcd_words`' own loop, on words of `w` bits: the smaller one of two odd numbers, and the odd part of their difference. (`fuel` is
more than there are steps.) -/
def gcdOdd (w : Nat) : (fuel : Nat) → (u v : Nat) → Nat
  | 0, u, _ => u
  | fuel + 1, u, v => if u = v then u else
    let d := if u < v then v - u else u - v
    gcdOdd w fuel (d >>> trailing w d) (if u < v then u else v)

theorem gcdOdd_right {w fuel u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (lu : u < 2 ^ w) (lv : v < 2 ^ w) (enough : u + v ≤ fuel) :
    gcdOdd w fuel u v = Nat.gcd u v := by
  induction fuel generalizing u v with
  | zero => omega
  | succ fuel ih =>
    rw [gcdOdd]
    split
    · rename_i e; rw [e, Nat.gcd_self]
    · by_cases h : u < v
      · obtain ⟨g, odd, le, _⟩ := gcd_odd_part (w := w) (d := v - u) (by omega) (by omega) hu
        simp only [h, ite_true]
        rw [ih odd hu (by omega) lu (by omega), g, Nat.gcd_comm, Nat.gcd_sub_self_right (by omega)]
      · obtain ⟨g, odd, le, _⟩ := gcd_odd_part (w := w) (d := u - v) (by omega) (by omega) hv
        simp only [h, ite_false]
        rw [ih odd hv (by omega) lv (by omega), g, Nat.gcd_comm, Nat.gcd_sub_self_right (by omega), Nat.gcd_comm]

/-- `gcd_words`, and `gcd_limb` for words of `w` bits: `u | v` has the twos of both. -/
def gcdWords (w u v : Nat) : Nat :=
  if u = 0 ∨ v = 0 then u ||| v else
  gcdOdd w (u + v) (u >>> trailing w u) (v >>> trailing w v) <<< min (trailing w u) (trailing w v)

/-- **`gcd_words` is `Nat.gcd`.** -/
theorem gcdWords_right {w u v : Nat} (lu : u < 2 ^ w) (lv : v < 2 ^ w) : gcdWords w u v = Nat.gcd u v := by
  rw [gcdWords]
  split
  · rename_i h
    rcases h with h | h <;> simp [h]
  · obtain ⟨x, ex, hx⟩ := trailing_right (w := w) (x := u) (by omega) lu
    obtain ⟨y, ey, hy⟩ := trailing_right (w := w) (x := v) (by omega) lv
    obtain ⟨_, ox, lx, sx⟩ := gcd_odd_part (w := w) (d := u) (v := 1) (by omega) lu (by decide)
    obtain ⟨_, oy, ly, sy⟩ := gcd_odd_part (w := w) (d := v) (v := 1) (by omega) lv (by decide)
    rw [gcdOdd_right ox oy (by omega) (by omega) (by omega), Nat.shiftLeft_eq, Nat.mul_comm, ← gcd_twos _ _ ox oy, ← sx, ← sy]

/-- `gcd_mag`. `gcd` is what `gcd_by` gives for two numbers that aren't 0. -/
def gcdMag (w : Nat) (gcd : Nat → Nat → Nat) (a b : List Nat) : Nat :=
  let (a, b) := if b.length ≤ a.length then (a, b) else (b, a)
  match b with
  | [] => value (2 ^ w) a
  | [d] => gcdWords w d (value (2 ^ w) a % d)
  | _ =>
    let (i, j) := (twos w a, twos w b)
    gcd (value (2 ^ w) (shrMag w a i)) (value (2 ^ w) (shrMag w b j)) <<< min i j

/-- **`gcd_mag` is `Nat.gcd`.** -/
theorem gcdMag_right {w : Nat} (hw : 0 < w) {gcd : Nat → Nat → Nat} (hg : ∀ x y, 0 < x → 0 < y → gcd x y = Nat.gcd x y)
    {a b : List Nat} (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (na : Normal a) (nb : Normal b) :
    gcdMag w gcd a b = Nat.gcd (value (2 ^ w) a) (value (2 ^ w) b) := by
  have pos {a : List Nat} (na : Normal a) (h : a ≠ []) : 0 < value (2 ^ w) a := by
    have := na.le_value (β := 2 ^ w) h
    have : 0 < (2 ^ w) ^ (a.length - 1) := Nat.pow_pos (Nat.two_pow_pos _)
    omega
  have one {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (na : Normal a) (nb : Normal b) :
      gcdMag w gcd a b = Nat.gcd (value (2 ^ w) a) (value (2 ^ w) b) := by
    simp only [gcdMag, h, ite_true]
    match b, hb, nb, h with
    | [], _, _, _ => simp [value]
    | [d], hb, nb, h =>
      have ld := (Limbs.cons.1 hb).1
      have hd : 0 < d := by have := pos nb (by simp); simpa [value] using this
      show gcdWords w d (value (2 ^ w) a % d) = _
      rw [gcdWords_right ld (Nat.lt_trans (Nat.mod_lt _ hd) ld), value, value, Nat.mul_zero, Nat.add_zero, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    | x :: y :: b, hb, nb, h =>
      have ea : a ≠ [] := by intro e; subst e; simp at h
      obtain ⟨p, ep, hp⟩ := twos_right ha (pos na ea)
      obtain ⟨q, eq, hq⟩ := twos_right hb (pos nb (by simp))
      show gcd (value (2 ^ w) (shrMag w a (twos w a))) (value (2 ^ w) (shrMag w (x :: y :: b) (twos w (x :: y :: b)))) <<<
        min (twos w a) (twos w (x :: y :: b)) = _
      generalize x :: y :: b = b at *
      rw [(shrMag_right hw ha _).1, (shrMag_right hw hb _).1]
      generalize twos w a = i at *
      generalize twos w b = j at *
      rw [ep, eq, gcd_twos i j hp hq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), hg _ _ (by omega) (by omega), Nat.mul_comm]
  by_cases h : b.length ≤ a.length
  · exact one h ha hb na nb
  · have e : gcdMag w gcd a b = gcdMag w gcd b a := by
      simp only [gcdMag, h, ite_false, show a.length ≤ b.length by omega, ite_true]
    rw [e, one (by omega) hb ha nb na, Nat.gcd_comm]

end BigNumbers
