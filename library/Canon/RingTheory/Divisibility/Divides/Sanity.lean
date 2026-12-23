import Canon.RingTheory.Divisibility.Divides
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Tests for divisibility in a commutative ring

Values in `ℤ`, `ℚ`, `ZMod 6` and `ℤ[X]`, the agreement with Mathlib's `∣`, and the first
properties: reflexivity, transitivity, sums, multiples, the roles of `0`, `1` and of units.
-/

namespace Ring.Divides

open Polynomial

section Values

/-- In `ℤ`, `2` divides `6`. -/
theorem two_divides_six : Ring.Divides (2 : ℤ) 6 :=
  ⟨3, by norm_num⟩

/-- In `ℤ`, `6` does not divide `2`: the relation is not symmetric. -/
theorem not_six_divides_two : ¬Ring.Divides (6 : ℤ) 2 := by
  rintro ⟨r, hr⟩
  omega

/-- In `ℤ`, `2` does not divide `3`. -/
theorem not_two_divides_three : ¬Ring.Divides (2 : ℤ) 3 := by
  rintro ⟨r, hr⟩
  omega

/-- In `ℚ`, `2` divides `3`: the answer depends on the ring. -/
theorem two_divides_three_rat : Ring.Divides (2 : ℚ) 3 :=
  ⟨3 / 2, by norm_num⟩

/-- In `ℤ`, `-3` divides `12`, with quotient `-4`. -/
theorem neg_three_divides_twelve : Ring.Divides (-3 : ℤ) 12 :=
  ⟨-4, by norm_num⟩

/-- In `ZMod 6`, `2` divides `4`, and `4` divides `2` (as `4 * 2 = 2`), but `2` does not divide
`3`. -/
theorem zmod_six_values :
    Ring.Divides (2 : ZMod 6) 4 ∧ Ring.Divides (4 : ZMod 6) 2 ∧ ¬Ring.Divides (2 : ZMod 6) 3 := by
  refine ⟨⟨2, by decide⟩, ⟨2, by decide⟩, ?_⟩
  rintro ⟨r, hr⟩
  revert r
  decide

/-- In `ℤ[X]`, `X` divides `X ^ 2 + X`, with quotient `X + 1`. -/
theorem X_divides : Ring.Divides (X : ℤ[X]) (X ^ 2 + X) :=
  ⟨X + 1, by ring⟩

/-- In `ℤ[X]`, `X` does not divide `X + 1`: a multiple of `X` vanishes at `0`. -/
theorem not_X_divides_X_add_one : ¬Ring.Divides (X : ℤ[X]) (X + 1) := by
  rintro ⟨r, hr⟩
  have h := congrArg (Polynomial.eval 0) hr
  simp at h

end Values

section Properties

variable {R : Type*} [CommRing R]

/-- The relation is Mathlib's divisibility `a ∣ b`. -/
theorem iff_dvd (a b : R) : Ring.Divides a b ↔ a ∣ b :=
  ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- Every element divides itself. -/
theorem self_divides (a : R) : Ring.Divides a a :=
  ⟨1, mul_one a⟩

/-- `1` divides every element. -/
theorem one_divides (a : R) : Ring.Divides 1 a :=
  ⟨a, one_mul a⟩

/-- Every element divides `0`. -/
theorem divides_zero (a : R) : Ring.Divides a 0 :=
  ⟨0, mul_zero a⟩

/-- `0` divides `a` exactly when `a = 0`. -/
theorem zero_divides_iff (a : R) : Ring.Divides 0 a ↔ a = 0 :=
  ⟨fun ⟨r, hr⟩ => by rw [← hr, zero_mul], fun h => ⟨0, by rw [h, zero_mul]⟩⟩

/-- A divisor of `b` divides every multiple of `b`. -/
theorem divides_mul_right {a b : R} (h : Ring.Divides a b) (c : R) : Ring.Divides a (b * c) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r * c, by rw [← mul_assoc, hr]⟩

/-- A common divisor of `b` and `c` divides `b + c`. -/
theorem divides_add {a b c : R} (hb : Ring.Divides a b) (hc : Ring.Divides a c) :
    Ring.Divides a (b + c) := by
  obtain ⟨r, hr⟩ := hb
  obtain ⟨s, hs⟩ := hc
  exact ⟨r + s, by rw [mul_add, hr, hs]⟩

/-- A divisor of `b` divides `-b`. -/
theorem divides_neg {a b : R} (h : Ring.Divides a b) : Ring.Divides a (-b) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨-r, by rw [mul_neg, hr]⟩

/-- Divisibility is transitive. -/
theorem divides_trans {a b c : R} (hab : Ring.Divides a b) (hbc : Ring.Divides b c) :
    Ring.Divides a c := by
  obtain ⟨r, hr⟩ := hab
  obtain ⟨s, hs⟩ := hbc
  exact ⟨r * s, by rw [← mul_assoc, hr, hs]⟩

/-- An element that divides `1` divides every element. -/
theorem divides_of_divides_one {a : R} (h : Ring.Divides a 1) (b : R) : Ring.Divides a b := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r * b, by rw [← mul_assoc, hr, one_mul]⟩

/-- The elements of `ℤ` that divide `1` are `1` and `-1`. -/
theorem int_divides_one_iff (a : ℤ) : Ring.Divides a 1 ↔ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨r, hr⟩
    exact Int.eq_one_or_neg_one_of_mul_eq_one hr
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

end Properties

end Ring.Divides
