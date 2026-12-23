/-
Tests for the parameters of Krammer's representation.
-/
import Canon.Published2.BMW.KrammerParameters
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Tests for the parameters of Krammer's representation

The parameters as functions of two of them, and values modulo five.
-/

namespace Published2.BMW.KrammerParametersSanity

variable {R : Type*} [CommRing R] {κ q t l m : Rˣ}

/-- Example. For units `κ` and `t` such that `κ + κ⁻¹` is a unit the parameters are `q = -κ⁻²`,
`l = κ³ / t` and `m = κ + κ⁻¹`. -/
theorem krammerParameters_iff :
    KrammerParameters κ q t l m ↔
      q = -(κ ^ 2)⁻¹ ∧ l = κ ^ 3 / t ∧ (m : R) = κ + (κ⁻¹ : Rˣ) := by
  have key : q = -(κ ^ 2)⁻¹ →
      κ * t * q ^ 2 = (κ ^ 3 / t)⁻¹ ∧ (κ : R) * (1 - q) = κ + (κ⁻¹ : Rˣ) := by
    rintro rfl
    constructor
    · rw [neg_sq, mul_comm κ t, inv_div, div_eq_mul_inv]
      group
    · rw [mul_sub, mul_one, ← Units.val_mul, mul_neg, sq, mul_inv, mul_inv_cancel_left,
        Units.val_neg, sub_neg_eq_add]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [inv_pow] at h1
    obtain ⟨h4, h5⟩ := key h1
    exact ⟨h1, inv_injective (h3.trans h4), h2.trans h5⟩
  · rintro ⟨h1, rfl, h2⟩
    obtain ⟨h4, h5⟩ := key h1
    exact ⟨by rw [h1, inv_pow], h2.trans h5.symm, h4.symm⟩

/-- Non-example. The value `q = 1` is not allowed over the rational numbers, where `-1` is no
square. -/
theorem not_krammerParameters {κ t l m : ℚˣ} : ¬ KrammerParameters κ 1 t l m := fun h => by
  have h1 := congrArg Units.val h.q_eq
  rw [Units.val_one, Units.val_neg, Units.val_pow_eq_pow_val] at h1
  linarith [sq_nonneg ((κ⁻¹ : ℚˣ) : ℚ)]

/-- Value. For `κ = 1` and `t = 1` modulo five the parameters are `q = -1`, `l = 1` and `m = 2`. -/
theorem krammerParameters_five {q l m : (ZMod 5)ˣ} :
    KrammerParameters 1 q 1 l m ↔ q = -1 ∧ l = 1 ∧ m.val = 2 := by
  rw [krammerParameters_iff]
  simp only [one_pow, inv_one, div_one, Units.val_one]
  norm_num

end Published2.BMW.KrammerParametersSanity
