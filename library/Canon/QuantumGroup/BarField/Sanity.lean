/-
Tests for the bar involution of `ℚ(q)`.
-/
import Canon.QuantumGroup.BarField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tests for `QuantumGroup.ratFuncBar`

* Values: `q ↦ q⁻¹`, constants are fixed, `q ^ n ↦ q ^ (-n)`, `q + q⁻¹` is fixed and
  `1 - q²` goes to `1 - q⁻²`.
* Properties: the map is an involution, hence bijective, it is not the identity, and it is the
  only ring endomorphism sending `q` to `q⁻¹`.
-/

namespace QuantumGroup.BarFieldSanity

/-- The bar involution sends `q` to `q⁻¹`. -/
theorem bar_X : ratFuncBar RatFunc.X = (RatFunc.X : RatFunc ℚ)⁻¹ := by
  rw [← RatFunc.algebraMap_X, ratFuncBar]
  simp

/-- The bar involution fixes the constants. -/
theorem bar_C (r : ℚ) : ratFuncBar (RatFunc.C r) = RatFunc.C r := by
  rw [← RatFunc.algebraMap_C, ratFuncBar]
  simp

/-- The bar involution sends `q⁻¹` to `q`. -/
theorem bar_X_inv : ratFuncBar ((RatFunc.X : RatFunc ℚ)⁻¹) = RatFunc.X := by
  rw [map_inv₀, bar_X, inv_inv]

/-- The bar involution sends `q ^ n` to `q ^ (-n)`, for every integer `n`. -/
theorem bar_X_zpow (n : ℤ) :
    ratFuncBar ((RatFunc.X : RatFunc ℚ) ^ n) = (RatFunc.X : RatFunc ℚ) ^ (-n) := by
  rw [map_zpow₀, bar_X, inv_zpow, zpow_neg]

/-- The quantum integer `[2] = q + q⁻¹` is fixed by the bar involution. -/
theorem bar_X_add_X_inv :
    ratFuncBar ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) = RatFunc.X + RatFunc.X⁻¹ := by
  rw [map_add, bar_X, bar_X_inv, add_comm]

/-- The bar involution sends `1 - q²` to `1 - q⁻²`. -/
theorem bar_one_sub_X_sq :
    ratFuncBar (1 - (RatFunc.X : RatFunc ℚ) ^ 2) = 1 - ((RatFunc.X : RatFunc ℚ)⁻¹) ^ 2 := by
  rw [map_sub, map_one, map_pow, bar_X]

/-- The bar involution is an involution. -/
theorem bar_bar (x : RatFunc ℚ) : ratFuncBar (ratFuncBar x) = x := by
  have h : (ratFuncBar.comp ratFuncBar : RatFunc ℚ →+* RatFunc ℚ) = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
    intro p
    induction p using Polynomial.induction_on with
    | C a => simp [RatFunc.algebraMap_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a ih =>
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, bar_X, map_inv₀]
  exact congrArg (fun f => f x) h

/-- The bar involution is bijective. -/
theorem bar_bijective : Function.Bijective ratFuncBar :=
  Function.Involutive.bijective bar_bar

/-- The bar involution is not the identity: it moves `q`. -/
theorem bar_X_ne : ratFuncBar RatFunc.X ≠ (RatFunc.X : RatFunc ℚ) := by
  rw [bar_X]
  intro h
  have h1 : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := by
    nth_rewrite 1 [← h]
    exact inv_mul_cancel₀ (RatFunc.X_ne_zero (K := ℚ))
  have h2 : (Polynomial.X * Polynomial.X : Polynomial ℚ) = 1 := by
    apply RatFunc.algebraMap_injective (K := ℚ)
    rw [map_mul, RatFunc.algebraMap_X, h1, map_one]
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero Polynomial.X_ne_zero,
    Polynomial.natDegree_X, Polynomial.natDegree_one] at h3
  omega

/-- Uniqueness: a ring endomorphism of `ℚ(q)` sending `q` to `q⁻¹` is the bar involution, the
constants `ℚ` being fixed by every ring endomorphism. -/
theorem eq_bar_of_map_X (f : RatFunc ℚ →+* RatFunc ℚ)
    (hf : f RatFunc.X = (RatFunc.X : RatFunc ℚ)⁻¹) : f = ratFuncBar := by
  apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
  intro p
  induction p using Polynomial.induction_on with
  | C a =>
    simp [RatFunc.algebraMap_C, eq_ratCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a ih =>
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, bar_X, hf, eq_ratCast]

/-- A rational function is taken to itself read at `q⁻¹`: `1 / (1 - q²)` goes to
`1 / (1 - q⁻²)`. -/
theorem bar_inv_one_sub_X_sq :
    ratFuncBar (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ = (1 - ((RatFunc.X : RatFunc ℚ)⁻¹) ^ 2)⁻¹ := by
  rw [map_inv₀, bar_one_sub_X_sq]

end QuantumGroup.BarFieldSanity
