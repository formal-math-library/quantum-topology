import Canon.Published2.WeylOperator
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Weyl operators

* `weylOperator_zero_right`, `weylOperator_zero_left`: the clock and the shift operators.
* `weylOperator_single`: the value on a function with one non-zero value.
* `weylOperator_mul`, `weylOperator_mul_comm`: the Weyl relations, with the symplectic form.
* `weylOperator_neg_mul`: the operators of opposite points are inverse to each other.
* `trace_weylOperator`: over a finite field all operators but the identity have trace zero.
-/

namespace Published2.WeylOperatorSanity

variable {ι R k : Type*} [Fintype ι] [CommRing R] [Invertible (2 : R)] [CommRing k]
  (χ : AddChar R k)

/-- The operator `w(p, 0)` multiplies with the character of `p`. -/
theorem weylOperator_zero_right (p : ι → R) (f : (ι → R) → k) :
    weylOperator χ p 0 f = fun x => χ (p ⬝ᵥ x) * f x := by
  funext x
  simp [weylOperator]

/-- The operator `w(0, q)` translates by `q`. -/
theorem weylOperator_zero_left (q : ι → R) (f : (ι → R) → k) :
    weylOperator χ 0 q f = fun x => f (x - q) := by
  funext x
  simp [weylOperator]

/-- The point `x` moves to `x + q`. -/
theorem weylOperator_single [DecidableEq (ι → R)] (p q x : ι → R) :
    weylOperator χ p q (Pi.single x 1) =
      χ (p ⬝ᵥ x + ⅟2 * (p ⬝ᵥ q)) • Pi.single (x + q) 1 := by
  funext y
  change χ _ * (Pi.single x 1 : (ι → R) → k) (y - q) = χ _ * (Pi.single (x + q) 1 : (ι → R) → k) y
  rcases eq_or_ne y (x + q) with rfl | h
  · rw [add_sub_cancel_right, Pi.single_eq_same, Pi.single_eq_same, dotProduct_add]
    congr 2
    linear_combination -(p ⬝ᵥ q) * invOf_mul_self (2 : R)
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (sub_eq_iff_eq_add.1 e), mul_zero,
      mul_zero]

/-- The product of two Weyl operators: the symplectic form of the two points gives the phase. -/
theorem weylOperator_mul (p q p' q' : ι → R) :
    weylOperator χ p q * weylOperator χ p' q' =
      χ (⅟2 * (p ⬝ᵥ q' - p' ⬝ᵥ q)) • weylOperator χ (p + p') (q + q') := by
  ext1 f
  funext x
  change χ _ * (χ _ * f _) = χ _ * (χ _ * f _)
  rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, sub_sub]
  congr 2
  simp only [add_dotProduct, dotProduct_add, dotProduct_sub]
  linear_combination (p' ⬝ᵥ q) * invOf_mul_self (2 : R)

/-- Two Weyl operators commute up to the character of the symplectic form. -/
theorem weylOperator_mul_comm (p q p' q' : ι → R) :
    weylOperator χ p q * weylOperator χ p' q' =
      χ (p ⬝ᵥ q' - p' ⬝ᵥ q) • (weylOperator χ p' q' * weylOperator χ p q) := by
  rw [weylOperator_mul, weylOperator_mul, smul_smul, ← AddChar.map_add_eq_mul, add_comm p' p,
    add_comm q' q]
  congr 2
  linear_combination (p ⬝ᵥ q' - p' ⬝ᵥ q) * invOf_mul_self (2 : R)

/-- The operators of opposite points are inverse to each other. -/
theorem weylOperator_neg_mul (p q : ι → R) :
    weylOperator χ (-p) (-q) * weylOperator χ p q = 1 := by
  ext1 f
  rw [weylOperator_mul, neg_add_cancel, neg_add_cancel]
  funext x
  simp [weylOperator]

/-- Over a finite field all Weyl operators have trace zero, but the one of the origin, which is the
identity. -/
theorem trace_weylOperator {F : Type*} [Field F] [Fintype F] [Invertible (2 : F)] [IsDomain k]
    {χ : AddChar F k} (hχ : χ ≠ 1) {p q : ι → F} (h : p ≠ 0 ∨ q ≠ 0) :
    LinearMap.trace k ((ι → F) → k) (weylOperator χ p q) = 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (ι → F)), Matrix.trace]
  have hx : ∀ x, (LinearMap.toMatrix (Pi.basisFun k (ι → F)) (Pi.basisFun k (ι → F))
      (weylOperator χ p q)).diag x = if q = 0 then χ (p ⬝ᵥ x) else 0 := fun x => by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change χ _ * (Pi.single x 1 : (ι → F) → k) (x - q) = _
    split_ifs with hq
    · simp [hq]
    · rw [Pi.single_eq_of_ne (by simpa using hq), mul_zero]
  rw [Finset.sum_congr rfl fun x _ => hx x]
  split_ifs with hq
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.resolve_right (not_not.2 hq))
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 (AddChar.IsPrimitive.of_ne_one hχ hi)
    let ψ : AddChar (ι → F) k :=
      { toFun := fun x => χ (p ⬝ᵥ x)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y => by rw [dotProduct_add, AddChar.map_add_eq_mul] }
    exact AddChar.sum_eq_zero_of_ne_one (ψ := ψ) (AddChar.ne_one_iff.2 ⟨Pi.single i a, by
      simpa [ψ] using ha⟩)
  · exact Finset.sum_const_zero

end Published2.WeylOperatorSanity
