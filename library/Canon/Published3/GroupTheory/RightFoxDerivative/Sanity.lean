/-
Tests for the right Fox derivatives.
-/
import Canon.Lemmas.Links3.GroupTheory.RightFoxDerivative
import Canon.Published3.GroupTheory.RightFoxDerivative

/-!
# Tests for the right Fox derivatives

* The product rule and the values on the generators, which determine the derivative.
* The derivatives of `x y` and of the commutator `x y x⁻¹ y⁻¹`, and the difference from the left
  derivative.
* The fundamental formula `u - ε(u) = ∑ (x_j - 1) ∂u/∂x_j`.
-/

namespace Published3.RightFoxDerivativeSanity

open MonoidAlgebra (of)

/-- Property: the right Fox derivative satisfies `∂(u v) = (∂u) v + ε(u) ∂v`. -/
theorem rightFoxDerivative_mul {α : Type*} [DecidableEq α] (j : α)
    (u v : MonoidAlgebra ℤ (FreeGroup α)) :
    rightFoxDerivative j (u * v) =
      rightFoxDerivative j u * v + (u.coeff.sum fun _ c => c) • rightFoxDerivative j v :=
  Published3.rightFoxDerivative_mul j u v

/-- Property: a linear map is the right Fox derivative with respect to `x j` exactly when it
satisfies `D(u v) = (D u) v + D v` on group elements, has the value `1` on `x j` and the value `0`
on the other generators. -/
theorem eq_rightFoxDerivative_iff {α : Type*} [DecidableEq α] (j : α)
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α)) :
    D = rightFoxDerivative j ↔
      (∀ u v : FreeGroup α, D (of ℤ _ (u * v)) = D (of ℤ _ u) * of ℤ _ v + D (of ℤ _ v)) ∧
        ∀ a, D (of ℤ _ (FreeGroup.of a)) = if a = j then 1 else 0 := by
  constructor
  · rintro rfl
    exact ⟨rightFoxDerivative_of_mul j, rightFoxDerivative_of_of j⟩
  · exact fun h => eq_rightFoxDerivative_of_mul j D h.1 h.2

/-- Example: the right derivative of `x y` with respect to `x` is `y`. -/
theorem rightFoxDerivative_mul_of :
    rightFoxDerivative (0 : Fin 2) (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0 * FreeGroup.of 1)) =
      of ℤ _ (FreeGroup.of 1) := by
  rw [rightFoxDerivative_of_mul, rightFoxDerivative_of_of, rightFoxDerivative_of_of, if_pos rfl,
    if_neg (by decide), one_mul, add_zero]

/-- Example: the left derivative of `x y` with respect to `x` is `1`, which is not the right one. -/
theorem foxDerivativeB_ne_rightFoxDerivative :
    FreeGroup.foxDerivativeB (0 : Fin 2) ≠ rightFoxDerivative 0 := by
  intro h
  have h1 := congrArg (· (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0 * FreeGroup.of 1))) h
  simp only [rightFoxDerivative_mul_of] at h1
  rw [FreeGroup.foxDerivative_of_mul, FreeGroup.foxDerivative_of_of, FreeGroup.foxDerivative_of_of,
    if_pos rfl, if_neg (by decide), mul_zero, add_zero] at h1
  have h2 : (1 : FreeGroup (Fin 2)) = FreeGroup.of 1 :=
    MonoidAlgebra.of_injective (R := ℤ) ((map_one _).trans h1)
  exact absurd h2 (by decide)

/-- Example: the right derivative of the commutator `x y x⁻¹ y⁻¹` with respect to `x` is
`y x⁻¹ y⁻¹ - x⁻¹ y⁻¹`. -/
theorem rightFoxDerivative_commutator (x y : FreeGroup (Fin 2)) (hx : x = FreeGroup.of 0)
    (hy : y = FreeGroup.of 1) :
    rightFoxDerivative (0 : Fin 2) (of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹ * y⁻¹)) =
      of ℤ _ (y * x⁻¹ * y⁻¹) - of ℤ _ (x⁻¹ * y⁻¹) := by
  have h1 : rightFoxDerivative 0 (of ℤ _ x) = 1 := by
    rw [hx, rightFoxDerivative_of_of, if_pos rfl]
  have h2 : rightFoxDerivative 0 (of ℤ _ y) = 0 := by
    rw [hy, rightFoxDerivative_of_of, if_neg (by decide)]
  rw [rightFoxDerivative_of_mul, rightFoxDerivative_of_mul, rightFoxDerivative_of_mul,
    rightFoxDerivative_of_inv, rightFoxDerivative_of_inv, h1, h2]
  simp only [map_mul]
  noncomm_ring

/-- Property: the fundamental formula `u - ε(u) = ∑ (x_j - 1) ∂u/∂x_j`. -/
theorem sub_sum_coeff_eq_sum {α : Type*} [DecidableEq α] [Fintype α]
    (u : MonoidAlgebra ℤ (FreeGroup α)) :
    u - (u.coeff.sum fun _ c => c) • (1 : MonoidAlgebra ℤ (FreeGroup α)) =
      ∑ j, (of ℤ _ (FreeGroup.of j) - 1) * rightFoxDerivative j u := by
  have h := congrArg (MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord)
    (FreeGroup.sub_sum_coeff_eq_sum_foxDerivative
      (MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord u))
  have h1 : MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord
      (1 : MonoidAlgebra ℤ (FreeGroup α)) = 1 := by
    simp [MonoidAlgebra.one_def, reverseWord_one]
  have h2 : ∀ j, MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord
      (of ℤ _ (FreeGroup.of j) : MonoidAlgebra ℤ (FreeGroup α)) = of ℤ _ (FreeGroup.of j) :=
    fun j => by simp [MonoidAlgebra.of_apply, reverseWord_of]
  rw [map_sub, map_smul, mapDomainLinearMap_reverseWord_self, sum_coeff_reverseWord, h1,
    map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mapDomainLinearMap_reverseWord_mul, map_sub, h1, h2]
  rfl

end Published3.RightFoxDerivativeSanity
