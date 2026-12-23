/-
Tests for the group-like element that a universal R-matrix makes of a character.
-/
import Canon.Published3.Hopf.RMatrixGroupLike
import Canon.Hopf.Modulus
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.RMatrixExamples

/-!
# Tests for the group-like element of a character

* For a universal R-matrix the element is group-like, it is `1` for the counit, and it carries one
  hit action of the character into the other.
* The R-matrices of two group-like involutions.
-/

namespace Published3

open TensorProduct Coalgebra Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The value at an elementary tensor. -/
theorem rMatrixGroupLike_tmul (x y : A) (α : A →ₐ[k] k) :
    rMatrixGroupLike (x ⊗ₜ[k] y) α = α y • x := by
  simp [rMatrixGroupLike]

/-- The contraction is additive in the R-matrix. -/
theorem rMatrixGroupLike_add (R R' : A ⊗[k] A) (α : A →ₐ[k] k) :
    rMatrixGroupLike (R + R') α = rMatrixGroupLike R α + rMatrixGroupLike R' α := by
  simp [rMatrixGroupLike]

/-- The counit has the group-like element `1`. -/
theorem rMatrixGroupLike_counit {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    rMatrixGroupLike R (Bialgebra.counitAlgHom k A) = 1 :=
  hR.rid_counit_lTensor

/-- The homomorphism `x ⊗ y ⊗ z ↦ α(z) x ⊗ y`. -/
noncomputable def evalThird (α : A →ₐ[k] k) : (A ⊗[k] A) ⊗[k] A →ₐ[k] A ⊗[k] A :=
  (Algebra.TensorProduct.rid k k (A ⊗[k] A)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (A ⊗[k] A)) α)

/-- For a universal R-matrix the element is group-like. -/
theorem isGroupLikeElem_rMatrixGroupLike {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (α : A →ₐ[k] k) : IsGroupLikeElem k (rMatrixGroupLike R α) := by
  have h12 : ∀ X : A ⊗[k] A, evalThird α ((comul (R := k) (A := A)).rTensor A X) =
      comul (R := k) (rMatrixGroupLike X α) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp [rMatrixGroupLike]
    | tmul x y => simp [rMatrixGroupLike_tmul, evalThird]
    | add X Y hX hY => rw [map_add, map_add, hX, hY, rMatrixGroupLike_add, map_add]
  have h13 : ∀ X : A ⊗[k] A, evalThird α (leg13 k X) = rMatrixGroupLike X α ⊗ₜ 1 := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp [rMatrixGroupLike]
    | tmul x y => simp [rMatrixGroupLike_tmul, evalThird, TensorProduct.smul_tmul']
    | add X Y hX hY => rw [map_add, map_add, hX, hY, rMatrixGroupLike_add, TensorProduct.add_tmul]
  have h23 : ∀ X : A ⊗[k] A, evalThird α (leg23 k X) = 1 ⊗ₜ rMatrixGroupLike X α := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp [rMatrixGroupLike]
    | tmul x y => simp [rMatrixGroupLike_tmul, evalThird]
    | add X Y hX hY => rw [map_add, map_add, hX, hY, rMatrixGroupLike_add, TensorProduct.tmul_add]
  refine ⟨?_, ?_⟩
  · have h : ∀ X : A ⊗[k] A, counit (R := k) (rMatrixGroupLike X α) =
        α (TensorProduct.lid k A ((counit (R := k) (A := A)).rTensor A X)) := fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp [rMatrixGroupLike]
      | tmul x y => simp [rMatrixGroupLike_tmul, mul_comm]
      | add X Y hX hY => rw [rMatrixGroupLike_add, map_add, hX, hY, map_add, map_add, map_add]
    rw [h, hR.lid_counit_rTensor, map_one]
  · rw [← h12, hR.comul_fst, map_mul, h13, h23, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]

/-- The element carries one hit action of the character into the other:
`g_α ∑ x₁ α(x₂) = (∑ α(x₁) x₂) g_α`. -/
theorem rMatrixGroupLike_mul_hitLeft {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (α : A →ₐ[k] k)
    (x : A) :
    rMatrixGroupLike R α * hitLeft k α.toLinearMap x =
      hitRight k α.toLinearMap x * rMatrixGroupLike R α := by
  have hl : ∀ X : A ⊗[k] A, rMatrixGroupLike X α =
      (Algebra.TensorProduct.rid k k A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k A) α) X := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp [rMatrixGroupLike]
    | tmul x y => simp [rMatrixGroupLike_tmul]
    | add X Y hX hY => rw [rMatrixGroupLike_add, hX, hY, map_add]
  have h1 : hitLeft k α.toLinearMap x = rMatrixGroupLike (comul (R := k) x) α := rfl
  have h2 : hitRight k α.toLinearMap x =
      rMatrixGroupLike (TensorProduct.comm k A A (comul (R := k) x)) α := by
    change TensorProduct.lid k A (α.toLinearMap.rTensor A (comul (R := k) x)) = _
    generalize comul (R := k) x = X
    induction X using TensorProduct.induction_on with
    | zero => simp [rMatrixGroupLike]
    | tmul x y => simp [rMatrixGroupLike_tmul]
    | add X Y hX hY => rw [map_add, map_add, map_add, rMatrixGroupLike_add, hX, hY]
  rw [h1, h2, hl, hl, hl, ← map_mul, ← map_mul, hR.mul_comul]

/-- For the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of two group-like involutions and a
character with the value `-1` at `b` the element is `a`. -/
theorem rMatrixGroupLike_bicharacter {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    [Invertible (2 : k)] (a b : A) (α : A →ₐ[k] k) (h : α b = -1) :
    rMatrixGroupLike (Bicharacter.rMatrix k a b) α = a := by
  simp only [rMatrixGroupLike, Bicharacter.rMatrix, Bicharacter.tensor, map_smul, map_add, map_sub,
    LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, h, TensorProduct.rid_tmul]
  rw [neg_smul, neg_smul, one_smul, one_smul, add_neg_cancel, zero_add, sub_neg_eq_add,
    ← two_smul k,
    smul_smul, invOf_mul_self, one_smul]

end Published3
