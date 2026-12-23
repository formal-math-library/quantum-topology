/-
Tests for the pivotal endomorphism of a weight module of the unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.QuantumGroup.UnrolledPivotalEndomorphism
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledHexagon
import Canon.Lemmas.QuantumGroup.UnrolledDimension

/-!
# Tests for `Published3.UnrolledSl2.pivotalEndomorphism`
-/

namespace Published3

namespace UnrolledSl2

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

/-- On a vector of weight `μ` the pivotal endomorphism is the scalar `q ^ ((1 - r) μ)`. -/
theorem pivotalEndomorphism_apply_of_weight (V : WeightModuleB r) {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) :
    pivotalEndomorphism V v = CGP.qPow r ((1 - r) * μ) • v := by
  rw [pivotalEndomorphism, pivotalElement, map_pow, WeightModuleB.Kinv_pow_apply hv,
    Nat.cast_sub NeZero.one_le]
  congr 2
  push_cast
  ring

/-- The pivotal structure of the category of weight modules is the pivotal endomorphism followed by
the canonical map to the double dual. -/
theorem pivotalStructure_eq_pivotalEndomorphism (V : WeightModuleB r) (v : V.obj.V)
    (φ : Module.Dual ℂ V.obj.V) :
    (show Module.Dual ℂ (Module.Dual ℂ V.obj.V) from
      ((pivotalStructure r).iso.hom.app V).hom.1 v) φ = φ (pivotalEndomorphism V v) :=
  rfl

omit [NeZero r] in
/-- The morphisms of weight modules commute with the pivotal endomorphisms. -/
theorem pivotalEndomorphism_naturality {V W : WeightModuleB r} (f : V ⟶ W) (v : V.obj.V) :
    f.hom.1 (pivotalEndomorphism V v) = pivotalEndomorphism W (f.hom.1 v) :=
  f.hom.2.apply (pivotalElement r) v

/-- The pivotal endomorphism of a tensor product is the tensor product of those of the factors. -/
theorem pivotalEndomorphism_tensor (V W : WeightModuleB r) :
    pivotalEndomorphism (V ⊗ W) =
      TensorProduct.map (pivotalEndomorphism V) (pivotalEndomorphism W) :=
  Hopf.tensorRep_of_isGroupLikeElem V.obj.ρ W.obj.ρ
    (isPivotalElem_pivotalElement r).isGroupLikeElem

/-- Conjugation by the pivotal endomorphism is the action of the square of the antipode. -/
theorem pivotalEndomorphism_mul (V : WeightModuleB r) (x : UnrolledSl2 ℂ (rootQ r)) :
    pivotalEndomorphism V * V.obj.ρ x =
      V.obj.ρ (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ x)) * pivotalEndomorphism V := by
  have h := isPivotalElem_pivotalElement r
  rw [pivotalEndomorphism, ← map_mul, ← map_mul, h.antipode_antipode, mul_assoc,
    h.isGroupLikeElem.antipode_mul_cancel, mul_one]

/-- For `r ≥ 2` the trace of the pivotal endomorphism of the two-dimensional simple module `S_1` is
`-(q + q⁻¹)`. -/
theorem trace_pivotalEndomorphism_standardModule_one (hr : 1 < r) :
    LinearMap.trace ℂ _ (pivotalEndomorphism (standardModule r ⟨1, hr⟩)) =
      -((rootQ r : ℂ) + (rootQ r : ℂ)⁻¹) := by
  have h₁ : CGP.qPow r (1 - r) = -CGP.qPow r 1 := by
    rw [← neg_neg (CGP.qPow r (1 - r)), ← CGP.qPow_add_cast_self _ (NeZero.ne r), sub_add_cancel]
  have h₂ : CGP.qPow r (-(1 - r)) = -(CGP.qPow r 1)⁻¹ := by
    rw [CGP.qPow_neg_eq_inv, h₁, inv_neg]
  have h (j : Fin 2) := pivotalEndomorphism_apply_of_weight (standardModule r ⟨1, hr⟩)
    (highestWeightRep_H_single (hwCoeff_natCast_succ r 1) j)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace, Fin.sum_univ_two]
  have h₃ : (1 - (r : ℂ)) * ((1 : ℕ) - 2 * ((0 : Fin 2) : ℕ)) = 1 - r := by simp
  have h₄ : (1 - (r : ℂ)) * ((1 : ℕ) - 2 * ((1 : Fin 2) : ℕ)) = -(1 - r) := by
    simp
    ring
  have e₀ := congrFun (h 0) 0
  have e₁ := congrFun (h 1) 1
  rw [h₃, h₁] at e₀
  rw [h₄, h₂] at e₁
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_apply, Pi.basisFun_apply, Pi.basisFun_repr, Pi.basisFun_repr, val_rootQ, neg_add]
  refine congrArg₂ (· + ·) (e₀.trans ?_) (e₁.trans ?_) <;> simp

end UnrolledSl2

end Published3
