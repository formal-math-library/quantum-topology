import Canon.RingTheory.HopfAlgebra.Representation.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Coevaluation

universe u v
open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HopfAlgebra.FDRep

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- The evaluation `X* ⊗ X ⟶ 𝟙`, `φ ⊗ x ↦ φ x`: the contraction of vector spaces, `U`-linear
because `a` acts on `X* ⊗ X` by `φ ⊗ x ↦ φ(S(a₁) ·) ⊗ a₂ x` and `S(a₁) a₂ = ε(a)`.
This is `ev_X : X* ⊗ X → 1` for EGNO's left dual `X*` (Definition 2.10.1, Corollary 5.3.7(i)).
See more: egno-tensor-categories, Corollary 5.3.7(i) (pdf p. 112).
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
noncomputable def evaluation (X : FDRep k U) : X.dual ⊗ X ⟶ 𝟙_ (FDRep k U) :=
  Hom.mk (contractLeft k X) fun a => by
    let ev : X.dual.carrier ⊗[k] X.carrier →ₗ[k] k := contractLeft k X
    have key (t : U ⊗[k] U) (w : X.dual.carrier ⊗[k] X.carrier) : ev (act X.dual X t w) =
        ev ((X.ρ (LinearMap.mul' k U ((antipode k : U →ₗ[k] U).rTensor U t))).lTensor _ w) := by
      induction t using TensorProduct.induction_on generalizing w with
      | zero => simp only [map_zero, LinearMap.zero_apply, LinearMap.lTensor_zero]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, LinearMap.lTensor_add, hs, ht]
      | tmul b c =>
        induction w using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add v w hv hw => simp only [map_add, hv, hw]
        | tmul φ x => rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_mul]; rfl
    refine TensorProduct.ext' fun φ x => ?_
    change ev (act X.dual X (Coalgebra.comul a) (φ ⊗ₜ x)) =
      Algebra.ofId k (Module.End k k) (Bialgebra.counitAlgHom k U a) (ev (φ ⊗ₜ x))
    rw [key, mul_antipode_rTensor_comul_apply, AlgHom.commutes, Algebra.ofId_apply,
      Bialgebra.counitAlgHom_apply]
    simp only [LinearMap.lTensor_tmul, Module.algebraMap_end_apply, TensorProduct.tmul_smul,
      map_smul]

/-- The coevaluation `𝟙 ⟶ X ⊗ X*`, `1 ↦ Σ eᵢ ⊗ eⁱ` (Mathlib's `coevaluation`, independent of the
basis): `U`-linear because under `x ⊗ φ ↦ φ(·) x` it is `id`, `b ⊗ c` acts by `ρ(b) ∘ - ∘ ρ(S c)`,
and `a₁ S(a₂) = ε(a)`.
This is `coev_X : 1 → X ⊗ X*` for EGNO's left dual `X*` (Definition 2.10.1, Corollary 5.3.7(i)).
See more: egno-tensor-categories, Corollary 5.3.7(i) (pdf p. 112).
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
noncomputable def coevaluation (X : FDRep k U) : 𝟙_ (FDRep k U) ⟶ X ⊗ X.dual :=
  Hom.mk (_root_.coevaluation k X) fun a => by
    let κ : k →ₗ[k] X.carrier ⊗[k] X.dual.carrier := _root_.coevaluation k X
    let Φ : X.carrier ⊗[k] X.dual.carrier →ₗ[k] Module.End k X :=
      dualTensorHom k X X ∘ₗ (TensorProduct.comm k X (Module.Dual k X)).toLinearMap
    have hΦ : Function.Injective Φ :=
      (dualTensorHom_bijective (R := k) (M := X) (N := X)).injective.comp
        (TensorProduct.comm k X (Module.Dual k X)).injective
    have h1 : Φ (κ 1) = LinearMap.id := by
      refine LinearMap.ext fun y => ?_
      change (dualTensorHom k X X ∘ₗ (TensorProduct.comm k X (Module.Dual k X)).toLinearMap)
        (_root_.coevaluation k X 1) y = y
      simpa [coevaluation_apply_one, map_sum, dualTensorHom_apply] using
        (Module.Basis.ofVectorSpace k X).sum_repr y
    have hA (b c : U) (w : X.carrier ⊗[k] X.dual.carrier) :
        Φ (act X X.dual (b ⊗ₜ c) w) = X.ρ b ∘ₗ Φ w ∘ₗ X.ρ (antipode k c) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_comp, LinearMap.comp_zero]
      | add v w hv hw => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hv, hw]
      | tmul x φ =>
        refine LinearMap.ext fun y => ?_
        let ψ : Module.Dual k X := φ
        change ψ (X.ρ (antipode k c) y) • X.ρ b x = X.ρ b (ψ (X.ρ (antipode k c) y) • x)
        rw [map_smul]
    have key (t : U ⊗[k] U) : Φ (act X X.dual t (κ 1)) =
        X.ρ (LinearMap.mul' k U ((antipode k : U →ₗ[k] U).lTensor U t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
      | tmul b c =>
        rw [hA, h1, LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_mul, LinearMap.id_comp,
          Module.End.mul_eq_comp]
    refine LinearMap.ext_ring (hΦ ?_)
    change Φ (κ (Algebra.ofId k (Module.End k k) (Bialgebra.counitAlgHom k U a) 1)) =
      Φ (act X X.dual (Coalgebra.comul a) (κ 1))
    rw [key, mul_antipode_lTensor_comul_apply, AlgHom.commutes, Algebra.ofId_apply,
      Bialgebra.counitAlgHom_apply, Module.algebraMap_end_apply, map_smul, map_smul, h1,
      Algebra.algebraMap_eq_smul_one]
    rfl

/-- `X*` is a right dual of `X` in Mathlib's sense (`η_ : 𝟙 ⟶ X ⊗ X*`, `ε_ : X* ⊗ X ⟶ 𝟙`): the two
zigzag identities hold already for the underlying linear maps.
In EGNO's words this says that `X*` is a left dual of `X` (Definition 2.10.1, Corollary
5.3.7(i)): EGNO's left dual is the second slot of Mathlib's `ExactPairing`.
See more: egno-tensor-categories, Corollary 5.3.7(i) (pdf p. 112).
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
noncomputable instance exactPairing (X : FDRep k U) : ExactPairing X X.dual where
  coevaluation' := coevaluation X
  evaluation' := evaluation X
  coevaluation_evaluation' := Hom.ext (contractLeft_assoc_coevaluation k X)
  evaluation_coevaluation' := Hom.ext (contractLeft_assoc_coevaluation' k X)

/-- `FDRep k U` is right rigid, with `Xᘁ = X.dual`. Dictionary: Mathlib's `HasRightDual` /
`RightRigidCategory` is EGNO's ⸤left dual⸥ / ⸤has left duals⸥ (Definition 2.10.1, Corollary
5.3.7(i)). In EGNO a left dual of `X` is `X*` with `ev : X* ⊗ X → 1` and `coev : 1 → X ⊗ X*`.
These are Mathlib's `ε_ X Xᘁ` and `η_ X Xᘁ`, so EGNO's left is Mathlib's right.
Here `ε_ X Xᘁ` is `evaluation X`, which is `contractLeft k X` on the underlying spaces.
`η_ X Xᘁ` is `coevaluation X`, which is Mathlib's `coevaluation k X` on the underlying spaces.
These two facts are stated for `ε_` and `η_` as
`HopfAlgebra.FDRep.evaluation_rightDual_toLinearMap` and
`HopfAlgebra.FDRep.coevaluation_rightDual_toLinearMap`; `Xᘁ = X.dual` is
`HopfAlgebra.FDRep.rightDual_eq_dual`.
EGNO's right duals of Corollary 5.3.7(ii) (Mathlib's `LeftRigidCategory`, which need `S`
invertible) are not provided by this instance.
See more: egno-tensor-categories, Corollary 5.3.7(i) (pdf p. 112).
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
noncomputable instance rightRigidCategory : RightRigidCategory (FDRep k U) where
  rightDual X := ⟨X.dual⟩

/-- The evaluation is `contractLeft` on the underlying spaces.
See more: egno-tensor-categories, Corollary 5.3.7(i) (pdf p. 112).
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
@[simp] theorem evaluation_toLinearMap (X : FDRep k U) :
    (evaluation X).toLinearMap = contractLeft k X := rfl
/-- The coevaluation is Mathlib's `coevaluation` on the underlying spaces.
See more: egno-tensor-categories, Corollary 5.3.7(i) (pdf p. 112).
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
@[simp] theorem coevaluation_toLinearMap (X : FDRep k U) :
    (coevaluation X).toLinearMap = _root_.coevaluation k X := rfl

end HopfAlgebra.FDRep
