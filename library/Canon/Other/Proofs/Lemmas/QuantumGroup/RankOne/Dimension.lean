import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Balancing
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalObject
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Ribbon
import Mathlib.LinearAlgebra.Trace

/-!
# The dimension of the natural module of quantum `sl₂`

A ribbon category whose twist is the balancing of a pivotal structure has the dimensions of that
structure; so for the R-matrix the natural module has the trace `q + q⁻¹` of `K`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- When the twist is the balancing of a pivotal structure, the dimensions of the ribbon category
are those of that structure. -/
theorem catDim_eq_of_twist_eq_pivotalBalancing [P : PivotalCategory C] [R : RibbonCategory C]
    (X : C) (h : (RibbonCategory.twist X).hom = (@pivotalBalancing _ _ _ _ _ P X).hom) :
    @catDim C _ _ _ RibbonCategory.pivotalCategory X = @catDim C _ _ _ P X := by
  show leftQuantumTrace (RibbonCategory.pivotalIso X).hom = _
  rw [RibbonCategory.pivotalIso, Iso.trans_hom, asIso_hom, h,
    pivotalBalancing_comp_drinfeldMorphism]
  rfl

namespace LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  [(tiltingModules (typeA 1) ζ).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)]
  [BraidedCategory (tiltingModules (typeA 1) ζ).FullSubcategory]

open NaturalModule in
/-- The natural module has dimension `q + q⁻¹`. -/
theorem catDim_rMatrixRibbonOf_natural (hs : s ^ 2 = ζ) (hβ : IsRankOneBraiding ζ s) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    letI := rMatrixRibbonOf hs hβ
    catDim (naturalTiltingObject ζ) = ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) •
      𝟙 (𝟙_ (tiltingModules (typeA 1) ζ).FullSubcategory) := by
  let := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  let P := tiltingPivotal ζ
  let R := rMatrixRibbonOf hs hβ
  let := naturalModule (k := k) ζ
  let := naturalScalarTower (k := k) ζ
  rw [catDim_eq_of_twist_eq_pivotalBalancing (P := P) (naturalTiltingObject ζ) rfl, ← catTrace_id]
  refine ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    LinearMap.ext_ring ?_
  let X := (naturalTiltingObject (k := k) ζ).obj
  refine (FGModuleCatPivotal.catTrace_eq_trace k X.toFGModuleCat
    (FGModuleCat.ofHom (X.action (pivotalElement (typeA 1) ζ)))).trans ?_
  let f : (Fin 2 → k) →ₗ[k] Fin 2 → k := X.action (pivotalElement (typeA 1) ζ)
  show LinearMap.trace k (Fin 2 → k) f = ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) * (1 : k)
  rw [mul_one, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin 2)), Matrix.trace,
    Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_repr, Pi.basisFun_apply,
    Pi.basisFun_apply]
  have h0 : f (Pi.single 0 1) = (ζ : k) • Pi.single 0 1 := by
    have e : (Pi.single 0 1 : Fin 2 → k) = vPos := by funext j; fin_cases j <;> simp [vPos]
    rw [e]
    refine (pivotalElement_smul_of_mem (vPos_mem ζ)).trans ?_
    simp
  have h1 : f (Pi.single 1 1) = ((ζ⁻¹ : kˣ) : k) • Pi.single 1 1 := by
    have e : (Pi.single 1 1 : Fin 2 → k) = vNeg := by funext j; fin_cases j <;> simp [vNeg]
    rw [e]
    refine (pivotalElement_smul_of_mem (vNeg_mem ζ)).trans ?_
    simp
  rw [h0, h1]
  simp

end LusztigSpecialisation

end Canon

end
