/-
Evaluations of diagrams in representations as evaluations in modules.
-/
import Canon.Bridge.Proofs.CGP.SlicedFunctor
import Canon.Bridge.Proofs.Hopf.FDRepRibbon

/-!
# Evaluations in representations and in modules

Repackaging a representation as a module is a ribbon transfer, so the evaluation of a coloured
word in the ribbon category of a ribbon Hopf algebra is read in the category of modules.

## Main results

* `HandleCalculus.toModuleTransfer`: the ribbon transfer.
* `HandleCalculus.evalPath_apply_one_eq_module`: the evaluation of a closed coloured word.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HandleCalculus

open Canon Canon.SlicedTangle

universe u v w

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v₀ : A}

/-- Repackaging representations as modules keeps twist and duals. -/
@[instance_reducible]
def toModuleTransfer (hv : Hopf.IsRibbonElement k R v₀)
    (hθ : letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
      TensorCat.IsRibbon (Hopf.FDRep.ribbonCategory hv).1.2) :
    letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory _ hθ
    letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    letI := FinDimModule.ribbonCategory hv.toOther
    letI := Hopf.FDRep.toModuleBraided hv
    CGP.Bridge.RibbonTransfer (Hopf.FDRep.toModule k A) :=
  letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
  letI := TensorCat.toOtherRibbonCategory _ hθ
  letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  letI := FinDimModule.ribbonCategory hv.toOther
  letI := Hopf.FDRep.toModuleBraided hv
  { dual := fun _ => FinDimModule.isoMk (Iso.refl _) fun _ => LinearMap.ext fun _ => rfl
    map_coevaluation := fun X => FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring (by
      show TensorProduct.map LinearMap.id LinearMap.id (coevaluation k X.V 1) = _
      rw [TensorProduct.map_id]
      rfl)))
    map_evaluation := fun _ =>
      FinDimModule.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    map_twist := fun X => Hopf.FDRep.preservesTwist_toModule hv X }

/-- The evaluation of a closed coloured word in representations, at `1`, is its evaluation in
modules. -/
theorem evalPath_apply_one_eq_module (hv : Hopf.IsRibbonElement k R v₀)
    (hθ : letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
      TensorCat.IsRibbon (Hopf.FDRep.ribbonCategory hv).1.2) {κ : Type w}
    (c : κ → Hopf.FDRep k A) {ws : List (Slice κ (NoCoupon κ))} (h : IsPath [] ws []) :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory _ hθ
    ((evalPath c (noCouponMap c) ws h).1 : k →ₗ[k] k) (1 : k)) =
    (letI := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv.toOther
    ((evalPath (fun i => (Hopf.FDRep.toModule k A).obj (c i)) (noCouponMap _) ws h).hom.hom.hom :
      k →ₗ[k] k) (1 : k)) := by
  let : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
  let := TensorCat.toOtherRibbonCategory _ hθ
  let := FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv.toOther
  let := Hopf.FDRep.toModuleBraided hv
  let Φ := Hopf.FDRep.toModule k A
  let D := toModuleTransfer hv hθ
  let g : ∀ {s t : List (TangleEnd κ)}, NoCoupon κ s t →
      CouponColour (Hopf.FDRep k A) (s.map (Prod.map c _root_.id))
        (t.map (Prod.map c _root_.id)) := fun b => b.elim
  have h₁ := evalPath_mapColours (_root_.id : Hopf.FDRep k A → Hopf.FDRep k A) c
    (fun ⦃_ _⦄ (b : CouponColour (Hopf.FDRep k A) _ _) => b) g h
  have h₂ := evalPath_mapColours Φ.obj c D.mapCoupon g h
  rw [show pullCoupon (_root_.id : Hopf.FDRep k A → Hopf.FDRep k A) c
      (fun ⦃_ _⦄ (b : CouponColour (Hopf.FDRep k A) _ _) => b) g = noCouponMap c from
    funext fun _ => funext fun _ => funext fun b => b.elim] at h₁
  rw [show pullCoupon Φ.obj c D.mapCoupon g = noCouponMap (Φ.obj ∘ c) from
    funext fun _ => funext fun _ => funext fun b => b.elim] at h₂
  have h₃ := D.endsIso_hom_comp_evalPath (s := []) (t := []) (h.mapColours c g)
  have e₁ := congrArg (fun m => (m.1 : k →ₗ[k] k) (1 : k)) h₁
  have e₂ := congrArg (fun m => (m.hom.hom.hom : k →ₗ[k] k) (1 : k)) h₂
  have e₃ := congrArg (fun m => (m.hom.hom.hom : k →ₗ[k] k) (1 : k)) h₃
  exact e₁.trans (e₃.trans e₂.symm)

end HandleCalculus

end
