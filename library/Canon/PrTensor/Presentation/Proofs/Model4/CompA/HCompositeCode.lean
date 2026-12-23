import Canon.BraidedDualizability.RigidBrTens.Proofs.HCompositeForward
import Canon.PrTensor.Presentation.Proofs.Model.ExternalCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCode
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CodedProj

/-!
# The product of the codes in a horizontal composite

The balanced functor of a horizontal composite of centered bimodule categories respects the
componentwise actions along the projections of the two composites of central algebras. On codes
it is a product of collages on an edge, over the products of the two composites.

## Main definitions

* `BraidedDualizability.BrTensModel.hcompositeMap`: the balanced functor with its comparisons of
  the componentwise actions.
* `BraidedDualizability.BrTensModel.hcompositeProduct`: the product of the coded collages.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel
open TensModel.TensorCatBimodule (decodeActionMap)

universe u

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- Inverse morphisms of acting objects cancel on the left. -/
theorem actionHomLeft_cancel {P R : Type*} [Category P] [MonoidalCategory P] [Category R]
    [MonoidalLeftAction P R] {p p' : P} {f : p ⟶ p'} {g : p' ⟶ p} (e : f ≫ g = 𝟙 p) {r w : R}
    (t : p ⊙ₗ r ⟶ w) : f ⊵ₗ r ≫ g ⊵ₗ r ≫ t = t := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, e, MonoidalLeftAction.id_actionHomLeft,
    Category.id_comp]

/-- Inverse morphisms of acting objects cancel on the right. -/
theorem actionHomRight_cancel {P R : Type*} [Category P] [MonoidalCategory P] [Category R]
    [MonoidalRightAction P R] {p p' : P} {f : p ⟶ p'} {g : p' ⟶ p} (e : f ≫ g = 𝟙 p) {r w : R}
    (t : r ⊙ᵣ p ⟶ w) : r ⊴ᵣ f ≫ r ⊴ᵣ g ≫ t = t := by
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, e, MonoidalRightAction.actionHomRight_id,
    Category.id_comp]

/-- The balanced functor of a horizontal composite, as a functor of pairs. -/
abbrev hcompositePair : M.carrier × N.carrier ⥤ Q.carrier :=
  Functor.uncurry.obj h.functor.functor

/-- The balanced functor of a horizontal composite is compatible with the componentwise actions. -/
def hcompositeMap : Canon.ActionMap (compositeProj cC) (compositeProj cD)
    (fun (x : C₁.carrier × C₂.carrier) (m : M.carrier × N.carrier)
        (y : D₁.carrier × D₂.carrier) ↦
      Iso.prod (Canon.BimoduleCategory.middle k x.1 m.1 y.1)
        (Canon.BimoduleCategory.middle k x.2 m.2 y.2))
    (fun (p : CC.carrier) (r : Q.carrier) (q : DD.carrier) ↦
      Canon.BimoduleCategory.middle k p r q)
    (hcompositePair h) where
  left x m := (hcompositeForward h).leftIso x m.1 m.2
  left_naturality f _ _ g :=
    ((hcompositeForward h).leftIso_naturality f g.1 g.2).trans rfl
  left_assoc x x' m :=
    (congrArg (_ ≫ ·) ((hcompositeForward h).leftIso_assoc x x' m.1 m.2)).trans
      (actionHomLeft_cancel (Functor.Monoidal.μ_δ (compositeProj cC) x x') _)
  left_unit m :=
    (congrArg (_ ≫ ·) ((hcompositeForward h).leftIso_unit m.1 m.2)).trans
      (actionHomLeft_cancel (Functor.Monoidal.ε_η (compositeProj cC)) _)
  right m y := (hcompositeForward h).rightIso m.1 m.2 y
  right_naturality g _ _ f :=
    ((hcompositeForward h).rightIso_naturality g.1 g.2 f).trans rfl
  right_assoc m y y' :=
    (congrArg (_ ≫ ·) ((hcompositeForward h).rightIso_assoc m.1 m.2 y y')).trans
      (actionHomRight_cancel (Functor.Monoidal.μ_δ (compositeProj cD) y y') _)
  right_unit m :=
    (congrArg (_ ≫ ·) ((hcompositeForward h).rightIso_unit m.1 m.2)).trans
      (actionHomRight_cancel (Functor.Monoidal.ε_η (compositeProj cD)) _)
  middle x m y := (hcompositeForward h).actions_commute x m.1 m.2 y

/-- The code of a centered bimodule category. -/
abbrev BimodCode {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
    (M : PrTensor.CenteredBimod C D) : Type (u + 1) :=
  (TensorCatBimodule.code (bimod M.toBimodCatB)).Obj

/-- The code of the source algebra acts on a centered bimodule category. -/
@[implicit_reducible]
def decodedLeftAct {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
    (M : PrTensor.CenteredBimod C D) : MonoidalLeftAction (AlgCode C) M.carrier :=
  TensorCatBimodule.decodedLeftAction (bimod M.toBimodCatB)

/-- The code of the target algebra acts on a centered bimodule category. -/
@[implicit_reducible]
def decodedRightAct {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
    (M : PrTensor.CenteredBimod C D) : MonoidalRightAction (AlgCode D) M.carrier :=
  TensorCatBimodule.decodedRightAction (bimod M.toBimodCatB)

/-- A centered bimodule category is a bimodule category over the codes of its algebras. -/
@[implicit_reducible]
def decodedBimod {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
    (M : PrTensor.CenteredBimod C D) :
    letI := decodedLeftAct M
    letI := decodedRightAct M
    Canon.BimoduleCategory k (AlgCode C) (AlgCode D) M.carrier :=
  TensorCatBimodule.decodedBimodule (bimod M.toBimodCatB)

attribute [local instance] decodedLeftAct decodedRightAct decodedBimod

/-- The balanced functor of a horizontal composite on codes. -/
abbrev hcompositeCode : BimodCode M × BimodCode N ⥤ BimodCode Q :=
  ((TensorCatBimodule.decode (bimod M.toBimodCatB)).toFunctor.prod
    (TensorCatBimodule.decode (bimod N.toBimodCatB)).toFunctor ⋙ hcompositePair h) ⋙
      (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor

/-- The coded balanced functor of a horizontal composite is compatible with the componentwise
actions of codes. -/
def hcompositeCodeMap : Canon.ActionMap (compositeCode cC) (compositeCode cD)
    (fun (x : AlgCode C₁ × AlgCode C₂) (m : BimodCode M × BimodCode N)
        (y : AlgCode D₁ × AlgCode D₂) ↦
      Iso.prod (Canon.BimoduleCategory.middle k x.1 m.1 y.1)
        (Canon.BimoduleCategory.middle k x.2 m.2 y.2))
    (fun (p : AlgCode CC) (r : BimodCode Q) (q : AlgCode DD) ↦
      Canon.BimoduleCategory.middle k p r q)
    (hcompositeCode h) :=
  ((((decodeActionMap (bimod M.toBimodCatB)).prod (decodeActionMap (bimod N.toBimodCatB))).comp
    (hcompositeMap h)).change (compositeCodeIso cC) (compositeCodeIso cD)
      (fun f r q ↦ Canon.BimoduleCategory.middle_naturality_left f r q)
      (fun p r _ _ g ↦ Canon.BimoduleCategory.middle_naturality_right
        p r g)).restrictTarget.postcomp
    (TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor
    (TensorCatBimodule.encode (bimod Q.toBimodCatB)).μ_middle

/-- The coded balanced functor of a horizontal composite is cocontinuous bilinear. -/
theorem isCocontinuousBilinear_hcompositeCode :
    Canon.IsCocontinuousBilinear k (Functor.curry.obj (hcompositeCode h)) := by
  have e₀ : Canon.IsCocontinuousBilinear k h.functor.functor :=
    ((isRelativeDeligneKellyProduct_iff _).1 h.isRelativeDeligneKellyProduct).isCocontinuousBilinear
  have e : Canon.IsCocontinuousBilinear k (Functor.curry.obj (hcompositePair h)) :=
    e₀.of_iso (NatIso.ofComponents (fun m ↦ NatIso.ofComponents (fun n ↦ Iso.refl _)))
  have e' := (e.prod_comp (TensorCatBimodule.isCocontinuousLinear_decode (bimod M.toBimodCatB))
    (TensorCatBimodule.isCocontinuousLinear_decode (bimod N.toBimodCatB))).comp k
      (TensorCatBimodule.isCocontinuousLinear_encode (bimod Q.toBimodCatB))
  exact e'.of_iso (NatIso.ofComponents (fun m ↦ NatIso.ofComponents (fun n ↦ Iso.refl _)))

/-- The product of the coded collages of a horizontal composite. -/
def hcompositeProduct :
    CollageProduct (TensorCatBimodule.collage (bimod M.toBimodCatB))
      (TensorCatBimodule.collage (bimod N.toBimodCatB))
      (TensorCatBimodule.collage (bimod Q.toBimodCatB)) :=
  Collage.edgeProduct (compositeCode cC)
    (isCocontinuousBilinear_codedPair (compositeProj_bilinear cC)) (compositeCode cD)
    (isCocontinuousBilinear_codedPair (compositeProj_bilinear cD))
    (isCocontinuousBilinear_hcompositeCode h) (hcompositeCodeMap h)

end BraidedDualizability.BrTensModel

end
