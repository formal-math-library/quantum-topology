import Canon.BraidedDualizability.Base.Proofs.CenteredProduct

/-!
# Centered structures of products of centered bimodule categories at the slots

A presentation of a centered bimodule category as a product gives its centered structure at the
images of pairs of the first slots, and of pairs of the second slots, as the pair of the centered
structures of the factors, through the comparisons of the central functors at these slots.

## Main results

* `BraidedDualizability.BrTensModel.centering_slotLeft`: at pairs of the first slots;
* `BraidedDualizability.BrTensModel.centering_slotRight`: at pairs of the second slots.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open PrTensor

variable {k : Type u} [Field k] {A A' AA B B' BB : BrTensCat k} {C D : CentralAlg A B}
  {C' D' : CentralAlg A' B'} {CC DD : CentralAlg AA BB} {PA : BrTensCat.Product A A' AA}
  {PB : BrTensCat.Product B B' BB} {PC : CentralAlg.Product C C' PA PB CC}
  {PD : CentralAlg.Product D D' PA PB DD} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
  {R : CenteredBimod CC DD} (P : CenteredBimod.Product M M' PC PD R)

/-- The centered structure of a product at any object that maps to the image of a pair of pairs
is the pair of the centered structures, read through that map. -/
theorem centering_through (p : A.carrier × B.bop.carrier) (p' : A'.carrier × B'.bop.carrier)
    {u : AA.carrier × BB.bop.carrier}
    (f : u ⟶ (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2)))
    (m : M.carrier) (m' : M'.carrier) :
    (R.centering u ((P.toExternalProduct.functor.obj m).obj m')).hom ≫
        (P.toExternalProduct.functor.obj m).obj m' ⊴ᵣ
          ((DD.functor.map f).f ≫ (PD.centralIso p p').inv) =
      ((CC.functor.map f).f ≫ (PC.centralIso p p').inv) ⊵ₗ
          (P.toExternalProduct.functor.obj m).obj m' ≫
        (P.toExternalProduct.leftIso (C.functor.obj p).1 (C'.functor.obj p').1 m m').inv ≫
          (P.toExternalProduct.functor.map (M.centering p m).hom).app
              ((C'.functor.obj p').1 ⊙ₗ m') ≫
            (P.toExternalProduct.functor.obj (m ⊙ᵣ (D.functor.obj p).1)).map
                (M'.centering p' m').hom ≫
              (P.toExternalProduct.rightIso m m' (D.functor.obj p).1
                (D'.functor.obj p').1).hom := by
  have h := R.centering_naturality f (𝟙 ((P.toExternalProduct.functor.obj m).obj m'))
  rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
  rw [MonoidalRightAction.actionHomRight_comp, ← Category.assoc, ← h, Category.assoc,
    P.centering_eq, MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalRightAction.actionHomRight_id, Category.comp_id]

/-- At a pair of the first slots the centered structure of a product is the pair of those of the
factors. -/
theorem centering_slotLeft (x : A.carrier × A'.carrier) (m : M.carrier) (m' : M'.carrier) :
    (R.centering (PA.functor.obj x, 𝟙_ BB.bop.carrier)
          ((P.toExternalProduct.functor.obj m).obj m')).hom ≫
        (P.toExternalProduct.functor.obj m).obj m' ⊴ᵣ (slotIsoLeft PD x).hom =
      (slotIsoLeft PC x).hom ⊵ₗ (P.toExternalProduct.functor.obj m).obj m' ≫
        (P.toExternalProduct.leftIso (C.left.obj x.1).1 (C'.left.obj x.2).1 m m').inv ≫
          (P.toExternalProduct.functor.map (M.centering (x.1, 𝟙_ B.bop.carrier) m).hom).app
              ((C'.left.obj x.2).1 ⊙ₗ m') ≫
            (P.toExternalProduct.functor.obj (m ⊙ᵣ (D.left.obj x.1).1)).map
                (M'.centering (x.2, 𝟙_ B'.bop.carrier) m').hom ≫
              (P.toExternalProduct.rightIso m m' (D.left.obj x.1).1 (D'.left.obj x.2).1).hom :=
  centering_through P (x.1, 𝟙_ B.bop.carrier) (x.2, 𝟙_ B'.bop.carrier)
    (Prod.mkHom (𝟙 (PA.functor.obj x)) (ε PB.functor)) m m'

/-- At a pair of the second slots the centered structure of a product is the pair of those of
the factors. -/
theorem centering_slotRight (y : B.carrier × B'.carrier) (m : M.carrier) (m' : M'.carrier) :
    (R.centering (𝟙_ AA.carrier, PB.functor.obj y)
          ((P.toExternalProduct.functor.obj m).obj m')).hom ≫
        (P.toExternalProduct.functor.obj m).obj m' ⊴ᵣ (slotIsoRight PD y).hom =
      (slotIsoRight PC y).hom ⊵ₗ (P.toExternalProduct.functor.obj m).obj m' ≫
        (P.toExternalProduct.leftIso (C.right.obj y.1).1 (C'.right.obj y.2).1 m m').inv ≫
          (P.toExternalProduct.functor.map (M.centering (𝟙_ A.carrier, y.1) m).hom).app
              ((C'.right.obj y.2).1 ⊙ₗ m') ≫
            (P.toExternalProduct.functor.obj (m ⊙ᵣ (D.right.obj y.1).1)).map
                (M'.centering (𝟙_ A'.carrier, y.2) m').hom ≫
              (P.toExternalProduct.rightIso m m' (D.right.obj y.1).1 (D'.right.obj y.2).1).hom :=
  centering_through P (𝟙_ A.carrier, y.1) (𝟙_ A'.carrier, y.2)
    (Prod.mkHom (ε PA.functor) (𝟙 (PB.functor.obj y))) m m'

end BraidedDualizability.BrTensModel

end
