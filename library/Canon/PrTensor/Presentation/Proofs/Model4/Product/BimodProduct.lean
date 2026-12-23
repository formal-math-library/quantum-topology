import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Products
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCode
import Canon.PrTensor.Presentation.Proofs.Model4.Product.BimoduleSlots
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentralProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CodedPairCrossing
import Canon.PrTensor.Presentation.Proofs.Model4.Product.EdgeSystemProduct

/-!
# Products of centred collages of centered bimodule categories

A product of centered bimodule categories is, on codes, a product of their centred collages on
`[1]`: at both points it is that of the central algebras, and a product of cells is crossed by the
pair of centerings, because the centered structure of a product at the slots is the pair of those
of the factors.

## Main definitions

* `BraidedDualizability.BrTensModel.bimodProduct`: the product of centred collages.

## Main results

* `BraidedDualizability.BrTensModel.bimodProduct_source`,
  `BraidedDualizability.BrTensModel.bimodProduct_target`: its values at the two points.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal bimoduleCategory

variable {k : Type u} [Field k] {A A' AA B B' BB : PrTensor.BrTensCat k}
  {C D : PrTensor.CentralAlg A B} {C' D' : PrTensor.CentralAlg A' B'}
  {CC DD : PrTensor.CentralAlg AA BB} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {PC : PrTensor.CentralAlg.Product C C' PA PB CC}
  {PD : PrTensor.CentralAlg.Product D D' PA PB DD} {M : PrTensor.CenteredBimod C D}
  {M' : PrTensor.CenteredBimod C' D'} {R : PrTensor.CenteredBimod CC DD}
  (P : PrTensor.CenteredBimod.Product M M' PC PD R)

/-- The product of collages underneath a product of centered bimodule categories. -/
abbrev bimodCollageProduct :
    CollageProduct (centeredCollage M).collage (centeredCollage M').collage
      (centeredCollage R).collage :=
  TensModel.BimoduleProduct.collageProduct (toBimoduleProduct P.toExternalProduct)

-- Rewriting matches the slots of a product only up to unfolding its composite functors.
set_option backward.isDefEq.respectTransparency false in
/-- The centering at an object that maps to the image of a pair of first slots is the pair of
centerings, through the composite comparisons. -/
theorem leftCentering_pair (x : A.carrier × A'.carrier) {c : AA.carrier}
    (t : c ⟶ PA.functor.obj x) (z : M.carrier × M'.carrier) :
    ((CC.left.map t).f ≫ (slotIsoLeft PC x).hom) ⊵ₗ
          (toBimoduleProduct P.toExternalProduct).box.obj z ≫
        ((toBimoduleProduct P.toExternalProduct).leftIso
            ((C.left.obj x.1).1, (C'.left.obj x.2).1) z).hom ≫
          (toBimoduleProduct P.toExternalProduct).box.map
            ((M.centering (x.1, 𝟙_ B.bop.carrier) z.1).hom ×ₘ
              (M'.centering (x.2, 𝟙_ B'.bop.carrier) z.2).hom) =
      (R.centering (c, 𝟙_ BB.bop.carrier)
          ((toBimoduleProduct P.toExternalProduct).box.obj z)).hom ≫
        (toBimoduleProduct P.toExternalProduct).box.obj z ⊴ᵣ
            ((DD.left.map t).f ≫ (slotIsoLeft PD x).hom) ≫
          ((toBimoduleProduct P.toExternalProduct).rightIso z
            ((D.left.obj x.1).1, (D'.left.obj x.2).1)).hom := by
  let m := (P.toExternalProduct.functor.obj z.1).obj z.2
  change ((CC.left.map t).f ≫ (slotIsoLeft PC x).hom) ⊵ₗ m ≫
      (P.toExternalProduct.leftIso _ _ z.1 z.2).inv ≫
        (P.toExternalProduct.functor.map (M.centering (x.1, 𝟙_ B.bop.carrier) z.1).hom).app
            ((C'.left.obj x.2).1 ⊙ₗ z.2) ≫
          (P.toExternalProduct.functor.obj (z.1 ⊙ᵣ (D.left.obj x.1).1)).map
            (M'.centering (x.2, 𝟙_ B'.bop.carrier) z.2).hom =
    (R.centering (c, 𝟙_ BB.bop.carrier) m).hom ≫
      m ⊴ᵣ ((DD.left.map t).f ≫ (slotIsoLeft PD x).hom) ≫
        (P.toExternalProduct.rightIso _ _ _ _).inv
  have hn : (CC.left.map t).f ⊵ₗ m ≫ (R.centering (PA.functor.obj x, 𝟙_ BB.bop.carrier) m).hom =
      (R.centering (c, 𝟙_ BB.bop.carrier) m).hom ≫ m ⊴ᵣ (DD.left.map t).f :=
    (isCenteredCrossing_left R).naturality_left t m
  rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
    Category.assoc, Category.assoc]
  refine Eq.trans (congrArg (_ ≫ ·) ?_)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _)))
  rw [reassoc_of% (centering_slotLeft P x z.1 z.2)]
  exact congrArg (_ ≫ _ ≫ _ ≫ ·)
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)).symm

-- Rewriting matches the slots of a product only up to unfolding its composite functors.
set_option backward.isDefEq.respectTransparency false in
/-- The centering at an object that maps to the image of a pair of second slots is the pair of
centerings, through the composite comparisons. -/
theorem rightCentering_pair (y : B.carrier × B'.carrier) {c : BB.carrier}
    (t : c ⟶ PB.functor.obj y) (z : M.carrier × M'.carrier) :
    ((CC.right.map t).f ≫ (slotIsoRight PC y).hom) ⊵ₗ
          (toBimoduleProduct P.toExternalProduct).box.obj z ≫
        ((toBimoduleProduct P.toExternalProduct).leftIso
            ((C.right.obj y.1).1, (C'.right.obj y.2).1) z).hom ≫
          (toBimoduleProduct P.toExternalProduct).box.map
            ((M.centering (𝟙_ A.carrier, y.1) z.1).hom ×ₘ
              (M'.centering (𝟙_ A'.carrier, y.2) z.2).hom) =
      (R.centering (𝟙_ AA.carrier, c)
          ((toBimoduleProduct P.toExternalProduct).box.obj z)).hom ≫
        (toBimoduleProduct P.toExternalProduct).box.obj z ⊴ᵣ
            ((DD.right.map t).f ≫ (slotIsoRight PD y).hom) ≫
          ((toBimoduleProduct P.toExternalProduct).rightIso z
            ((D.right.obj y.1).1, (D'.right.obj y.2).1)).hom := by
  let m := (P.toExternalProduct.functor.obj z.1).obj z.2
  change ((CC.right.map t).f ≫ (slotIsoRight PC y).hom) ⊵ₗ m ≫
      (P.toExternalProduct.leftIso _ _ z.1 z.2).inv ≫
        (P.toExternalProduct.functor.map (M.centering (𝟙_ A.carrier, y.1) z.1).hom).app
            ((C'.right.obj y.2).1 ⊙ₗ z.2) ≫
          (P.toExternalProduct.functor.obj (z.1 ⊙ᵣ (D.right.obj y.1).1)).map
            (M'.centering (𝟙_ A'.carrier, y.2) z.2).hom =
    (R.centering (𝟙_ AA.carrier, c) m).hom ≫
      m ⊴ᵣ ((DD.right.map t).f ≫ (slotIsoRight PD y).hom) ≫
        (P.toExternalProduct.rightIso _ _ _ _).inv
  have hn : (CC.right.map t).f ⊵ₗ m ≫ (R.centering (𝟙_ AA.carrier, PB.functor.obj y) m).hom =
      (R.centering (𝟙_ AA.carrier, c) m).hom ≫ m ⊴ᵣ (DD.right.map t).f :=
    (isCenteredCrossing_right R).naturality_left t m
  rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
    Category.assoc, Category.assoc]
  refine Eq.trans (congrArg (_ ≫ ·) ?_)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _)))
  rw [reassoc_of% (centering_slotRight P y z.1 z.2)]
  exact congrArg (_ ≫ _ ≫ _ ≫ ·)
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)).symm

/-- A product of cells of the edge is crossed by the pair of crossings of the first categories. -/
theorem leftCross (g : (0 : Fin 2) ≤ 1) (a : BrCode A) (a' : BrCode A')
    (X : (centeredCollage M).collage.Cell 0 1 g) (Y : (centeredCollage M').collage.Cell 0 1 g) :
    (centeredCollage R).collage.mulRight le_rfl g ((centralProduct PC).left.iso 0 a a').hom
          ((bimodCollageProduct P).obj g X Y) ≫
        ((bimodCollageProduct P).interchange le_rfl g _ _ X Y).hom ≫
          (bimodCollageProduct P).map g ((centeredCollage M).left.cross g a X).hom
            ((centeredCollage M').left.cross g a' Y).hom =
      ((centeredCollage R).left.cross g ((brCodedBox PA).obj (a, a'))
          ((bimodCollageProduct P).obj g X Y)).hom ≫
        (centeredCollage R).collage.mulLeft g le_rfl ((bimodCollageProduct P).obj g X Y)
            ((centralProduct PD).left.iso 0 a a').hom ≫
          ((bimodCollageProduct P).interchange g le_rfl X Y _ _).hom := by
  let t : (brDecode AA).obj ((brCodedBox PA).obj (a, a')) ⟶
      PA.functor.obj ((brDecode A).obj a, (brDecode A').obj a') :=
    (brCodedBoxIso PA).hom.app (a, a')
  have h := codedCrossing_pair (toBimoduleProduct P.toExternalProduct)
    (eM := M.centering ((brDecode A).obj a, 𝟙_ B.bop.carrier))
    (eM' := M'.centering ((brDecode A').obj a', 𝟙_ B'.bop.carrier))
    (eR := R.centering ((brDecode AA).obj ((brCodedBox PA).obj (a, a')), 𝟙_ BB.bop.carrier))
    (centering_natural R _)
    (fun z ↦ leftCentering_pair P ((brDecode A).obj a, (brDecode A').obj a') t z)
    _ _ _ _ _ _
    (decode_map_encode_pair (tensProduct PC.toProduct) (CC.left.map t).f
      (slotIsoLeft PC ((brDecode A).obj a, (brDecode A').obj a')).hom)
    (decode_map_encode_pair (tensProduct PD.toProduct) (DD.left.map t).f
      (slotIsoLeft PD ((brDecode A).obj a, (brDecode A').obj a')).hom) X Y
  exact (congrArg (_ ≫ _ ≫ ·) (TensModel.bimap_curry _ _ _)).trans h

/-- A product of cells of the edge is crossed by the pair of crossings of the second categories. -/
theorem rightCross (g : (0 : Fin 2) ≤ 1) (b : BrCode B) (b' : BrCode B')
    (X : (centeredCollage M).collage.Cell 0 1 g) (Y : (centeredCollage M').collage.Cell 0 1 g) :
    (centeredCollage R).collage.mulRight le_rfl g ((centralProduct PC).right.iso 0 b b').hom
          ((bimodCollageProduct P).obj g X Y) ≫
        ((bimodCollageProduct P).interchange le_rfl g _ _ X Y).hom ≫
          (bimodCollageProduct P).map g ((centeredCollage M).right.cross g b X).hom
            ((centeredCollage M').right.cross g b' Y).hom =
      ((centeredCollage R).right.cross g ((brCodedBox PB).obj (b, b'))
          ((bimodCollageProduct P).obj g X Y)).hom ≫
        (centeredCollage R).collage.mulLeft g le_rfl ((bimodCollageProduct P).obj g X Y)
            ((centralProduct PD).right.iso 0 b b').hom ≫
          ((bimodCollageProduct P).interchange g le_rfl X Y _ _).hom := by
  let t : (brDecode BB).obj ((brCodedBox PB).obj (b, b')) ⟶
      PB.functor.obj ((brDecode B).obj b, (brDecode B').obj b') :=
    (brCodedBoxIso PB).hom.app (b, b')
  have h := codedCrossing_pair (toBimoduleProduct P.toExternalProduct)
    (eM := M.centering (𝟙_ A.carrier, (brDecode B).obj b))
    (eM' := M'.centering (𝟙_ A'.carrier, (brDecode B').obj b'))
    (eR := R.centering (𝟙_ AA.carrier, (brDecode BB).obj ((brCodedBox PB).obj (b, b'))))
    (centering_natural R _)
    (fun z ↦ rightCentering_pair P ((brDecode B).obj b, (brDecode B').obj b') t z)
    _ _ _ _ _ _
    (decode_map_encode_pair (tensProduct PC.toProduct) (CC.right.map t).f
      (slotIsoRight PC ((brDecode B).obj b, (brDecode B').obj b')).hom)
    (decode_map_encode_pair (tensProduct PD.toProduct) (DD.right.map t).f
      (slotIsoRight PD ((brDecode B).obj b, (brDecode B').obj b')).hom) X Y
  exact (congrArg (_ ≫ _ ≫ ·) (TensModel.bimap_curry _ _ _)).trans h

/-- A product of centered bimodule categories is a product of their centred collages. -/
def bimodProduct :
    CentredProduct (brCodedBox PA) (brCodedBox PB) (centeredCollage M) (centeredCollage M')
      (centeredCollage R) where
  product := bimodCollageProduct P
  left := .ofEdge (centralProduct PC).left (centralProduct PD).left
    fun g a a' X Y ↦ leftCross P g a a' X Y
  right := .ofEdge (centralProduct PC).right (centralProduct PD).right
    fun g b b' X Y ↦ rightCross P g b b' X Y

/-- At the first point the product is that of the sources. -/
theorem bimodProduct_source :
    (bimodProduct P).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom = centralProduct PC :=
  rfl

/-- At the second point the product is that of the targets. -/
theorem bimodProduct_target :
    (bimodProduct P).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom = centralProduct PD :=
  rfl

end BraidedDualizability.BrTensModel

end
