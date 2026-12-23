import Canon.BraidedDualizability.Base.Proofs.CenteredProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Product.BraidedPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CenterComparison
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CenterSystems
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PlaneFlip
import Canon.PrTensor.Presentation.Proofs.Model4.Product.SwapPair

/-!
# Products of centred collages of central algebras

A product of central algebras gives, on each of the two slots, a comparison of the functors to
Drinfeld centres. Moved to the codes, these make the collage of the code of the product the product
of the centred collages of the factors.

## Main definitions

* `BraidedDualizability.BrTensModel.slotComparisonLeft`,
  `BraidedDualizability.BrTensModel.slotComparisonRight`: the comparisons at the slots;
* `BraidedDualizability.BrTensModel.centralProduct`: the product of centred collages.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal swapPairMonoidal

variable {A A' AA B B' BB : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {C' : PrTensor.CentralAlg A' B'} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {E : PrTensor.CentralAlg AA BB}
  (P : PrTensor.CentralAlg.Product C C' PA PB E)

/-- A product of central algebras compares the functors to centres on the first slots. -/
def slotComparisonLeft :
    CenterComparison P.toProduct.functor PA.functor C.left C'.left E.left where
  iso a a' := slotIsoLeft P (a, a')
  naturality f _ _ f' := slotIsoLeft_naturality P (f ×ₘ f')
  tensor a b a' b' := (slotIsoLeft_tensor P (a, a') (b, b')).symm.trans (Category.assoc _ _ _)
  unit := (Category.assoc _ _ _).symm.trans (slotIsoLeft_unit P)
  crossing a a' x y := by
    have h := congrArg (· ≫ μ P.toProduct.functor (x, y) _) (slotIsoLeft_crossing P (a, a') (x, y))
    simp only [Canon.pairCrossing, Category.assoc, Functor.Monoidal.δ_μ] at h
    exact (congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)).symm.trans h.symm

/-- A product of central algebras compares the functors to centres on the second slots. -/
def slotComparisonRight :
    CenterComparison P.toProduct.functor PB.functor
      (C.right : B.carrier ⥤ Center C.carrier) (C'.right : B'.carrier ⥤ Center C'.carrier)
      (E.right : BB.carrier ⥤ Center E.carrier) where
  iso b b' := slotIsoRight P (b, b')
  naturality f _ _ f' := slotIsoRight_naturality P (f ×ₘ f')
  tensor a b a' b' := (slotIsoRight_tensor P (a, a') (b, b')).symm.trans (Category.assoc _ _ _)
  unit := (Category.assoc _ _ _).symm.trans (slotIsoRight_unit P)
  crossing a a' x y := by
    have h := congrArg (· ≫ μ P.toProduct.functor (x, y) _) (slotIsoRight_crossing P (a, a') (x, y))
    simp only [Canon.pairCrossing, Category.assoc, Functor.Monoidal.δ_μ] at h
    exact (congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)).symm.trans h.symm

/-- A coded product of braided tensor categories decodes to the product. -/
abbrev brCodedBoxIso {X Y Z : PrTensor.BrTensCat k} (T : PrTensor.BrTensCat.Product X Y Z) :
    brCodedBox T ⋙ brDecode Z ≅ (brDecode X).prod (brDecode Y) ⋙ T.functor :=
  TensModel.TensorCatProduct.codedBoxIso (tensProduct (toTensProduct T))

/-- The comparison of a coded product with the product is monoidal, by name. -/
theorem codedBoxIso_isMonoidal {S S' SS : Canon.TensorCat.{u, u, u + 1} k}
    (e : Canon.TensorCatProduct S S' SS) :
    NatTrans.IsMonoidal (TensModel.TensorCatProduct.codedBoxIso e).hom :=
  inferInstance

instance {X Y Z : PrTensor.BrTensCat k} (T : PrTensor.BrTensCat.Product X Y Z) :
    NatTrans.IsMonoidal (brCodedBoxIso T).hom :=
  codedBoxIso_isMonoidal _

/-- The coded box of a product of central algebras. -/
abbrev algCodedBox : AlgCode C × AlgCode C' ⥤ AlgCode E :=
  TensModel.TensorCatProduct.codedBox (tensProduct P.toProduct)

/-- The comparison on the first slots, on codes. -/
def codedLeftComparison :
    CenterComparison (((algDecode C).prod (algDecode C') ⋙ P.toProduct.functor) ⋙ algEncode E)
      (brCodedBox PA) (codedLeftCenter C) (codedLeftCenter C') (codedLeftCenter E) :=
  ((slotComparisonLeft P).push (algDecode C) (algEncode C) (algEncodeDecodeIso C) (algDecode C')
    (algEncode C') (algEncodeDecodeIso C') (algDecode E) (algEncode E)
      (algEncodeDecodeIso E)).precomp (brDecode A) (brDecode A') (brDecode AA) (brCodedBoxIso PA)

/-- The comparison on the second slots, on codes. -/
def codedRightComparison :
    CenterComparison (((algDecode C).prod (algDecode C') ⋙ P.toProduct.functor) ⋙ algEncode E)
      (brCodedBox PB) (codedRightCenter C) (codedRightCenter C') (codedRightCenter E) :=
  ((slotComparisonRight P).push (algDecode C) (algEncode C) (algEncodeDecodeIso C) (algDecode C')
    (algEncode C') (algEncodeDecodeIso C') (algDecode E) (algEncode E)
      (algEncodeDecodeIso E)).precomp (brDecode B) (brDecode B') (brDecode BB) (brCodedBoxIso PB)

/-- A product of central algebras is a product of their centred collages. -/
def centralProduct :
    CentredProduct (brCodedBox PA) (brCodedBox PB) (centralCollage C) (centralCollage C')
      (centralCollage E) where
  product := TensModel.TensorCatProduct.collageProduct (tensProduct P.toProduct)
  left :=
    let c := codedLeftComparison P
    centerSystemProduct (G := codedLeftCenter C) (G' := codedLeftCenter C')
      (GG := codedLeftCenter E) (hbr := fun _ _ ↦ Functor.LaxBraided.braided _ _)
      (hbr' := fun _ _ ↦ Functor.LaxBraided.braided _ _)
      (hbr'' := fun _ _ ↦ Functor.LaxBraided.braided _ _) (algCodedBox P) _ c.iso c.naturality
      c.tensor c.unit c.crossing
  right :=
    let c := codedRightComparison P
    centerSystemProduct (hbr := codedRight_braided C) (hbr' := codedRight_braided C')
      (hbr'' := codedRight_braided E) (algCodedBox P) _ c.iso c.naturality c.tensor c.unit
      c.crossing

end BraidedDualizability.BrTensModel

end
