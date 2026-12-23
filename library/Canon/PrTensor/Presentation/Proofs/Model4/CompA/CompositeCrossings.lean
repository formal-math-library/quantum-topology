import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositeSides

/-!
# The crossings of a composite of central algebras on codes

The coded comparisons of a composite of central algebras carry the coded crossings of the composite
and of its two factors into one another.

## Main results

* `BraidedDualizability.BrTensModel.compositeCodeLeft_crossing`,
  `BraidedDualizability.BrTensModel.compositeCodeMiddle_crossing`,
  `BraidedDualizability.BrTensModel.compositeCodeRight_crossing`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CentralAlg.Composite.monoidal

/-- A pair of isomorphisms is an isomorphism. -/
instance isIso_prodMap {C D : Type*} [Category C] [Category D] {X X' : C} {Y Y' : D} (f : X ⟶ X')
    (g : Y ⟶ Y') [IsIso f] [IsIso g] : IsIso (f ×ₘ g) :=
  (isIso_prod_iff _ _).2 ⟨‹IsIso f›, ‹IsIso g›⟩

variable {k : Type u} [Field k] {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (c : PrTensor.CentralAlg.Composite C D T)

/-- A decoded comparison of a pair of objects is an isomorphism. -/
theorem isIso_decodedPair (x : AlgCode C × AlgCode D) {X : C.carrier} {Y : D.carrier}
    (f : (algDecode C).obj x.1 ⟶ X) (g : (algDecode D).obj x.2 ⟶ Y) [IsIso f] [IsIso g] :
    IsIso ((compositeCodeIso c).hom.app x ≫ (compositeProj c).map (f ×ₘ g)) :=
  inferInstance

/-- The comparison of the first category carries its crossing in the composite to that in the first
factor. -/
theorem compositeCodeLeft_crossing (a : BrCode A) (m : AlgCode C) (n : AlgCode D) :
    (codedLeftCross T a ((compositeCode c).obj (m, n))).hom ≫
        (compositeCode c).obj (m, n) ◁ (compositeCodeLeft c).hom.app a =
      (compositeCodeLeft c).hom.app a ▷ (compositeCode c).obj (m, n) ≫
        μ (compositeCode c) ((codedLeft C).obj a, 𝟙_ (AlgCode D)) (m, n) ≫
          (compositeCode c).map ((codedLeftCross C a m).hom ×ₘ ((λ_ n).hom ≫ (ρ_ n).inv)) ≫
            δ (compositeCode c) (m, n) ((codedLeft C).obj a, 𝟙_ (AlgCode D)) := by
  have hr := ((DecodesTo.prod (decodesTo_codedLeftCross C a m)
    (DecodesTo.unit (F := algDecode D) n)).map (compositeProj c)).of_iso (compositeCodeIso c)
  have hl := (decodesTo_codedLeftCross T a ((compositeCode c).obj (m, n))).of_natural
    ((compositeCodeIso c).hom.app (m, n) ≫ (compositeProj c).map (𝟙 _ ×ₘ 𝟙 _))
    (HalfBraiding.naturality _ _)
  exact DecodesTo.square hl hr (isIso_decodedPair c (m, n) (𝟙 _) (𝟙 _))
    (isIso_decodedPair c ((codedLeft C).obj a, 𝟙_ (AlgCode D))
      ((decodedLeft C).hom.app a) (η (algDecode D)))
    (decode_compositeCodeLeft c a)
    (compositeLeftIso_crossing c ((brDecode A).obj a) ((algDecode C).obj m, (algDecode D).obj n))

/-- The comparison of the last category carries its crossing in the composite to that in the
second factor. -/
theorem compositeCodeRight_crossing (e : BrCode E) (m : AlgCode C) (n : AlgCode D) :
    (codedRightCross T e ((compositeCode c).obj (m, n))).hom ≫
        (compositeCode c).obj (m, n) ◁ (compositeCodeRight c).hom.app e =
      (compositeCodeRight c).hom.app e ▷ (compositeCode c).obj (m, n) ≫
        μ (compositeCode c) (𝟙_ (AlgCode C), (codedRight D).obj e) (m, n) ≫
          (compositeCode c).map (((λ_ m).hom ≫ (ρ_ m).inv) ×ₘ (codedRightCross D e n).hom) ≫
            δ (compositeCode c) (m, n) (𝟙_ (AlgCode C), (codedRight D).obj e) := by
  have hr := ((DecodesTo.prod (DecodesTo.unit (F := algDecode C) m)
    (decodesTo_codedRightCross D e n)).map (compositeProj c)).of_iso (compositeCodeIso c)
  have hl := (decodesTo_codedRightCross T e ((compositeCode c).obj (m, n))).of_natural
    ((compositeCodeIso c).hom.app (m, n) ≫ (compositeProj c).map (𝟙 _ ×ₘ 𝟙 _))
    (HalfBraiding.naturality _ _)
  exact DecodesTo.square hl hr (isIso_decodedPair c (m, n) (𝟙 _) (𝟙 _))
    (isIso_decodedPair c (𝟙_ (AlgCode C), (codedRight D).obj e)
      (η (algDecode C)) ((decodedRight D).hom.app e))
    (decode_compositeCodeRight c e)
    (compositeRightIso_crossing c ((brDecode E).obj e) ((algDecode C).obj m, (algDecode D).obj n))

/-- The comparison of the middle category carries its crossing in the first factor to that in the
second. -/
theorem compositeCodeMiddle_crossing (b : BrCode B) (m : AlgCode C) (n : AlgCode D) :
    (μ (compositeCode c) ((codedRight C).obj b, 𝟙_ (AlgCode D)) (m, n) ≫
        (compositeCode c).map ((codedRightCross C b m).hom ×ₘ ((λ_ n).hom ≫ (ρ_ n).inv)) ≫
          δ (compositeCode c) (m, n) ((codedRight C).obj b, 𝟙_ (AlgCode D))) ≫
        (compositeCode c).obj (m, n) ◁ (compositeCodeMiddle c).hom.app b =
      (compositeCodeMiddle c).hom.app b ▷ (compositeCode c).obj (m, n) ≫
        μ (compositeCode c) (𝟙_ (AlgCode C), (codedLeft D).obj b) (m, n) ≫
          (compositeCode c).map (((λ_ m).hom ≫ (ρ_ m).inv) ×ₘ (codedLeftCross D b n).hom) ≫
            δ (compositeCode c) (m, n) (𝟙_ (AlgCode C), (codedLeft D).obj b) := by
  have hl := ((DecodesTo.prod (decodesTo_codedRightCross C b m)
    (DecodesTo.unit (F := algDecode D) n)).map (compositeProj c)).of_iso (compositeCodeIso c)
  have hr := ((DecodesTo.prod (DecodesTo.unit (F := algDecode C) m)
    (decodesTo_codedLeftCross D b n)).map (compositeProj c)).of_iso (compositeCodeIso c)
  exact DecodesTo.square hl hr (isIso_decodedPair c (m, n) (𝟙 _) (𝟙 _))
    (isIso_decodedPair c (𝟙_ (AlgCode C), (codedLeft D).obj b)
      (η (algDecode C)) ((decodedLeft D).hom.app b))
    (decode_compositeCodeMiddle c b)
    (compositeMiddle_crossing c ((brDecode B).obj b) ((algDecode C).obj m, (algDecode D).obj n))

end BraidedDualizability.BrTensModel

end
