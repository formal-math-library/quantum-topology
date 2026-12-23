import Canon.PrTensor.Presentation.Proofs.Model.CellBasic
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell
import Canon.PrTensor.Presentation.Proofs.Model.LevelTwoRestrict

/-!
# Pairs from Deligne–Kelly products

A Deligne–Kelly product of presentable tensor categories is an object over two points of the
diagram of strings: its two components are the factors and its multiplication the product. A
product of bimodule categories likewise is an edge over two points joining two such objects.

## Main definitions

* `BraidedDualizability.TensModel.TensorCatProduct.moritaPair`
* `BraidedDualizability.TensModel.BimoduleProduct.moritaPair`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k]

namespace moritaCondition

variable {P Q : Type} [Preorder P] [Preorder Q] {A B C : Collage k P}

/-- The level diagram over two points given by a universal product of Morita collages. -/
def ofProduct (Φ : CollageProduct A B C) (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)
    (hC : C.IsMoritaDiagram) (hΦ : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h)) :
    (moritaCondition k).Obj 2 P :=
  ⟨LevelData.ofProduct Φ, LevelData.isMoritaLevel_ofProduct hA hB hC hΦ,
    LevelData.hasCanonicalUnits_ofProduct Φ⟩

/-- Over one colour the diagram of a product is the collage of that colour. -/
theorem pullback_ofProduct (Φ : CollageProduct A B C) (hA : A.IsMoritaDiagram)
    (hB : B.IsMoritaDiagram) (hC : C.IsMoritaDiagram)
    (hΦ : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h)) (φ : ColourMap 1 2) {D : Collage k P}
    (hD : D.IsMoritaDiagram)
    (e : UnitVect.twoCollage A B C (UnitVect.twoColour (φ.toFun (fullColour 1))) = D) :
    (ofProduct Φ hA hB hC hΦ).pullback φ OrderHom.id = ofCollage D hD := by
  subst e
  exact Subtype.ext (LevelData.hasCanonicalUnits_ofProduct Φ φ)

/-- Restriction along points commutes with the diagram of a product. -/
theorem pullback_ofProduct_id (Φ : CollageProduct A B C) (hA : A.IsMoritaDiagram)
    (hB : B.IsMoritaDiagram) (hC : C.IsMoritaDiagram)
    (hΦ : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h)) (f : Q →o P) {A' B' C' : Collage k Q}
    {Ψ : CollageProduct A' B' C'} (hA' : A'.IsMoritaDiagram) (hB' : B'.IsMoritaDiagram)
    (hC' : C'.IsMoritaDiagram) (hΨ : ∀ i j h, IsDeligneKellyProduct k (Ψ.functor i j h))
    (eA : A.restrict f = A') (eB : B.restrict f = B') (eC : C.restrict f = C')
    (e : HEq (Φ.restrict f) Ψ) :
    (ofProduct Φ hA hB hC hΦ).pullback (ColourMap.id 2) f = ofProduct Ψ hA' hB' hC' hΨ := by
  subst eA eB eC
  obtain rfl := eq_of_heq e
  exact Subtype.ext (LevelData.pullback_id_ofProduct Φ f)

end moritaCondition

open LevelCondition BrTensModel.Universe.TensorMoritaDiagram UnitVect

/-- `fstMap` selects the first colour. -/
theorem twoColour_fstMap :
    twoColour ((SegalGamma.colour fstMap).toFun (fullColour 1)) = some TwoPart.fst :=
  rfl

/-- `sndMap` selects the second colour. -/
theorem twoColour_sndMap :
    twoColour ((SegalGamma.colour sndMap).toFun (fullColour 1)) = some TwoPart.snd :=
  rfl

/-- `mulMap` selects both colours. -/
theorem twoColour_mulMap :
    twoColour ((SegalGamma.colour mulMap).toFun (fullColour 1)) = some TwoPart.both :=
  rfl

namespace TensorCatProduct

variable {C C' P : Canon.TensorCat.{u, u, u + 1} k} (e : TensorCatProduct C C' P)

/-- The level diagram of a product of tensor categories. -/
def moritaPairLevel : (moritaCondition k).Obj 2 (Fin ((⦋0⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofProduct (collageProduct e) (TensorCat.isMoritaDiagram_collage C)
    (TensorCat.isMoritaDiagram_collage C')
    (TensorCat.isMoritaDiagram_collage P) (isDeligneKellyProduct_collageProduct e)

/-- The object over two points of a product of tensor categories. -/
def moritaPair : (moritaStrings k).cat 2 0 0 :=
  constString (moritaPairLevel e)

/-- Its first component is the first factor. -/
theorem moritaPair_fst :
    ((moritaStrings k).restrGamma fstMap 0 0).obj (moritaPair e) = TensorCat.moritaObj C :=
  (restrGamma_constString fstMap (moritaPairLevel e)).trans (congrArg constString
    (moritaCondition.pullback_ofProduct (collageProduct e) _ _ _ _ (SegalGamma.colour fstMap)
        (TensorCat.isMoritaDiagram_collage C) (congrArg (twoCollage _ _ _) twoColour_fstMap)))

/-- Its second component is the second factor. -/
theorem moritaPair_snd :
    ((moritaStrings k).restrGamma sndMap 0 0).obj (moritaPair e) = TensorCat.moritaObj C' :=
  (restrGamma_constString sndMap (moritaPairLevel e)).trans (congrArg constString
    (moritaCondition.pullback_ofProduct (collageProduct e) _ _ _ _ (SegalGamma.colour sndMap)
        (TensorCat.isMoritaDiagram_collage C') (congrArg (twoCollage _ _ _) twoColour_sndMap)))

/-- Its multiplication is the product. -/
theorem moritaPair_mul :
    ((moritaStrings k).restrGamma mulMap 0 0).obj (moritaPair e) = TensorCat.moritaObj P :=
  (restrGamma_constString mulMap (moritaPairLevel e)).trans (congrArg constString
    (moritaCondition.pullback_ofProduct (collageProduct e) _ _ _ _ (SegalGamma.colour mulMap)
        (TensorCat.isMoritaDiagram_collage P) (congrArg (twoCollage _ _ _) twoColour_mulMap)))

end TensorCatProduct

namespace BimoduleProduct

open TensorCatBimodule (isMoritaDiagram_collage moritaEdge collage_source collage_target)

variable {C C' P D D' Q : Canon.TensorCat.{u, u, u + 1} k}
  {eC : TensorCatProduct C C' P} {eD : TensorCatProduct D D' Q}
  {M : Canon.TensorCatBimodule C D} {M' : Canon.TensorCatBimodule C' D'}
  {R : Canon.TensorCatBimodule P Q} (e : BimoduleProduct eC eD M M' R)

/-- The level diagram of a product of bimodule categories. -/
def moritaPairLevel : (moritaCondition k).Obj 2 (Fin ((⦋1⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofProduct e.collageProduct (isMoritaDiagram_collage M)
    (isMoritaDiagram_collage M')
    (isMoritaDiagram_collage R) e.isDeligneKellyProduct_collageProduct

/-- The edge over two points of a product of bimodule categories. -/
def moritaPair : (moritaStrings k).cat 2 1 0 :=
  constString e.moritaPairLevel

/-- Its first component is the first factor. -/
theorem moritaPair_fst :
    ((moritaStrings k).restrGamma fstMap 1 0).obj e.moritaPair = moritaEdge M :=
  (restrGamma_constString fstMap e.moritaPairLevel).trans (congrArg constString
    (moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour fstMap)
        (isMoritaDiagram_collage M) (congrArg (twoCollage _ _ _) twoColour_fstMap)))

/-- Its second component is the second factor. -/
theorem moritaPair_snd :
    ((moritaStrings k).restrGamma sndMap 1 0).obj e.moritaPair = moritaEdge M' :=
  (restrGamma_constString sndMap e.moritaPairLevel).trans (congrArg constString
    (moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour sndMap)
        (isMoritaDiagram_collage M') (congrArg (twoCollage _ _ _) twoColour_sndMap)))

/-- Its multiplication is the product. -/
theorem moritaPair_mul :
    ((moritaStrings k).restrGamma mulMap 1 0).obj e.moritaPair = moritaEdge R :=
  (restrGamma_constString mulMap e.moritaPairLevel).trans (congrArg constString
    (moritaCondition.pullback_ofProduct e.collageProduct _ _ _ _ (SegalGamma.colour mulMap)
        (isMoritaDiagram_collage R) (congrArg (twoCollage _ _ _) twoColour_mulMap)))

/-- It starts at the object of the product of the sources. -/
theorem moritaPair_source :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 1) 0).obj e.moritaPair =
      TensorCatProduct.moritaPair eC :=
  (restrA_constString (SimplexCategory.δ (n := 0) 1) e.moritaPairLevel).trans
    (congrArg constString (moritaCondition.pullback_ofProduct_id e.collageProduct _ _ _ _
        (SimplexCategory.δ (n := 0) 1).toOrderHom (TensorCat.isMoritaDiagram_collage C)
        (TensorCat.isMoritaDiagram_collage C') (TensorCat.isMoritaDiagram_collage P)
        (TensorCatProduct.isDeligneKellyProduct_collageProduct eC)
        (collage_source M) (collage_source M') (collage_source R) e.collageProduct_source))

/-- It ends at the object of the product of the targets. -/
theorem moritaPair_target :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 0) 0).obj e.moritaPair =
      TensorCatProduct.moritaPair eD :=
  (restrA_constString (SimplexCategory.δ (n := 0) 0) e.moritaPairLevel).trans
    (congrArg constString (moritaCondition.pullback_ofProduct_id e.collageProduct _ _ _ _
        (SimplexCategory.δ (n := 0) 0).toOrderHom (TensorCat.isMoritaDiagram_collage D)
        (TensorCat.isMoritaDiagram_collage D') (TensorCat.isMoritaDiagram_collage Q)
        (TensorCatProduct.isDeligneKellyProduct_collageProduct eD)
        (collage_target M) (collage_target M') (collage_target R) e.collageProduct_target))

end BimoduleProduct

end BraidedDualizability.TensModel

end
