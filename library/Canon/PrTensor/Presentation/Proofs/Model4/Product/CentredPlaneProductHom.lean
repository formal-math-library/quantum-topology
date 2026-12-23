import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneHomProduct
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredPlaneProduct

/-!
# Products of morphisms of centred collages as products of morphisms of planes

A product of morphisms of centred collages is a product of their morphisms of planes, and icons
that commute with the comparisons of the products of collages commute with those of the planes.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredProductHom.toPlaneProductHom`: the product of
  morphisms of planes.

## Main results

* `BraidedDualizability.BrTensModel.CentredProductHom.toPlaneProductHom_comm`: icons of products.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredProductHom

variable {A A' AA C C' CC : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory AA.Obj] [BraidedCategory AA.Obj] [MonoidalPreadditive AA.Obj]
  [MonoidalLinear k AA.Obj] [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [BraidedCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C'.Obj] [BraidedCategory C'.Obj] [MonoidalPreadditive C'.Obj]
  [MonoidalLinear k C'.Obj] [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory CC.Obj] [BraidedCategory CC.Obj] [MonoidalPreadditive CC.Obj]
  [MonoidalLinear k CC.Obj] [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {T : A.Obj × A'.Obj ⥤ AA.Obj} [T.Monoidal] {U : C.Obj × C'.Obj ⥤ CC.Obj} [U.Monoidal]
  {M N : CentredCollage k Q A.Obj C.Obj} {M' N' : CentredCollage k Q A'.Obj C'.Obj}
  {MM NN : CentredCollage k Q AA.Obj CC.Obj}
  {Φ : CentredProduct T U M M' MM} {Ψ : CentredProduct T U N N' NN}
  {F : CentredCollage.Hom M N} {F' : CentredCollage.Hom M' N'} {FF : CentredCollage.Hom MM NN}
  (e : CentredProductHom Φ Ψ F F' FF)
  (hTb : TensorCat.IsProdBraided T) (hUb : TensorCat.IsProdBraided U)
  (hT : IsCocontinuousBilinear k (Functor.curry.obj T))
  (hU : IsCocontinuousBilinear k (Functor.curry.obj U))

/-- A product of morphisms of centred collages as a product of morphisms of planes. -/
def toPlaneProductHom :
    PlaneProductHom (Φ.toPlaneProduct hTb hUb hT hU) (Ψ.toPlaneProduct hTb hUb hT hU)
      F.toPlaneHom F'.toPlaneHom FF.toPlaneHom where
  row := e.rowProductHom hT hU
  iso_vcomp g g' _ _ h X Y X' Y' := e.rowIso_vcomp g g' h X Y X' Y'
  iso_vunit p _ _ h := e.rowIso_vunit p h

variable {G : CentredCollage.Hom M N} {G' : CentredCollage.Hom M' N'}
  {GG : CentredCollage.Hom MM NN} (e' : CentredProductHom Φ Ψ G G' GG)

/-- Icons of centred collages that commute with the comparisons of products give icons of planes
that commute with those of the products of morphisms of planes. -/
theorem toPlaneProductHom_comm (η : F ⟶ G) (η' : F' ⟶ G') (ζ : FF ⟶ GG)
    (hζ : ∀ {p q : Q} (g : p ≤ q) (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g),
      (e.hom.iso g X Y).hom ≫ (ζ.icon.app p q g).app (Φ.product.obj g X Y) =
        Ψ.product.map g ((η.icon.app p q g).app X) ((η'.icon.app p q g).app Y) ≫
          (e'.hom.iso g X Y).hom)
    {p q : Q} (g : p ≤ q) {i j : Fin 2} (h : i ≤ j) (X : (M.row p q g).Cell i j h)
    (Y : (M'.row p q g).Cell i j h) :
    (((e.toPlaneProductHom hTb hUb hT hU).row p q g).iso h X Y).hom ≫
        PlaneHom.Icon.cellApp (CentredCollage.Hom.toPlaneHomFunctor.map ζ) g h
          ((Φ.toPlaneProduct hTb hUb hT hU).obj g h X Y) =
      (Ψ.toPlaneProduct hTb hUb hT hU).map g h
          (PlaneHom.Icon.cellApp (CentredCollage.Hom.toPlaneHomFunctor.map η) g h X)
          (PlaneHom.Icon.cellApp (CentredCollage.Hom.toPlaneHomFunctor.map η') g h Y) ≫
        (((e'.toPlaneProductHom hTb hUb hT hU).row p q g).iso h X Y).hom :=
  e.rowIso_comm hT hU e' η η' ζ hζ p q g h X Y

end CentredProductHom

end BraidedDualizability.BrTensModel

end
