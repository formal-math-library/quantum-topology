import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.OnePlane
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentralProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredPlaneProductFaces
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredPlaneProductHom
import Canon.PrTensor.Presentation.Proofs.Model4.Product.FunctorProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Product.GridTwoLevels

/-!
# Products of the planes of central algebras and centered bimodule categories

A product of central algebras is a product of their planes on `[1] × [0]`, one of centered
bimodule categories a product of their planes on `[1] × [1]`; their sides are the products of
constant planes, their faces the products of the sources and targets, and their rows are
Deligne–Kelly products. A product of centered bimodule functors is a product of their morphisms
of planes.

## Main definitions

* `BraidedDualizability.BrTensModel.algPlaneProduct`,
  `BraidedDualizability.BrTensModel.bimodPlaneProduct`: the products of planes.
* `BraidedDualizability.BrTensModel.bimodPlaneProductHom`: the product of morphisms of planes.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open scoped CategoryTheory.Prod
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel
open PrTensor.BimodCatB (ProductComparison IsProductVia IsProductTransformation)

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal bimoduleCategory

variable {k : Type u} [Field k] {A A' AA B B' BB : PrTensor.BrTensCat k}

/-- A coded product of braided tensor categories is cocontinuous in each variable. -/
theorem isDeligneKellyProduct_brCodedBox (T : PrTensor.BrTensCat.Product A A' AA) :
    IsDeligneKellyProduct k (Functor.curry.obj (brCodedBox T)) :=
  TensModel.TensorCatProduct.isDeligneKellyProduct_codedBox (tensProduct (toTensProduct T))

/-- The product of constant planes has Deligne–Kelly products as rows. -/
theorem isDeligneKellyProduct_brPlaneProduct (T : PrTensor.BrTensCat.Product A A' AA) (Q : Type)
    [Preorder Q] (p q : Q) (g : p ≤ q) (i j : Fin 1) (h : i ≤ j) :
    IsDeligneKellyProduct k (((brPlaneProduct T Q).row p q g).functor i j h) :=
  isDeligneKellyProduct_brCodedBox T

variable {C D : PrTensor.CentralAlg A B} {C' D' : PrTensor.CentralAlg A' B'}
  {CC DD : PrTensor.CentralAlg AA BB} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB}

section One

variable (P : PrTensor.CentralAlg.Product C C' PA PB CC)

/-- The product of the planes of a product of central algebras. -/
def algPlaneProduct : PlaneProduct (onePlane C) (onePlane C') (onePlane CC) :=
  (centralProduct P).toPlaneProduct (isProdBraided_brCodedBox PA) (isProdBraided_brCodedBox PB)
    (isDeligneKellyProduct_brCodedBox PA).isCocontinuousBilinear
    (isDeligneKellyProduct_brCodedBox PB).isCocontinuousBilinear

/-- It begins at the product of the first categories. -/
theorem algPlaneProduct_source :
    HEq ((algPlaneProduct P).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id)
      (brPlaneProduct PA (Fin 1)) :=
  (centralProduct P).toPlaneProduct_source _ _ _ _

/-- It ends at the product of the second categories. -/
theorem algPlaneProduct_target :
    HEq ((algPlaneProduct P).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id)
      (brPlaneProduct PB (Fin 1)) :=
  (centralProduct P).toPlaneProduct_target _ _ _ _

/-- Its rows are Deligne–Kelly products. -/
theorem isDeligneKellyProduct_algPlaneProduct (p q : Fin 1) (g : p ≤ q) (i j : Fin 2) (h : i ≤ j) :
    IsDeligneKellyProduct k (((algPlaneProduct P).row p q g).functor i j h) :=
  (centralProduct P).isDeligneKellyProduct_rowProduct
    (isDeligneKellyProduct_brCodedBox PA).isCocontinuousBilinear
    (isDeligneKellyProduct_brCodedBox PB).isCocontinuousBilinear
    (isDeligneKellyProduct_brCodedBox PA) (isDeligneKellyProduct_brCodedBox PB)
    (fun p q g ↦ TensModel.TensorCatProduct.isDeligneKellyProduct_collageProduct
      (tensProduct P.toProduct) p q g) p q g i j h

end One

variable {PC : PrTensor.CentralAlg.Product C C' PA PB CC}
  {PD : PrTensor.CentralAlg.Product D D' PA PB DD} {M N : PrTensor.CenteredBimod C D}
  {M' N' : PrTensor.CenteredBimod C' D'} {R R' : PrTensor.CenteredBimod CC DD}

/-- The plane of a centered bimodule category. -/
abbrev bimodPlane (M : PrTensor.CenteredBimod C D) : Plane k (Fin 2) (Fin 2) :=
  (centeredCollage M).toPlane (A := TensorCat.code (tens A.toTensCat))
    (A' := TensorCat.code (tens B.toTensCat))

/-- The plane of a centered bimodule category is Morita. -/
theorem isMorita_bimodPlane (M : PrTensor.CenteredBimod C D) : (bimodPlane M).IsMorita :=
  CentredCollage.isMorita_toPlane _
    (TensModel.TensorCatBimodule.isMoritaDiagram_collage (bimod M.toBimodCatB))

section Two

variable (E : PrTensor.CenteredBimod.Product M M' PC PD R)

/-- The product of the planes of a product of centered bimodule categories. -/
def bimodPlaneProduct : PlaneProduct (bimodPlane M) (bimodPlane M') (bimodPlane R) :=
  (bimodProduct E).toPlaneProduct (isProdBraided_brCodedBox PA) (isProdBraided_brCodedBox PB)
    (isDeligneKellyProduct_brCodedBox PA).isCocontinuousBilinear
    (isDeligneKellyProduct_brCodedBox PB).isCocontinuousBilinear

/-- Its first side is the product of the first categories. -/
theorem bimodPlaneProduct_left :
    HEq ((bimodPlaneProduct E).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id)
      (brPlaneProduct PA (Fin 2)) :=
  (bimodProduct E).toPlaneProduct_source _ _ _ _

/-- Its second side is the product of the second categories. -/
theorem bimodPlaneProduct_right :
    HEq ((bimodPlaneProduct E).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id)
      (brPlaneProduct PB (Fin 2)) :=
  (bimodProduct E).toPlaneProduct_target _ _ _ _

/-- It begins at the product of the sources. -/
theorem bimodPlaneProduct_source :
    HEq ((bimodPlaneProduct E).restrict OrderHom.id (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom)
      (algPlaneProduct PC) := by
  refine ((bimodProduct E).toPlaneProduct_restrict _ _ _ _ _).symm.trans ?_
  rw [bimodProduct_source]
  rfl

/-- It ends at the product of the targets. -/
theorem bimodPlaneProduct_target :
    HEq ((bimodPlaneProduct E).restrict OrderHom.id (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom)
      (algPlaneProduct PD) := by
  refine ((bimodProduct E).toPlaneProduct_restrict _ _ _ _ _).symm.trans ?_
  rw [bimodProduct_target]
  rfl

/-- Its rows are Deligne–Kelly products. -/
theorem isDeligneKellyProduct_bimodPlaneProduct (p q : Fin 2) (g : p ≤ q) (i j : Fin 2)
    (h : i ≤ j) : IsDeligneKellyProduct k (((bimodPlaneProduct E).row p q g).functor i j h) :=
  (bimodProduct E).isDeligneKellyProduct_rowProduct
    (isDeligneKellyProduct_brCodedBox PA).isCocontinuousBilinear
    (isDeligneKellyProduct_brCodedBox PB).isCocontinuousBilinear
    (isDeligneKellyProduct_brCodedBox PA) (isDeligneKellyProduct_brCodedBox PB)
    (fun p q g ↦ (toBimoduleProduct E.toExternalProduct).isDeligneKellyProduct_collageProduct
      p q g) p q g i j h

end Two

variable {E : PrTensor.CenteredBimod.Product M M' PC PD R}
  {E' : PrTensor.CenteredBimod.Product N N' PC PD R'} {f f₁ : M ⟶ N} {f' f₁' : M' ⟶ N'}
  {g g₁ : R ⟶ R'}
  {e : ProductComparison E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom}
  {e₁ : ProductComparison E.toExternalProduct E'.toExternalProduct f₁.toHom f₁'.toHom g₁.toHom}

/-- A product of centered bimodule functors is a product of their morphisms of planes. -/
def bimodPlaneProductHom
    (he : IsProductVia E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom e) :
    PlaneProductHom (bimodPlaneProduct E) (bimodPlaneProduct E')
      ((centeredHomFunctor M N).obj f).toPlaneHom ((centeredHomFunctor M' N').obj f').toPlaneHom
      ((centeredHomFunctor R R').obj g).toPlaneHom :=
  (centredFunctorProduct he).toPlaneProductHom _ _ _ _

/-- The icons of planes of a product of transformations commute with the comparisons. -/
theorem bimodPlaneProductHom_comm {η : f ⟶ f₁} {η' : f' ⟶ f₁'} {ζ : g ⟶ g₁}
    (hζ : IsProductTransformation E.toExternalProduct E'.toExternalProduct
      (F := f.toHom) (F' := f₁.toHom) (G := f'.toHom) (G' := f₁'.toHom)
      (H := g.toHom) (H' := g₁.toHom) e e₁ η η' ζ)
    {p q : Fin 2} (l : p ≤ q) {i j : Fin 2} (h : i ≤ j) (X : (bimodPlane M).Cell i j h p q l)
    (Y : (bimodPlane M').Cell i j h p q l) :
    (((bimodPlaneProductHom hζ.1).row p q l).iso h X Y).hom ≫
        PlaneHom.Icon.cellApp (CentredCollage.Hom.toPlaneHomFunctor.map
          ((centeredHomFunctor R R').map ζ)) l h ((bimodPlaneProduct E).obj l h X Y) =
      (bimodPlaneProduct E').map l h
          (PlaneHom.Icon.cellApp (CentredCollage.Hom.toPlaneHomFunctor.map
            ((centeredHomFunctor M N).map η)) l h X)
          (PlaneHom.Icon.cellApp (CentredCollage.Hom.toPlaneHomFunctor.map
            ((centeredHomFunctor M' N').map η')) l h Y) ≫
        (((bimodPlaneProductHom hζ.2.1).row p q l).iso h X Y).hom :=
  (centredFunctorProduct hζ.1).toPlaneProductHom_comm _ _ _ _ (centredFunctorProduct hζ.2.1)
    ((centeredHomFunctor M N).map η) ((centeredHomFunctor M' N').map η')
    ((centeredHomFunctor R R').map ζ)
    (fun l X Y ↦ centredFunctorProduct_comm hζ l X Y) l h X Y

end BraidedDualizability.BrTensModel

end
