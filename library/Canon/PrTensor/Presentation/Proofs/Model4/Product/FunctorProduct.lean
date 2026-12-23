import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredHom
import Canon.PrTensor.Presentation.Proofs.Model4.Product.BimodProduct

/-!
# Products of morphisms of centred collages of centered bimodule functors

A product of centered bimodule functors gives a product of their morphisms of centred collages,
with identity comparisons at both points, and a product of transformations gives icons that
commute with the comparisons.

## Main definitions

* `BraidedDualizability.BrTensModel.centredFunctorProduct`: the product of morphisms.

## Main results

* `BraidedDualizability.BrTensModel.centredFunctorProduct_comm`: products of transformations.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel
open PrTensor.BimodCatB (ProductComparison IsProductVia IsProductTransformation)

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal bimoduleCategory

variable {k : Type u} [Field k] {A A' AA B B' BB : PrTensor.BrTensCat k}
  {C D : PrTensor.CentralAlg A B} {C' D' : PrTensor.CentralAlg A' B'}
  {CC DD : PrTensor.CentralAlg AA BB} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {PC : PrTensor.CentralAlg.Product C C' PA PB CC}
  {PD : PrTensor.CentralAlg.Product D D' PA PB DD} {M N : PrTensor.CenteredBimod C D}
  {M' N' : PrTensor.CenteredBimod C' D'} {R R' : PrTensor.CenteredBimod CC DD}
  {E : PrTensor.CenteredBimod.Product M M' PC PD R}
  {E' : PrTensor.CenteredBimod.Product N N' PC PD R'}
  {f f₁ : M ⟶ N} {f' f₁' : M' ⟶ N'} {g g₁ : R ⟶ R'}
  {e : ProductComparison E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom}
  {e₁ : ProductComparison E.toExternalProduct E'.toExternalProduct f₁.toHom f₁'.toHom g₁.toHom}

/-- A product of centered bimodule functors is a product of their morphisms of centred
collages. -/
def centredFunctorProduct
    (he : IsProductVia E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom e) :
    CentredProductHom (bimodProduct E) (bimodProduct E') ((centeredHomFunctor M N).obj f)
      ((centeredHomFunctor M' N').obj f') ((centeredHomFunctor R R').obj g) where
  hom := (toFunctorProduct he).collageProductHom
  left q a a' := by
    fin_cases q
    · change ((centralProduct PC).left.iso 0 a a').hom ≫
          (centralProduct PC).product.map (le_refl (0 : Fin 1)) (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
        𝟙 _ ≫ ((centralProduct PC).left.iso 0 a a').hom
      simp
    · change ((centralProduct PD).left.iso 0 a a').hom ≫
          (centralProduct PD).product.map (le_refl (0 : Fin 1)) (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
        𝟙 _ ≫ ((centralProduct PD).left.iso 0 a a').hom
      simp
  right q b b' := by
    fin_cases q
    · change ((centralProduct PC).right.iso 0 b b').hom ≫
          (centralProduct PC).product.map (le_refl (0 : Fin 1)) (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
        𝟙 _ ≫ ((centralProduct PC).right.iso 0 b b').hom
      simp
    · change ((centralProduct PD).right.iso 0 b b').hom ≫
          (centralProduct PD).product.map (le_refl (0 : Fin 1)) (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
        𝟙 _ ≫ ((centralProduct PD).right.iso 0 b b').hom
      simp

variable {he : IsProductVia E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom e}
  {he₁ : IsProductVia E.toExternalProduct E'.toExternalProduct f₁.toHom f₁'.toHom g₁.toHom e₁}

/-- The icons of a product of transformations commute with the comparisons. -/
theorem centredFunctorProduct_comm {η : f ⟶ f₁} {η' : f' ⟶ f₁'} {ζ : g ⟶ g₁}
    (hζ : IsProductTransformation E.toExternalProduct E'.toExternalProduct
      (F := f.toHom) (F' := f₁.toHom) (G := f'.toHom) (G' := f₁'.toHom)
      (H := g.toHom) (H' := g₁.toHom) e e₁ η η' ζ)
    {i j : Fin 2} (l : i ≤ j) (X : (centeredCollage M).collage.Cell i j l)
    (Y : (centeredCollage M').collage.Cell i j l) :
    ((centredFunctorProduct hζ.1).hom.iso l X Y).hom ≫
        (((centeredHomFunctor R R').map ζ).icon.app i j l).app
          ((bimodProduct E).product.obj l X Y) =
      (bimodProduct E').product.map l ((((centeredHomFunctor M N).map η).icon.app i j l).app X)
          ((((centeredHomFunctor M' N').map η').icon.app i j l).app Y) ≫
        ((centredFunctorProduct hζ.2.1).hom.iso l X Y).hom :=
  (toFunctorProduct hζ.1).collageProductHom_iso_comm (toFunctorProduct hζ.2.1)
    (isExternalTransformation_of_isProductTransformation hζ) l X Y

end BraidedDualizability.BrTensModel

end
