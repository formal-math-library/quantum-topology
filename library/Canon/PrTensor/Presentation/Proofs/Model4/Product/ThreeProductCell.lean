import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PairHom
import Canon.PrTensor.Presentation.Proofs.Model4.Product.TwoProductCell

/-!
# The cells of products of centered bimodule functors

A product of centered bimodule functors is a string of length one of squares of pairs. Its
components are the strings of the factors and of the product, it joins the squares of the two
products of bimodule categories, and it is constant at the products of central algebras and of
braided tensor categories on its four sides.

## Main definitions

* `BraidedDualizability.BrTensModel.threeProdCell`: the string.

## Main results

* `BraidedDualizability.BrTensModel.threeProdCell_faces`: the faces.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect GridDiagram
open PrTensor.BimodCatB (ProductComparison IsProductVia)

universe u

variable {k : Type u} [Field k] {A A' AA B B' BB : PrTensor.BrTensCat k}
  {C D : PrTensor.CentralAlg A B} {C' D' : PrTensor.CentralAlg A' B'}
  {CC DD : PrTensor.CentralAlg AA BB} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {PC : PrTensor.CentralAlg.Product C C' PA PB CC}
  {PD : PrTensor.CentralAlg.Product D D' PA PB DD} {M N : PrTensor.CenteredBimod C D}
  {M' N' : PrTensor.CenteredBimod C' D'} {R R' : PrTensor.CenteredBimod CC DD}
  {E : PrTensor.CenteredBimod.Product M M' PC PD R}
  {E' : PrTensor.CenteredBimod.Product N N' PC PD R'}
  {f : M ⟶ N} {f' : M' ⟶ N'} {g : R ⟶ R'}
  {e : ProductComparison E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom}
  (he : IsProductVia E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom g.toHom e)

/-- The string of pairs of a product of centered bimodule functors. -/
def threeProdCell : (moritaGrids k).cat 2 1 1 1 :=
  productHomString (bimodPlaneProductHom he) (bimodPair E).2 (bimodPair E').2

/-- The components of the string of a product are the strings of the factors and of the
product. -/
theorem threeProdCell_components :
    ((moritaGrids k).restrG fstMap 1 1 1).obj (threeProdCell he) = threeCell f ∧
      ((moritaGrids k).restrG sndMap 1 1 1).obj (threeProdCell he) = threeCell f' ∧
      ((moritaGrids k).restrG mulMap 1 1 1).obj (threeProdCell he) = threeCell g :=
  ⟨restrictStrings_productHomString_colour _ _ _ (colourMap fstMap) TwoPart.fst rfl _ _,
    restrictStrings_productHomString_colour _ _ _ (colourMap sndMap) TwoPart.snd rfl _ _,
    restrictStrings_productHomString_colour _ _ _ (colourMap mulMap) TwoPart.both rfl _ _⟩

/-- The string of a product begins at the product of the source algebras. -/
theorem threeProdCell_source :
    ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ 1) 1).obj (threeProdCell he) =
      ((moritaGrids k).restrS 2 1 0 (SimplexCategory.σ 0)).obj (oneProdCell PC) :=
  (restrictStrings_productHomString_eq_const _ _ _ (algPlaneProduct PC) (algPair PC).2
      OrderHom.id (SimplexCategory.δ (1 : Fin 2)).toOrderHom (bimodPlane_source M)
      (bimodPlane_source M') (bimodPlane_source R) (bimodPlane_source N) (bimodPlane_source N')
      (bimodPlane_source R')
      (by rw [SimplexCategory.δ_one_eq_const]; exact bimodPlaneProduct_source E)
      (by rw [SimplexCategory.δ_one_eq_const]; exact bimodPlaneProduct_source E')
      (centeredPlaneHomFunctor_source f) (centeredPlaneHomFunctor_source f')
      (centeredPlaneHomFunctor_source g)
      (fun {p q} l {i j} h X Y ↦ by
        fin_cases p; fin_cases q
        fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl)).trans
    (GridCondition.restrS_constString (C := moritaGridCondition k) _ _).symm

/-- The string of a product ends at the product of the target algebras. -/
theorem threeProdCell_target :
    ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ 0) 1).obj (threeProdCell he) =
      ((moritaGrids k).restrS 2 1 0 (SimplexCategory.σ 0)).obj (oneProdCell PD) :=
  (restrictStrings_productHomString_eq_const _ _ _ (algPlaneProduct PD) (algPair PD).2
      OrderHom.id (SimplexCategory.δ (0 : Fin 2)).toOrderHom (bimodPlane_target M)
      (bimodPlane_target M') (bimodPlane_target R) (bimodPlane_target N) (bimodPlane_target N')
      (bimodPlane_target R')
      (by rw [SimplexCategory.δ_zero_eq_const]; exact bimodPlaneProduct_target E)
      (by rw [SimplexCategory.δ_zero_eq_const]; exact bimodPlaneProduct_target E')
      (centeredPlaneHomFunctor_target f) (centeredPlaneHomFunctor_target f')
      (centeredPlaneHomFunctor_target g)
      (fun {p q} l {i j} h X Y ↦ by
        fin_cases p; fin_cases q
        fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl)).trans
    (GridCondition.restrS_constString (C := moritaGridCondition k) _ _).symm

/-- The first side of the string of a product is constant at the pair of the first product. -/
theorem threeProdCell_left :
    ((moritaGrids k).restrP 2 (SimplexCategory.δ 1) 1 1).obj (threeProdCell he) =
      ((moritaGrids k).restrS 2 0 1 (SimplexCategory.σ 0)).obj
        (((moritaGrids k).restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProdCell PA)) :=
  ((restrictStrings_productHomString_eq_const _ _ _ (brPlaneProduct PA (Fin 2))
      (objPair PA (Fin 2)).2 (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id
      (bimodPlane_left M) (bimodPlane_left M') (bimodPlane_left R) (bimodPlane_left N)
      (bimodPlane_left N') (bimodPlane_left R')
      (by rw [SimplexCategory.δ_one_eq_const]; exact bimodPlaneProduct_left E)
      (by rw [SimplexCategory.δ_one_eq_const]; exact bimodPlaneProduct_left E')
      (centeredPlaneHomFunctor_left f) (centeredPlaneHomFunctor_left f')
      (centeredPlaneHomFunctor_left g)
      (fun {p q} l {i j} h X Y ↦ by fin_cases i; fin_cases j; exact HEq.rfl)).trans
    (GridCondition.restrS_constString (C := moritaGridCondition k) _ _).symm).trans
    (congrArg ((moritaGrids k).restrS 2 0 1 (SimplexCategory.σ 0)).obj
      (restrQ_objProdCell PA _).symm)

/-- The second side of the string of a product is constant at the pair of the second product. -/
theorem threeProdCell_right :
    ((moritaGrids k).restrP 2 (SimplexCategory.δ 0) 1 1).obj (threeProdCell he) =
      ((moritaGrids k).restrS 2 0 1 (SimplexCategory.σ 0)).obj
        (((moritaGrids k).restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProdCell PB)) :=
  ((restrictStrings_productHomString_eq_const _ _ _ (brPlaneProduct PB (Fin 2))
      (objPair PB (Fin 2)).2 (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id
      (bimodPlane_right M) (bimodPlane_right M') (bimodPlane_right R) (bimodPlane_right N)
      (bimodPlane_right N') (bimodPlane_right R')
      (by rw [SimplexCategory.δ_zero_eq_const]; exact bimodPlaneProduct_right E)
      (by rw [SimplexCategory.δ_zero_eq_const]; exact bimodPlaneProduct_right E')
      (centeredPlaneHomFunctor_right f) (centeredPlaneHomFunctor_right f')
      (centeredPlaneHomFunctor_right g)
      (fun {p q} l {i j} h X Y ↦ by fin_cases i; fin_cases j; exact HEq.rfl)).trans
    (GridCondition.restrS_constString (C := moritaGridCondition k) _ _).symm).trans
    (congrArg ((moritaGrids k).restrS 2 0 1 (SimplexCategory.σ 0)).obj
      (restrQ_objProdCell PB _).symm)

/-- The components of the string of a product are the strings of the factors and of the product;
it joins the squares of the two products and is constant on the four sides. -/
theorem threeProdCell_faces :
    ((moritaGrids k).restrG fstMap 1 1 1).obj (threeProdCell he) = threeCell f ∧
      ((moritaGrids k).restrG sndMap 1 1 1).obj (threeProdCell he) = threeCell f' ∧
      ((moritaGrids k).restrG mulMap 1 1 1).obj (threeProdCell he) = threeCell g ∧
      ((moritaGrids k).restrS 2 1 1 (SimplexCategory.δ 1)).obj (threeProdCell he) = twoProdCell E ∧
      ((moritaGrids k).restrS 2 1 1 (SimplexCategory.δ 0)).obj (threeProdCell he) =
        twoProdCell E' ∧
      ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ 1) 1).obj (threeProdCell he) =
        ((moritaGrids k).restrS 2 1 0 (SimplexCategory.σ 0)).obj (oneProdCell PC) ∧
      ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ 0) 1).obj (threeProdCell he) =
        ((moritaGrids k).restrS 2 1 0 (SimplexCategory.σ 0)).obj (oneProdCell PD) ∧
      ((moritaGrids k).restrP 2 (SimplexCategory.δ 1) 1 1).obj (threeProdCell he) =
        ((moritaGrids k).restrS 2 0 1 (SimplexCategory.σ 0)).obj
          (((moritaGrids k).restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProdCell PA)) ∧
      ((moritaGrids k).restrP 2 (SimplexCategory.δ 0) 1 1).obj (threeProdCell he) =
        ((moritaGrids k).restrS 2 0 1 (SimplexCategory.σ 0)).obj
          (((moritaGrids k).restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProdCell PB)) :=
  ⟨(threeProdCell_components he).1, (threeProdCell_components he).2.1,
    (threeProdCell_components he).2.2, GridCondition.restrS_homString_source _,
    GridCondition.restrS_homString_target _, threeProdCell_source he, threeProdCell_target he,
    threeProdCell_left he, threeProdCell_right he⟩

end BraidedDualizability.BrTensModel

end
