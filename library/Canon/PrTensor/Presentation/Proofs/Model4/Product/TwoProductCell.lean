import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.Product.ProductCells

/-!
# The cells of products of centered bimodule categories

A product of centered bimodule categories is a square of pairs in the diagram of strings of Morita
grids. Its components are the squares of the factors and of the product, it runs between the edges
of the products of central algebras, and its two sides are the pairs of the products of braided
tensor categories, constant in the second direction.

## Main definitions

* `BraidedDualizability.BrTensModel.bimodPair`: the grid;
* `BraidedDualizability.BrTensModel.twoProdCell`: the cell.

## Main results

* `BraidedDualizability.BrTensModel.twoProdCell_faces`: the faces.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe u

variable {k : Type u} [Field k] {A A' AA B B' BB : PrTensor.BrTensCat k}
  {C D : PrTensor.CentralAlg A B} {C' D' : PrTensor.CentralAlg A' B'}
  {CC DD : PrTensor.CentralAlg AA BB} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {PC : PrTensor.CentralAlg.Product C C' PA PB CC}
  {PD : PrTensor.CentralAlg.Product D D' PA PB DD} {M : PrTensor.CenteredBimod C D}
  {M' : PrTensor.CenteredBimod C' D'} {R : PrTensor.CenteredBimod CC DD}

variable (E : PrTensor.CenteredBimod.Product M M' PC PD R)

/-- The grid on two colours of a product of centered bimodule categories. -/
def bimodPair : (moritaGridCondition k).Obj 2 (Fin 2) (Fin 2) :=
  moritaGridCondition.ofProduct (bimodPlaneProduct E) (isMorita_bimodPlane M)
    (isMorita_bimodPlane M') (isMorita_bimodPlane R) (isDeligneKellyProduct_bimodPlaneProduct E)

/-- The grid of a product begins at that of the product of the sources. -/
theorem bimodPair_source :
    (bimodPair E).pullback (ColourMap.id 2) OrderHom.id
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom = algPair PC :=
  (moritaGridCondition.pullback_ofProduct _ _ _ _ _ _ _).trans
    (moritaGridCondition.ofProduct_congr _ _ _ _ _ _ _ _ _ (bimodPlane_source M)
      (bimodPlane_source M') (bimodPlane_source R) (by
        rw [SimplexCategory.δ_one_eq_const]
        exact bimodPlaneProduct_source E))

/-- The grid of a product ends at that of the product of the targets. -/
theorem bimodPair_target :
    (bimodPair E).pullback (ColourMap.id 2) OrderHom.id
        (SimplexCategory.δ (0 : Fin 2)).toOrderHom = algPair PD :=
  (moritaGridCondition.pullback_ofProduct _ _ _ _ _ _ _).trans
    (moritaGridCondition.ofProduct_congr _ _ _ _ _ _ _ _ _ (bimodPlane_target M)
      (bimodPlane_target M') (bimodPlane_target R) (by
        rw [SimplexCategory.δ_zero_eq_const]
        exact bimodPlaneProduct_target E))

/-- The first side of the grid of a product is the pair of the first product. -/
theorem bimodPair_left :
    (bimodPair E).pullback (ColourMap.id 2) (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        OrderHom.id = objPair PA (Fin 2) :=
  (moritaGridCondition.pullback_ofProduct _ _ _ _ _ _ _).trans
    (moritaGridCondition.ofProduct_congr _ _ _ _ _ _ _ _ _ (bimodPlane_left M)
      (bimodPlane_left M') (bimodPlane_left R) (by
        rw [SimplexCategory.δ_one_eq_const]
        exact bimodPlaneProduct_left E))

/-- The second side of the grid of a product is the pair of the second product. -/
theorem bimodPair_right :
    (bimodPair E).pullback (ColourMap.id 2) (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        OrderHom.id = objPair PB (Fin 2) :=
  (moritaGridCondition.pullback_ofProduct _ _ _ _ _ _ _).trans
    (moritaGridCondition.ofProduct_congr _ _ _ _ _ _ _ _ _ (bimodPlane_right M)
      (bimodPlane_right M') (bimodPlane_right R) (by
        rw [SimplexCategory.δ_zero_eq_const]
        exact bimodPlaneProduct_right E))

/-- The square of pairs of a product of centered bimodule categories. -/
def twoProdCell : (moritaGrids k).cat 2 1 1 0 :=
  GridCondition.constString (R := Fin (0 + 1)) (bimodPair E)

/-- The components of the square of a product are the squares of the factors and of the product,
its faces are the edges of the products of central algebras, and its sides the pairs of the
products of braided tensor categories, degenerate in the second direction. -/
theorem twoProdCell_faces :
    ((moritaGrids k).restrG fstMap 1 1 0).obj (twoProdCell E) =
        twoCell M ∧
      ((moritaGrids k).restrG sndMap 1 1 0).obj (twoProdCell E) =
        twoCell M' ∧
      ((moritaGrids k).restrG mulMap 1 1 0).obj (twoProdCell E) =
        twoCell R ∧
      ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ 1) 0).obj (twoProdCell E) =
        oneProdCell PC ∧
      ((moritaGrids k).restrQ 2 1 (SimplexCategory.δ 0) 0).obj (twoProdCell E) =
        oneProdCell PD ∧
      ((moritaGrids k).restrP 2 (SimplexCategory.δ 1) 1 0).obj (twoProdCell E) =
        ((moritaGrids k).restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProdCell PA) ∧
      ((moritaGrids k).restrP 2 (SimplexCategory.δ 0) 1 0).obj (twoProdCell E) =
        ((moritaGrids k).restrQ 2 0 (SimplexCategory.σ 0) 0).obj (objProdCell PB) :=
  ⟨(GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_fst_ofProduct _ _ _ _ _)),
    (GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_snd_ofProduct _ _ _ _ _)),
    (GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_mul_ofProduct _ _ _ _ _)),
    (GridCondition.restrQ_constString _ _).trans
      (congrArg GridCondition.constString (bimodPair_source E)),
    (GridCondition.restrQ_constString _ _).trans
      (congrArg GridCondition.constString (bimodPair_target E)),
    ((GridCondition.restrP_constString _ _).trans
      (congrArg GridCondition.constString (bimodPair_left E))).trans (restrQ_objProdCell PA _).symm,
    ((GridCondition.restrP_constString _ _).trans
      (congrArg GridCondition.constString (bimodPair_right E))).trans
        (restrQ_objProdCell PB _).symm⟩

end BraidedDualizability.BrTensModel

end
