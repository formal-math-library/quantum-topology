import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Product.BraidedFlip
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CodedPlaneProducts
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PairGrid

/-!
# The cells of products of braided tensor categories and of central algebras

A product of braided tensor categories is a pair in the diagram of strings of Morita grids, and a
product of central algebras is an edge of pairs between two of these. Their components and products
are the cells of the factors and of the product on the nose, and two products which differ by the
exchange of the factors are joined by the edge of a product of regular algebras.

## Main definitions

* `BraidedDualizability.BrTensModel.objPair`, `BraidedDualizability.BrTensModel.algPair`: the
  grids;
* `BraidedDualizability.BrTensModel.objProdCell`, `BraidedDualizability.BrTensModel.oneProdCell`:
  the cells.

## Main results

* `BraidedDualizability.BrTensModel.objProdCell_faces`,
  `BraidedDualizability.BrTensModel.oneProdCell_faces`: the faces;
* `BraidedDualizability.BrTensModel.exists_flipCell`: the edge of exchanged products.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe u

variable {k : Type u} [Field k]

/-- Constant strings restrict along a map of finite pointed sets to constant strings. -/
theorem GridCondition.restrG_constString {C : GridCondition k} {m m' a q b : ℕ}
    (f : SegalGamma.mk m ⟶ SegalGamma.mk m') (L : C.Obj m (Fin (a + 1)) (Fin (q + 1))) :
    (C.stringDiagram.restrG f a q b).obj (constString (R := Fin (b + 1)) L) =
      constString (L.pullback (colourMap f) OrderHom.id OrderHom.id) :=
  restrictStrings_constString L _ _ _ _

section Object

variable {X X' XX : PrTensor.BrTensCat k} (T : PrTensor.BrTensCat.Product X X' XX)
  (Q : Type) [Preorder Q]

/-- The grid on two colours of a product of braided tensor categories. -/
def objPair : (moritaGridCondition k).Obj 2 (Fin 1) Q :=
  moritaGridCondition.ofProduct (brPlaneProduct T Q) (isMorita_objPlane X Q)
    (isMorita_objPlane X' Q) (isMorita_objPlane XX Q) (isDeligneKellyProduct_brPlaneProduct T Q)

/-- The grids of a product of braided tensor categories restrict to each other. -/
theorem objPair_pullback {Q' : Type} [Preorder Q'] (f : Fin 1 →o Fin 1) (e : Q' →o Q) :
    (objPair T Q).pullback (ColourMap.id 2) f e = objPair T Q' := by
  obtain rfl : f = OrderHom.id := OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)
  exact Subtype.ext ((GridData.pullback_id_ofProduct _ _ e).trans
    (congrArg GridData.ofProduct (brPlaneProduct_restrict T e)))

/-- The exchanged grid of a product is that of the exchanged product. -/
theorem objPair_swap :
    (objPair T Q).pullback (colourMap swapMap) OrderHom.id OrderHom.id =
      objPair (brProductFlip T) Q :=
  Subtype.ext ((GridData.pullback_swap_ofProduct _).trans
    (congrArg GridData.ofProduct (brPlaneProduct_flip T Q)).symm)

/-- The pair of a product of braided tensor categories. -/
def objProdCell : (moritaGrids k).cat 2 0 0 0 :=
  GridCondition.constString (R := Fin (0 + 1)) (objPair T (Fin 1))

/-- The components of the pair of a product are the objects of the factors and of the product. -/
theorem objProdCell_faces :
    ((moritaGrids k).restrG fstMap 0 0 0).obj (objProdCell T) =
        objCell X ∧
      ((moritaGrids k).restrG sndMap 0 0 0).obj (objProdCell T) =
        objCell X' ∧
      ((moritaGrids k).restrG mulMap 0 0 0).obj (objProdCell T) =
        objCell XX :=
  ⟨(GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_fst_ofProduct _ _ _ _ _)),
    (GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_snd_ofProduct _ _ _ _ _)),
    (GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_mul_ofProduct _ _ _ _ _))⟩

/-- The exchange of the pair of a product is the pair of the exchanged product. -/
theorem objProdCell_swap :
    ((moritaGrids k).restrG swapMap 0 0 0).obj (objProdCell T) = objProdCell (brProductFlip T) :=
  (GridCondition.restrG_constString _ _).trans
    (congrArg GridCondition.constString (objPair_swap T (Fin 1)))

/-- Degenerate in the second direction, the pair of a product is that of the wider grid. -/
theorem restrQ_objProdCell {q : ℕ} (f : (⦋q⦌ : SimplexCategory) ⟶ ⦋0⦌) :
    ((moritaGrids k).restrQ 2 0 f 0).obj (objProdCell T) =
      GridCondition.constString (R := Fin (0 + 1)) (objPair T (Fin (q + 1))) :=
  (GridCondition.restrQ_constString f _).trans
    (congrArg GridCondition.constString (objPair_pullback T _ _ f.toOrderHom))

end Object

section One

variable {X Y X' Y' XX YY : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg X Y}
  {C' : PrTensor.CentralAlg X' Y'} {CC : PrTensor.CentralAlg XX YY}
  {PX : PrTensor.BrTensCat.Product X X' XX} {PY : PrTensor.BrTensCat.Product Y Y' YY}
  (PC : PrTensor.CentralAlg.Product C C' PX PY CC)

/-- The grid on two colours of a product of central algebras. -/
def algPair : (moritaGridCondition k).Obj 2 (Fin 2) (Fin 1) :=
  moritaGridCondition.ofProduct (algPlaneProduct PC) (isMorita_onePlane C) (isMorita_onePlane C')
    (isMorita_onePlane CC) (isDeligneKellyProduct_algPlaneProduct PC)

/-- The grid of a product of central algebras begins at that of the first product. -/
theorem algPair_source :
    (algPair PC).pullback (ColourMap.id 2) (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id =
      objPair PX (Fin 1) :=
  (moritaGridCondition.pullback_ofProduct _ _ _ _ _ _ _).trans
    (moritaGridCondition.ofProduct_congr _ _ _ _ _ _ _ _ _ (onePlane_source C)
      (onePlane_source C') (onePlane_source CC) (by
        rw [SimplexCategory.δ_one_eq_const]
        exact algPlaneProduct_source PC))

/-- The grid of a product of central algebras ends at that of the second product. -/
theorem algPair_target :
    (algPair PC).pullback (ColourMap.id 2) (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id =
      objPair PY (Fin 1) :=
  (moritaGridCondition.pullback_ofProduct _ _ _ _ _ _ _).trans
    (moritaGridCondition.ofProduct_congr _ _ _ _ _ _ _ _ _ (onePlane_target C)
      (onePlane_target C') (onePlane_target CC) (by
        rw [SimplexCategory.δ_zero_eq_const]
        exact algPlaneProduct_target PC))

/-- The edge of pairs of a product of central algebras. -/
def oneProdCell : (moritaGrids k).cat 2 1 0 0 :=
  GridCondition.constString (R := Fin (0 + 1)) (algPair PC)

/-- The components of the edge of a product of central algebras are the edges of the factors and
of the product, and its ends are the pairs of the two products. -/
theorem oneProdCell_faces :
    ((moritaGrids k).restrG fstMap 1 0 0).obj (oneProdCell PC) =
        oneCell C ∧
      ((moritaGrids k).restrG sndMap 1 0 0).obj (oneProdCell PC) =
        oneCell C' ∧
      ((moritaGrids k).restrG mulMap 1 0 0).obj (oneProdCell PC) =
        oneCell CC ∧
      ((moritaGrids k).restrP 2 (SimplexCategory.δ 1) 0 0).obj (oneProdCell PC) =
        objProdCell PX ∧
      ((moritaGrids k).restrP 2 (SimplexCategory.δ 0) 0 0).obj (oneProdCell PC) =
        objProdCell PY :=
  ⟨(GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_fst_ofProduct _ _ _ _ _)),
    (GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_snd_ofProduct _ _ _ _ _)),
    (GridCondition.restrG_constString _ _).trans
      (congrArg GridCondition.constString (moritaGridCondition.pullback_mul_ofProduct _ _ _ _ _)),
    (GridCondition.restrP_constString _ _).trans
      (congrArg GridCondition.constString (algPair_source PC)),
    (GridCondition.restrP_constString _ _).trans
      (congrArg GridCondition.constString (algPair_target PC))⟩

end One

/-- A product and the exchange of a second one which differ by the exchange of the factors are
joined by an edge of pairs of regular algebras. -/
theorem exists_flipCell {X Y XX : PrTensor.BrTensCat k} {P : PrTensor.BrTensCat.Product X Y XX}
    {P' : PrTensor.BrTensCat.Product Y X XX}
    (h : PrTensor.BrTensPresentation.IsFlip P.functor P'.functor) :
    ∃ x : (moritaGrids k).cat 2 1 0 0,
      ((moritaGrids k).restrG fstMap 1 0 0).obj x =
          oneCell (PrTensor.CentralAlg.regular Y) ∧
        ((moritaGrids k).restrG sndMap 1 0 0).obj x =
          oneCell (PrTensor.CentralAlg.regular X) ∧
        ((moritaGrids k).restrG mulMap 1 0 0).obj x =
          oneCell (PrTensor.CentralAlg.regular XX) ∧
        ((moritaGrids k).restrP 2 (SimplexCategory.δ 1) 0 0).obj x =
          ((moritaGrids k).restrG swapMap 0 0 0).obj (objProdCell P) ∧
        ((moritaGrids k).restrP 2 (SimplexCategory.δ 0) 0 0).obj x = objProdCell P' := by
  obtain ⟨PC⟩ := exists_product_regular_of_isFlip h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := oneProdCell_faces PC
  exact ⟨oneProdCell PC, h₁, h₂, h₃, h₄.trans (objProdCell_swap P).symm, h₅⟩

end BraidedDualizability.BrTensModel

end
