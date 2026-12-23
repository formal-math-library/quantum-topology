import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.ValuePoints
import Canon.PrTensor.Presentation.Proofs.GridPoints.AmbientPoint
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridBaseChange

/-!
# The points of chains of icons of normal strings of grids

A chain of icons of normal strings of grids gives a point of the `Γ`-object of all maps into the
powers of the rows of the bicategory of finite families of presentable categories, natural in the
chain.

## Main definitions and results

* `BraidedDualizability.BrTensModel.gridFamilies`: the families of categories of a grid at places.
* `BraidedDualizability.BrTensModel.stringPoint`: the point.
* `BraidedDualizability.BrTensModel.map_stringPoint`: naturality.
-/

universe w u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat PrTensor
open HigherCat (rowsAmbient takeFunctor dropFunctor initFunctor)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.StrongArrows

namespace BraidedDualizability.BrTensModel

open TensModel

section

variable {A A' : FinPtd.{u}} {I I' : Fin 2 → SimplexCategory}

variable (A I) in
/-- The places of the simplices of families of algebras. -/
def placesOver : nerve (Under A) ⊗ NDelta.over.{u} I ⟶
    nerve (GridPlace.{u} A.card (I 0).len (I 1).len) where
  app _ := ↾fun x => Functor.prod' x.1 x.2 ⋙ placeFunctor A I
  naturality _ _ _ := rfl

/-- The places of a restriction. -/
theorem placesOver_natural (α : A ⟶ A') (θ : I' ⟶ I) :
    placesOver A' I' ≫ nerveMap
        (GridPlace.base (pointedColour α) (θ 0).toOrderHom (θ 1).toOrderHom) =
      (nerveMap (Under.map α) ⊗ₘ (NDelta.overFunctor.{u} 2).map θ) ≫ placesOver A I := by
  ext ⟨n⟩ x
  exact congrArg (fun F => Functor.prod' x.1 x.2 ⋙ F) (placeFunctor_comp_base α θ)

end

variable (k : Type w) [Field k] (m a b : ℕ)

/-- The normal pseudofunctor of two variables that sends a grid and a place to the family of
categories of the restriction of the grid to the place. -/
def gridFamilies : StrictlyUnitaryPseudofunctor
    (GridData k m (Fin (a + 1)) (Fin (b + 1)) × LocallyDiscrete (GridPlace.{u} m a b))
      (PrOp2.{w} k) :=
  (GridPlace.chartFunctor k m a b).toStrictlyUnitaryPseudofunctor.comp (PrOp2.Chart.realize k)

variable {k m} {m' : ℕ} {K K' : Fin (2 + 1 + 1) → SimplexCategory}
  {V : Fin ((K 2).len + 1) → GridData k m (Fin ((K 0).len + 1)) (Fin ((K 1).len + 1))}
  (X : Fin ((K 3).len + 1) ⥤ GridString V) (hX : ∀ q, (GridString.core V).IsNormal (X.obj q))

/-- The point of the ambient space of a chain of icons of normal strings of grids. -/
def stringPoint : (((rowsAmbient (rows (PrOp2.{w} k)) 2).obj m).obj (op K)) _⦋0⦌ :=
  valuePoint (gridFamilies k m (K 0).len (K 1).len) ((GridString.core V).simplex X hX)
    (placesOver (FinPtd.ofGamma.obj m) ((initFunctor 2).obj ((takeFunctor (2 + 1) 1).obj K)))

/-- The restriction of a chain of icons of strings along maps of the pointed set and of the
multi-index. -/
abbrev restrictChain (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K) :
    Fin ((K' 3).len + 1) ⥤ GridString fun β => (V ((g 2).toOrderHom β)).pullback
      (pointedColour (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom (g 1).toOrderHom :=
  (g 3).toOrderHom.monotone.functor ⋙ X ⋙ GridString.pullbackFunctor
    (pointedColour (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom (g 1).toOrderHom
      (g 2).toOrderHom

/-- The point of a chain of icons of normal strings of grids is natural. -/
theorem map_stringPoint (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K)
    (hX' : ∀ q, (GridString.core _).IsNormal ((restrictChain X f g).obj q)) :
    (((rowsAmbient (rows (PrOp2.{w} k)) 2).map f).app (op K')).app _
      ((((rowsAmbient (rows (PrOp2.{w} k)) 2).obj m).map g.op).app _ (stringPoint X hX)) =
        stringPoint (restrictChain X f g) hX' := by
  have h := (GridPlace.isBaseChange_chartFunctor.{w + 2} k (pointedColour
    (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom (g 1).toOrderHom).comp (PrOp2.Chart.realize k)
  refine (map_valuePoint (n := 2) (K := K) (K' := K') (m := m) (m' := m')
    ((GridString.core V).simplex X hX) h f g (placesOver_natural (FinPtd.ofGamma.{w + 2}.map f)
      ((initFunctor 2).map ((takeFunctor (2 + 1) 1).map g)))).trans ?_
  have h' := StringCore.simplex_restriction.{w + 2} (GridString.isRestriction_pullbackFunctor V
    (pointedColour (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom (g 1).toOrderHom
      (g 2).toOrderHom) (g 3) X hX hX'
  exact congrArg (fun Y => valuePoint (n := 2) (K := K') (m := m')
    (gridFamilies k m' (K' 0).len (K' 1).len) Y (placesOver (FinPtd.ofGamma.obj m')
      ((initFunctor 2).obj ((takeFunctor (2 + 1) 1).obj K')))) h'.symm

end BraidedDualizability.BrTensModel
