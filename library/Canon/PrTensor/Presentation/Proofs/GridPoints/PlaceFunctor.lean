import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.PlaceFunctor
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPlaces
import Canon.PrTensor.Presentation.Proofs.Model.StringDiagram

/-!
# The places of families of algebras in two directions

A pointed finite set under `⟨m⟩` and a pair of simplices over `([a], [b])` make up a place of the
grids with `m` colours on `{0, …, a}` and `{0, …, b}`: the colours are the points, each standing for
the subset that goes to it, and the boxes are the points of the smash product with the cells of the
pair of simplices.

## Main definitions

* `BraidedDualizability.BrTensModel.placeFunctor`: the functor to places.
-/

universe u

noncomputable section

open CategoryTheory Opposite InfinityCat

namespace BraidedDualizability.BrTensModel

open TensModel
open ComparisonTheorems.TCPresentation.Points (singleColour)

/-- The preimages of subsets under a pointed map. -/
def pointedColour {A B : FinPtd.{u}} (f : A ⟶ B) : ColourMap B.card A.card :=
  let φ := ComparisonTheorems.TCPresentation.Points.pointedColour f
  ⟨φ.toFun, φ.map_sum, φ.map_empty⟩

/-- The preimages under the identity. -/
theorem pointedColour_id (A : FinPtd.{u}) : pointedColour (𝟙 A) = ColourMap.id A.card :=
  rfl

/-- The preimages under a composite. -/
theorem pointedColour_comp {A B C : FinPtd.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    pointedColour (f ≫ g) = (pointedColour g).comp (pointedColour f) :=
  ColourMap.ext (congrArg Canon.ColourMap.toFun
    (ComparisonTheorems.TCPresentation.Points.pointedColour_comp f g))

/-- The numbering of the points of the smash product of a pointed set with the cells of a pair of
simplices. -/
def smashBoxes (A : FinPtd.{u}) (I : Fin 2 → SimplexCategory) :
    Fin (A.card * DeltaN.numCells I) ≃ Fin A.card × Fin (I 0).len × Fin (I 1).len :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    ((DeltaN.cellEquiv I).symm.trans (piFinTwoEquiv fun i => Fin (I i).len)))

/-- The place of a pointed set under `⟨m⟩` and a pair of simplices over `([a], [b])`. -/
def gridPlace {A : FinPtd.{u}} {I : Fin 2 → SimplexCategory}
    (x : Under A × (Over (DeltaN.of.{u} I))ᵒᵖ) : GridPlace.{u} A.card (I 0).len (I 1).len where
  colours := x.1.right.card
  rows := (x.2.unop.left.shape 0).len
  cols := (x.2.unop.left.shape 1).len
  size := x.1.right.card * DeltaN.numCells x.2.unop.left.shape
  colourMap := pointedColour x.1.hom
  row := (x.2.unop.hom 0).toOrderHom
  col := (x.2.unop.hom 1).toOrderHom
  boxes := smashBoxes x.1.right x.2.unop.left.shape

/-- The point of a smash product given by a point and a cell. -/
theorem smashBoxes_apply (A : FinPtd.{u}) (I : Fin 2 → SimplexCategory) (a : Fin A.card)
    (x : DeltaN.Cell I) :
    smashBoxes A I (finProdFinEquiv (a, DeltaN.cellEquiv I x)) = (a, x 0, x 1) := by
  change ((finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv I x))).1,
    ((DeltaN.cellEquiv I).symm (finProdFinEquiv.symm
      (finProdFinEquiv (a, DeltaN.cellEquiv I x))).2 0,
    (DeltaN.cellEquiv I).symm (finProdFinEquiv.symm
      (finProdFinEquiv (a, DeltaN.cellEquiv I x))).2 1)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A point of a smash product goes to another one if the place of the second one uses the first
one. -/
theorem smash_map_eq_some_iff {A B : FinPtd.{u}} {X Y : DeltaN.{u} 2} (f : A ⟶ B) (g : Y ⟶ X)
    (c : Fin (A.card * DeltaN.numCells X.shape)) (c' : Fin (B.card * DeltaN.numCells Y.shape)) :
    FinPtd.smash.map (X := (A, (DeltaN.cut 2).obj (op X))) (Y := (B, (DeltaN.cut 2).obj (op Y)))
        (f, (DeltaN.cut 2).map g.op) c = some c' ↔
      UsesBox (smashBoxes A X.shape) (smashBoxes B Y.shape) (pointedColour f) (g 0).toOrderHom
        (g 1).toOrderHom c c' := by
  obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective c'
  obtain ⟨x, rfl⟩ := (DeltaN.cellEquiv X.shape).surjective x
  obtain ⟨y, rfl⟩ := (DeltaN.cellEquiv Y.shape).surjective y
  change ((f (finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv X.shape x))).1).bind
    fun s => ((DeltaN.cut 2).map g.op
      (finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv X.shape x))).2).map fun t =>
        finProdFinEquiv (s, t)) = _ ↔ _
  have h : (DeltaN.cut 2).map g.op (DeltaN.cellEquiv X.shape x) =
      some (DeltaN.cellEquiv Y.shape y) ↔
        (Fin.val ((g 0).toOrderHom (y 0).castSucc) ≤ x 0 ∧
          Fin.val (x 0) < (g 0).toOrderHom (y 0).succ) ∧
        Fin.val ((g 1).toOrderHom (y 1).castSucc) ≤ x 1 ∧
          Fin.val (x 1) < (g 1).toOrderHom (y 1).succ :=
    (DeltaN.cut_map_eq_some_iff g x y).trans Fin.forall_fin_two
  unfold UsesBox Uses
  rw [Equiv.symm_apply_apply, smashBoxes_apply, smashBoxes_apply, ← h]
  refine Option.bind_eq_some_iff.trans ?_
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 ht
    cases finProdFinEquiv.injective e
    refine ⟨?_, ht⟩
    change (f a).elim false _ = true
    rw [hs]
    exact decide_eq_true rfl
  · rintro ⟨hs, ht⟩
    change (f a).elim false _ = true at hs
    cases e : f a with
    | none => rw [e] at hs; exact Bool.noConfusion hs
    | some s =>
      rw [e] at hs
      obtain rfl := of_decide_eq_true hs
      exact ⟨_, rfl, Option.map_eq_some_iff.2 ⟨_, ht, rfl⟩⟩

/-- The smash products of the pointed sets under `⟨m⟩` with the cells of the pairs of simplices over
`([a], [b])`. -/
def smashFunctor (A : FinPtd.{u}) (I : Fin 2 → SimplexCategory) :
    Under A × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ FinPtd.{u} :=
  (Under.forget A).prod ((Over.forget (DeltaN.of.{u} I)).op ⋙ DeltaN.cut 2) ⋙ FinPtd.smash

/-- The functor to places. -/
def placeFunctor (A : FinPtd.{u}) (I : Fin 2 → SimplexCategory) :
    Under A × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ GridPlace.{u} A.card (I 0).len (I 1).len where
  obj := gridPlace
  map {x y} f :=
    { colourMap := pointedColour.{u} f.1.right
      row := (f.2.unop.left 0).toOrderHom
      col := (f.2.unop.left 1).toOrderHom
      boxMap := (smashFunctor A I).map f
      boxMap_eq_some_iff := smash_map_eq_some_iff f.1.right f.2.unop.left
      comp_colourMap := by
        rw [show (gridPlace y).colourMap = pointedColour y.1.hom from rfl, ← Under.w f.1,
          pointedColour_comp]
        rfl
      comp_row := by
        rw [show (gridPlace y).row = (y.2.unop.hom 0).toOrderHom from rfl, ← Over.w f.2.unop]
        rfl
      comp_col := by
        rw [show (gridPlace y).col = (y.2.unop.hom 1).toOrderHom from rfl, ← Over.w f.2.unop]
        rfl }
  map_id x := GridPlace.Hom.ext (pointedColour_id _) rfl rfl ((smashFunctor A I).map_id x)
  map_comp f g :=
    GridPlace.Hom.ext (pointedColour_comp _ _) rfl rfl ((smashFunctor A I).map_comp f g)

end BraidedDualizability.BrTensModel
