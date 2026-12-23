import Canon.PrTensor.Presentation.Proofs.GridPoints.GridBicategory
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridMoves
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridWords
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Charts of the points of grids at places

The points of the restriction of a grid to a place are a chart of the family of its cells at the
unit boxes.  Morphisms of grids and morphisms of places give 1-cells between these charts, and icons
give 2-cells.

## Main definitions

* `BraidedDualizability.BrTensModel.GridPlace.chart`: the chart.
* `BraidedDualizability.BrTensModel.GridPlace.chartFunctor`: the strict functor of bicategories.
-/

universe v u

noncomputable section

open CategoryTheory Bicategory

namespace BraidedDualizability.BrTensModel.GridPlace

open TensModel PrTensor

variable {k : Type u} [Field k] {m a b : ℕ} {L M O N : GridData k m (Fin (a + 1)) (Fin (b + 1))}
  {p q s t : GridPlace.{v} m a b}

/-- The chart of the points of the restriction of a grid to a place. -/
abbrev chart (L : GridData k m (Fin (a + 1)) (Fin (b + 1))) (p : GridPlace.{v} m a b) :
    PrOp2.Chart k :=
  gridChart (L.pullback p.colourMap p.row p.col) p.boxes

/-- The restriction of the image of a point under a morphism of grids is a 1-cell. -/
theorem isHom_moveTo (F : GridHom L M) {n r s N n' r' s' N' : ℕ} {φ₀ : ColourMap n m}
    {f₀ : Fin (r + 1) →o Fin (a + 1)} {g₀ : Fin (s + 1) →o Fin (b + 1)}
    (e : Fin N ≃ Fin n × Fin r × Fin s) (e' : Fin N' ≃ Fin n' × Fin r' × Fin s')
    (φ : ColourMap n' n) (f : Fin (r' + 1) →o Fin (r + 1)) (g : Fin (s' + 1) →o Fin (s + 1))
    (α : Fin N → Option (Fin N')) (hα : ∀ c c', α c = some c' ↔ UsesBox e e' φ f g c c') :
    PrOp2.Chart.IsHom (gridChart (L.pullback φ₀ f₀ g₀) e)
      (gridChart (M.pullback (φ.comp φ₀) (f₀.comp f) (g₀.comp g)) e')
        (α, GridPoint.moveTo φ₀ f₀ g₀ φ f g F) := by
  refine PrOp2.Chart.isHom_of_isWord fun c' => PrOp2.Chart.IsWord.congr (fun c => (hα c c').symm) ?_
  exact PrOp2.Chart.IsWord.comp (isCellWord (L.pullback φ₀ f₀ g₀) e
    (φ.toFun (ComparisonTheorems.TCPresentation.Points.singleColour (e' c').1)) _ _
    (f.monotone (Fin.castSucc_lt_succ (i := (e' c').2.1)).le) _ _
    (g.monotone (Fin.castSucc_lt_succ (i := (e' c').2.2)).le))
      (((F.hom _).row _ _ _).cocontinuous _ _ _)

/-- The restriction of the image of a point under a morphism of grids, as a 1-cell between the
charts. -/
def arrow (F : GridHom L M) (u : p ⟶ q) : chart L p ⟶ chart M q :=
  ⟨(u.boxMap, move F u), by
    induction u using Hom.ind with
    | _ φ f g e α hα => exact isHom_moveTo F p.boxes e φ f g α hα⟩

/-- The index map of the 1-cell is the map of the boxes. -/
theorem arrow_index (F : GridHom L M) (u : p ⟶ q) : (arrow F u).index = u.boxMap :=
  rfl

/-- The functor of the 1-cell. -/
theorem arrow_functor (F : GridHom L M) (u : p ⟶ q) : (arrow F u).functor = move F u :=
  rfl

/-- The 2-cell that an icon gives. -/
def arrowMap {F G : GridHom L M} (η : F ⟶ G) : ∀ {u v : p ⟶ q}, u = v → (arrow F u ⟶ arrow G v)
  | u, _, rfl => ⟨moveMap η u, (arrow_index F u).trans (arrow_index G u).symm⟩

variable (L) in
/-- The 1-cell of identities. -/
theorem arrow_id (p : GridPlace.{v} m a b) : arrow (GridHom.id L) (𝟙 p) = 𝟙 (chart L p) :=
  PrOp2.Chart.hom_ext ((arrow_index (GridHom.id L) (𝟙 p)).trans
    (PrOp2.Chart.id_index (chart L p)).symm)
      ((arrow_functor (GridHom.id L) (𝟙 p)).trans ((move_id L p).trans
        (PrOp2.Chart.id_functor (chart L p)).symm))

/-- The 1-cells of composites. -/
theorem arrow_comp (F : GridHom L M) (G : GridHom M O) (u : p ⟶ q) (v : q ⟶ s) :
    arrow (F.comp G) (u ≫ v) = arrow F u ≫ arrow G v :=
  PrOp2.Chart.hom_ext ((arrow_index (F.comp G) (u ≫ v)).trans
    (PrOp2.Chart.comp_index (arrow F u) (arrow G v)).symm)
      ((arrow_functor (F.comp G) (u ≫ v)).trans ((move_comp F G u v).symm.trans
        (PrOp2.Chart.comp_functor (arrow F u) (arrow G v)).symm))

/-- The 2-cell of an identity. -/
theorem arrowMap_id (F : GridHom L M) (u : p ⟶ q) (h : u = u) : arrowMap (𝟙 F) h = 𝟙 (arrow F u) :=
  PrOp2.Chart.hom₂_ext (moveMap_id F u)

/-- The 2-cell of a composite. -/
theorem arrowMap_comp {F G H : GridHom L M} (η : F ⟶ G) (θ : G ⟶ H) {u v w : p ⟶ q} (h : u = v)
    (h' : v = w) : arrowMap (η ≫ θ) (h.trans h') = arrowMap η h ≫ arrowMap θ h' := by
  subst h h'
  exact PrOp2.Chart.hom₂_ext (moveMap_comp η θ u)

/-- The 2-cell of an icon after a morphism. -/
theorem arrowMap_whiskerLeft (F : GridHom L M) {G G' : GridHom M O} (η : G ⟶ G') (u : p ⟶ q)
    {v v' : q ⟶ s} (h : v = v') (h' : u ≫ v = u ≫ v') :
    arrowMap (GridHom.hcomp (𝟙 F) η) h' ≍ arrow F u ◁ arrowMap η h := by
  subst h
  exact PrOp2.Chart.hom₂_heq (arrow_comp F G u v) (arrow_comp F G' u v)
    (moveMap_whiskerLeft F η u v)

/-- The 2-cell of an icon before a morphism. -/
theorem arrowMap_whiskerRight {F F' : GridHom L M} (η : F ⟶ F') (G : GridHom M O) {u u' : p ⟶ q}
    (v : q ⟶ s) (h : u = u') (h' : u ≫ v = u' ≫ v) :
    arrowMap (GridHom.hcomp η (𝟙 G)) h' ≍ arrowMap η h ▷ arrow G v := by
  subst h
  exact PrOp2.Chart.hom₂_heq (arrow_comp F G u v) (arrow_comp F' G u v)
    (moveMap_whiskerRight η G u v)

variable (k m a b) in
/-- The strict functor of bicategories that sends a grid and a place to the chart of the points of
the restriction. -/
def chartFunctor : StrictPseudofunctor (GridData k m (Fin (a + 1)) (Fin (b + 1)) ×
    LocallyDiscrete (GridPlace.{v} m a b)) (PrOp2.Chart k) := .mk''
  { obj X := chart X.1 X.2.as
    map F := arrow F.1 F.2.as
    map₂ η := arrowMap η.1 (Discrete.eq_of_hom η.2)
    map₂_id F := arrowMap_id F.1 F.2.as _
    map₂_comp η θ := arrowMap_comp η.1 θ.1 _ _
    map_id X := arrow_id X.1 X.2.as
    map_comp F G := arrow_comp F.1 G.1 F.2.as G.2.as
    map₂_whisker_left F _ G' η :=
      (conj_eqToHom_iff_heq _ _ _ (arrow_comp F.1 G'.1 F.2.as G'.2.as)).2
        (arrowMap_whiskerLeft F.1 η.1 F.2.as _ _)
    map₂_whisker_right {_ _ _ _ F'} η G :=
      (conj_eqToHom_iff_heq _ _ _ (arrow_comp F'.1 G.1 F'.2.as G.2.as)).2
        (arrowMap_whiskerRight η.1 G.1 G.2.as _ _) }

end BraidedDualizability.BrTensModel.GridPlace
