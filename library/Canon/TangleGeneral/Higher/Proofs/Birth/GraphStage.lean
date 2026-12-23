import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraphLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.Chain

/-!
# Deformations through graphs over fields of planes

Centres, planes, heights and intervals chosen for the data of a part of the labelled tangles with
fixed numbers of intervals, with a source of labels and one source point at each parameter, deform
the part into itself when the graphs with the sheared labels stay in it, depend on the simplices
alone and are natural.  The planes and centres need no coordinates, so straight lines of heights
and of their forms are such deformations.  The source may change with the times over the same
source points, as when its values move.  The values follow the shears by an action at shares of the
parameters chosen for the times.

## Main definitions

* `TangleGeneral.Higher.GraphChoice S r`: graphs and sources for the data.
* `TangleGeneral.Higher.GraphChoice.stage`: the deformation.

## Main results

* `TangleGeneral.Higher.GraphChoice.toSimplex_stage`: its values are the labelled graphs.
* `TangleGeneral.Higher.GraphChoice.graph_congr`: equal choices give one graph.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}

/-- Graphs over planes and sources of labels for the data of a part, which depend on the simplices
alone, are natural and lie in the part. -/
structure GraphChoice (S : SimplexData (Z : SSet)) (r : Fin (k + n)) where
  /-- The intervals at given times. -/
  intervals : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len
  /-- The centres. -/
  centre : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The planes. -/
  plane : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    (Fin (L.unop.len + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The heights. -/
  height : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    (Fin (k + n) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ
  /-- The family the labels come from at given times. -/
  source : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len
  /-- Its point at each parameter. -/
  point : ∀ {L}, S.Data L →
    C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))
  /-- It is a point of the family. -/
  point_mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) s,
    point D s ∈ fibre (source w D).M s
  /-- The planes form fields. -/
  isPlaneField : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), IsPlaneField (plane w D)
  /-- The centres are smooth. -/
  contDiff_centre : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    ContDiff ℝ ∞ (centre w D)
  /-- So are the heights. -/
  contDiff_height : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    ContDiff ℝ ∞ (height w D)
  /-- The graphs are placed. -/
  placed : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (centre w D) (plane w D) (height w D) (intervals w D)
  /-- The action by which the values follow the shears. -/
  action : TwistAction k (n + 1) V
  /-- Their shares at given times. -/
  share : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    C(ExtSimplex L.unop.len, unitInterval)
  /-- The source planes lie over the planes. -/
  isSource : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L.unop.len),
    IsSourcePlane (plane w D s.1) r
      (pathStart (markProj π V) ((source w D).label ⟨(point D s, s), point_mem w D s⟩))
  /-- The labelled graphs are in the part. -/
  mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    planeGraphLabelled (isPlaneField w D) (contDiff_centre w D) (contDiff_height w D) (placed w D)
      action (share w D) (source w D) (sectionPoints _ (point D) (point_mem w D))
      (fun q ↦ isSource w D q.1.2) ∈ Z.obj L
  /-- The choices depend on the simplices alone. -/
  congr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' →
      intervals w D = intervals w D' ∧ source w D = source w D' ∧ ∀ s : ExtSimplex L.unop.len,
        point D s = point D' s ∧ centre w D s.1 = centre w D' s.1 ∧
          plane w D s.1 = plane w D' s.1 ∧ ∀ y, height w D (y, s.1) = height w D' (y, s.1)
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    intervals (w ∘ f.unop.toOrderHom) (S.comap f D) =
        (fun i ↦ (intervals w D i).spatial f.unop.toOrderHom) ∧
      source (w ∘ f.unop.toOrderHom) (S.comap f D) = (source w D).spatial f.unop.toOrderHom ∧
        ∀ s : ExtSimplex L'.unop.len,
          point (S.comap f D) s = point D (ExtSimplex.map f.unop.toOrderHom s) ∧
            centre (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
              centre w D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
            plane (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
              plane w D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
            ∀ y, height (w ∘ f.unop.toOrderHom) (S.comap f D) (y, s.1) =
              height w D (y, (ExtSimplex.map f.unop.toOrderHom s).1)
  /-- So do the shares depend on the simplices alone. -/
  share_congr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → share w D = share w D'
  /-- The shares commute with maps of vertices. -/
  share_natural : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L'.unop.len),
    share (w ∘ f.unop.toOrderHom) (S.comap f D) s =
      share w D (ExtSimplex.map f.unop.toOrderHom s)

namespace GraphChoice

variable {S : SimplexData (Z : SSet)} {r : Fin (k + n)} (C : GraphChoice S r)

/-- The labelled graph. -/
def graph {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    (Z : SSet).obj L :=
  ⟨_, C.mem w D⟩

/-- Equal choices give one graph. -/
theorem graph_congr {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') : C.graph w D = C.graph w D' := by
  obtain ⟨hI, hs, hp⟩ := C.congr w h
  exact Subtype.ext <| planeGraphLabelled_congr (hU := fun q ↦ C.isSource w D q.1.2)
    (hU' := fun q ↦ C.isSource w D' q.1.2)
    (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun s ↦ (hp s).2.1) (fun s ↦ (hp s).2.2.1)
      (fun y s ↦ (hp s).2.2.2 y) hI) hs (ContinuousMap.ext fun s ↦ (hp s).1) (C.share_congr w h)

/-- The graphs commute with maps of vertices. -/
theorem graph_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    C.graph (w ∘ f.unop.toOrderHom) (S.comap f D) = (Z : SSet).map f (C.graph w D) := by
  obtain ⟨hI, hs, hp⟩ := C.natural f w D
  exact Subtype.ext <| planeGraphLabelled_spatial (hU := fun q ↦ C.isSource w D q.1.2)
    (hU₁ := fun q ↦ C.isSource _ (S.comap f D) q.1.2) f.unop.toOrderHom
    (planeGraphBordism_spatial _ _ _ _ _ _ _ _ f.unop.toOrderHom (fun s ↦ (hp s).2.1)
      (fun s ↦ (hp s).2.2.1) (fun y s ↦ (hp s).2.2.2 y) hI) hs (fun s ↦ (hp s).1)
    (C.share_natural f w D)

/-- **The deformation.** -/
def stage : S.Stage where
  deform w D := S.choose (C.graph w D)
  congr := fun {L} w {D D'} h ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact C.graph_congr w h
  natural := fun {L L'} f w D ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact C.graph_natural f w D

/-- **Its values are the labelled graphs.** -/
theorem toSimplex_stage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    S.toSimplex (C.stage.deform w D) = C.graph w D :=
  S.toSimplex_choose _

end GraphChoice

end TangleGeneral.Higher
