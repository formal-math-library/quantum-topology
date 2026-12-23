import Canon.Export.Skein.MarkedSurfaceLink
import Canon.Skein.DiagramDegree
import Canon.Surface.Curve

/-!
# Multicurves of a marked surface and flat links

A diagram on a marked surface without crossings and without contractible loops is a multicurve.
The link that it represents is flat: its framing is vertical, it lies over the curves of the
diagram, and the heights of its ends grow along every boundary edge.  A multicurve is given here as
the set of points of the surface below such a link.

## Main definitions

* `Published2.IsFlat o T`: the tangle `T` is flat.
* `Published2.FlatMulticurve o`: the multicurves of a marked surface.
* `Published2.FlatMulticurve.Represents X T`: the multicurve `X` represents the flat link `T`.
* `Published2.FlatMulticurve.IsIsotopic X Y`: isotopy of multicurves.
-/

open Set Skein
open scoped Manifold ContDiff

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The tangle `T` in the thickening of the oriented surface `S` is **flat**: its framing is
vertical, its diagram has no crossing and no loop which bounds a disc, and on every boundary edge
the heights of its ends increase in the direction of the boundary.  Arcs may be parallel to the
boundary.

See more: przytycki-sikora-skein-algebras-surfaces p.5
See more: le-triangular p.6
Convention: the boundary has the direction induced by the orientation of the surface, which is Lê's positive order; a loop is contractible when it bounds an embedded disc. -/
def IsFlat (o : Manifold.Orientation I S) (T : StatedSurfaceTangle I S) : Prop :=
  T.IsInDiagramPosition ∧ T.doublePoints = ∅ ∧
    (∀ C ⊆ Prod.fst '' T.1.1, ¬ Surface.BoundsDisk C) ∧ T.IsPositivelyOrdered o

/-- A **multicurve** of a marked surface: a diagram without crossings and without contractible
loops, that is, the set of points of the surface below a flat link.  The links over one multicurve
differ in the heights of their points and the widths of their bands only.

The surface `S` without its marked points is the open subset `U`, with the orientation `o`; the ends
of a multicurve avoid the marked points and lie on boundary components of `S` with a marked point.
The empty set is a multicurve.

See more: przytycki-sikora-skein-algebras-surfaces p.5 -/
@[ext]
structure FlatMulticurve {U : TopologicalSpace.Opens S} (o : Manifold.Orientation I U) where
  /-- The points of the curves. -/
  carrier : Set U
  /-- The curves are the diagram of a flat link. -/
  exists_isFlat : ∃ T : StatedSurfaceTangle I U, Export.IsMarkedSurfaceLink T ∧ IsFlat o T ∧
    Prod.fst '' T.1.1 = carrier

variable {U : TopologicalSpace.Opens S} {o : Manifold.Orientation I U}

/-- The multicurve `X` represents the link `T`: the link is flat, and `X` is its diagram. -/
def FlatMulticurve.Represents (X : FlatMulticurve o) (T : StatedSurfaceTangle I U) : Prop :=
  Export.IsMarkedSurfaceLink T ∧ IsFlat o T ∧ Prod.fst '' T.1.1 = X.carrier

/-- The multicurves `X` and `Y` are **isotopic** within the set of multicurves: there is a family of
multicurves from `X` to `Y`, parametrised by the times from `0` to `1`, whose curves depend smoothly
on the time.  This means that bands which depend smoothly on the time form a link represented by the
multicurve at every time.

See more: przytycki-sikora-skein-algebras-surfaces p.5
Convention: the family is parametrised by the real line, of which the times from `0` to `1` are used. -/
def FlatMulticurve.IsIsotopic (X Y : FlatMulticurve o) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → U × ℝ) (a : ℝ → Fin m → ℝ × ℝ → U × ℝ)
    (Z : ℝ → FlatMulticurve o) (T : ℝ → StatedSurfaceTangle I U),
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary U) (c u) (a u) ∧
      (T u).1 = (bandSystemSet (c u) (a u), bandEnds (a u) fun _ _ => 1) ∧
      (Z u).Represents (T u)) ∧
    Z 0 = X ∧ Z 1 = Y

end Published2
