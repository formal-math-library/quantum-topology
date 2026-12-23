/-
Surfaces with a marked point on each boundary circle, after Bakalov and Kirillov.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.Clopen

/-!
# Surfaces with a marked point on each boundary circle

An e-surface is a compact oriented smooth surface, possibly with boundary, with one marked point
chosen on each boundary circle.  The surface may be disconnected or empty.

## Main definition

* `Surface.ESurface I S`: the structure of an e-surface on the smooth manifold `S`.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The structure of an *e-surface* on a smooth manifold `S` modelled on `I`: the model vector
space has dimension two, `S` is compact and Hausdorff, it carries an orientation, and a set of
marked points is given, contained in the boundary, with exactly one point on each boundary
circle, that is, on each connected component of the boundary.

See more: bakalov-kirillov-lego-teichmuller-game p.4
Convention: the surface is a smooth manifold over any model with corners whose vector space has dimension two; it need not be connected, and without boundary there is no marked point. -/
structure ESurface (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation I S
  /-- The surface has dimension two. -/
  finrank_eq_two : Module.finrank ℝ E = 2
  /-- The surface is a Hausdorff space. -/
  t2Space : T2Space S
  /-- The surface is compact. -/
  compactSpace : CompactSpace S
  /-- The marked points. -/
  markedPoints : Set S
  /-- The marked points lie on the boundary. -/
  markedPoints_subset : markedPoints ⊆ I.boundary S
  /-- Each boundary circle carries exactly one marked point. -/
  existsUnique_markedPoint : ∀ x ∈ I.boundary S,
    ∃! p, p ∈ markedPoints ∧ p ∈ connectedComponentIn (I.boundary S) x

end Surface
