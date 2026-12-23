/-
Compact connected oriented surfaces.
-/
import Canon.Manifold.Orientation

/-!
# Compact connected oriented surfaces

A compact connected oriented surface is a compact connected smooth manifold of dimension two,
with or without boundary, together with an orientation.  Here the surface is a smooth manifold
`S` modelled on a model with corners `I`; that the model space has dimension two and that `S` is
Hausdorff, compact and connected are laws, and the orientation is a `Manifold.Orientation`.

## Main definition

* `Surface.CompactConnectedOriented I S`: the structure of a compact connected oriented surface
  on the smooth manifold `S` modelled on `I`.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The structure of a **compact connected oriented surface** on a smooth manifold `S` modelled
on `I`: the model vector space has dimension two, the space `S` is Hausdorff, compact and
connected, and it carries an orientation.  The surface may have a boundary: the disc, the
annulus and the sphere are compact connected surfaces.  The orientation is the only datum.

See more: habiro-claspers p.6
See more: habiro-claspers p.37
Convention: the surface is a smooth manifold over any model with corners whose vector space has dimension two, so that its boundary may be empty and may have corners; a connected space is not empty. -/
structure CompactConnectedOriented (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation I S
  /-- The surface has dimension two. -/
  finrank_eq_two : Module.finrank ℝ E = 2
  /-- The surface is a Hausdorff space. -/
  t2Space : T2Space S
  /-- The surface is compact. -/
  compactSpace : CompactSpace S
  /-- The surface is connected. -/
  connectedSpace : ConnectedSpace S

end Surface
