/-
Links in thickened closed oriented surfaces.
-/
import Canon.Knot.Basic
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Links in thickened surfaces

A thickened surface is the product `S × [0, 1]` of a closed oriented surface `S` with the unit
interval.  This file sets up pairs `(S × [0, 1], L)`, where `L` is an oriented link in the interior
of the thickened surface which meets every connected component, the objects whose stable
equivalence classes are the virtual links.

The surface is a Mathlib manifold: a compact Hausdorff boundaryless smooth manifold modelled on a
real vector space of dimension two, with an orientation in the sense of
`Manifold.Orientation`.  It need not be connected and it may be empty.  The thickened surface is
the product manifold with boundary `S × unitInterval`, and a link in it is a parametrized link in
the sense of `Knot.Link`.

## Main definitions

* `Virtual.SurfaceLink`: a link in a thickened closed oriented surface, every component of which
  meets the link.
* `Virtual.SurfaceLink.proj`, `Virtual.SurfaceLink.height`: the projection of the link to the
  surface and its height in the interval.
* `Virtual.SurfaceLink.IsRegular`: the projection of the link to the surface is generic.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Virtual

/-- A link in a thickened closed oriented surface: a pair `(S × [0, 1], L)`.

The surface `S` is a compact Hausdorff smooth manifold without boundary, modelled on a real normed
space `E` of dimension two through the model with corners `model`, and it carries an orientation.
It is not assumed to be connected.  The thickened surface is the product `S × unitInterval`, a
manifold with boundary `S × {0, 1}`.  The link is a parametrized link with `n` components in the
thickened surface which lies in its interior `S × (0, 1)`, and every connected component of the
thickened surface contains a point of the link.

See more: kuperberg-what-is-a-virtual-link p.1
See more: kuperberg-what-is-a-virtual-link p.2
Convention: the link is parametrized, which numbers and orients its components; it lies in the interior of the thickened surface; the surface and its model live in the lowest universe. -/
structure SurfaceLink where
  /-- The vector space on which the surface is modelled. -/
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  /-- The model space of the charts of the surface. -/
  H : Type
  [topologicalSpaceH : TopologicalSpace H]
  /-- The model with corners of the surface. -/
  model : ModelWithCorners ℝ E H
  /-- The surface has dimension two. -/
  finrank_eq : finrank ℝ E = 2
  /-- The surface. -/
  S : Type
  [topologicalSpace : TopologicalSpace S]
  [chartedSpace : ChartedSpace H S]
  [isManifold : IsManifold model ∞ S]
  [t2Space : T2Space S]
  [compactSpace : CompactSpace S]
  [boundaryless : BoundarylessManifold model S]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation model S
  /-- The number of components of the link. -/
  n : ℕ
  /-- The link, in the thickened surface. -/
  link : Knot.Link (model.prod (𝓡∂ 1)) (S × unitInterval) n
  /-- The link lies in the interior of the thickened surface. -/
  mem_interior : ∀ i t, 0 < ((link i t).2 : ℝ) ∧ ((link i t).2 : ℝ) < 1
  /-- Every connected component of the thickened surface meets the link. -/
  meets : ∀ x : S × unitInterval, ∃ i t, link i t ∈ connectedComponent x

namespace SurfaceLink

instance instNormedAddCommGroupE (P : SurfaceLink) : NormedAddCommGroup P.E :=
  P.normedAddCommGroup

instance instNormedSpaceE (P : SurfaceLink) : NormedSpace ℝ P.E := P.normedSpace

instance instTopologicalSpaceH (P : SurfaceLink) : TopologicalSpace P.H := P.topologicalSpaceH

instance instTopologicalSpaceS (P : SurfaceLink) : TopologicalSpace P.S := P.topologicalSpace

instance instChartedSpaceS (P : SurfaceLink) : ChartedSpace P.H P.S := P.chartedSpace

instance instIsManifoldS (P : SurfaceLink) : IsManifold P.model ∞ P.S := P.isManifold

instance instT2SpaceS (P : SurfaceLink) : T2Space P.S := P.t2Space

instance instCompactSpaceS (P : SurfaceLink) : CompactSpace P.S := P.compactSpace

instance instBoundarylessS (P : SurfaceLink) : BoundarylessManifold P.model P.S := P.boundaryless

variable (P : SurfaceLink)

/-- The projection of the `i`-th component of the link to the surface, as a periodic curve. -/
def proj (i : Fin P.n) (t : ℝ) : P.S := (P.link i t).1

/-- The height of the `i`-th component of the link in the interval, as a periodic function. -/
def height (i : Fin P.n) (t : ℝ) : ℝ := ((P.link i t).2 : ℝ)

/-- The tangent vector, at the parameter `t`, of the projection of the `i`-th component of the
link to the surface. -/
def tangent (i : Fin P.n) (t : ℝ) : TangentSpace P.model (P.proj i t) :=
  mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) t (1 : ℝ)

/-- The projection of the link to the surface is regular (generic): the projected curves are
immersed, the projection has no triple points, and its double points are transversal.

In detail: the tangent vector of the projection of each component vanishes nowhere; of three
points of the link that lie over the same point of the surface, two coincide (they have the same
height); and two distinct points of the link over the same point of the surface have linearly
independent projected tangent vectors in the tangent plane of the surface there.

See more: carter-kamada-saito-stable-equivalence p.2
See more: kuperberg-what-is-a-virtual-link p.1
Convention: the surface is closed, as for every link in a thickened surface here; a diagram on a compact surface with boundary is read on a closed surface into which that surface embeds; the tangent vector of the projection is its derivative, which exists since a link is smooth. -/
def IsRegular : Prop :=
  (∀ i t, P.tangent i t ≠ 0) ∧
    (∀ i j k s t u, P.proj i s = P.proj j t → P.proj j t = P.proj k u →
      P.height i s = P.height j t ∨ P.height j t = P.height k u ∨ P.height i s = P.height k u) ∧
    ∀ i j s t, P.proj i s = P.proj j t → P.height i s ≠ P.height j t →
      LinearIndependent ℝ ![P.tangent i s, P.tangent j t]

end SurfaceLink

end Virtual
