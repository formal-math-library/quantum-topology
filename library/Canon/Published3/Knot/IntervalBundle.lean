/-
Oriented interval bundles over a surface, and the signs of crossings in them.
-/
import Canon.Diagram.Projection
import Canon.Geometry.Manifold.MorseTheory.FiberwiseMorse
import Canon.Manifold.IBundle
import Canon.Manifold.Orientation.Euclidean

/-!
# Interval bundles over a surface

Links in an oriented three-manifold which is an interval bundle over a surface are studied by their
projections to the surface.  Neither the surface nor the bundle has a preferred orientation: along a
closed curve on the surface, up and down may be exchanged together with left and right.  So it makes
no sense to ask which of two branches of a link passes over the other.  But the crossing has a sign.

## Main definitions

* `Published3.IsProductChart o J p φ e`: local coordinates in which the map `p` is the projection of
  a product with an interval.
* `Published3.IsBundleOfIntervals I J p`: smooth bundles of open or closed intervals.
* `Published3.IntervalBundle o J p`: oriented interval bundles with the projection `p`.
* `Published3.IsPositiveCrossing o J p c d s t`: two branches over one point of the surface form a
  positive crossing.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

/-- Product coordinates for the map `p` from an oriented three-manifold `N` to a surface `F`: a
positively oriented chart `φ` of `N` and a chart `e` of `F`, in which `p` is the vertical projection
`(x, y, z) ↦ (x, y)`.  The interior points of `N` over the domain of `e` correspond to the points
`(x, y, z)` with `(x, y)` in the image of `e` and `-1 < z < 1`.  The coordinate `z` is the height.

See more: standard textbooks
Convention: only interior points of `N` have coordinates, so that the fibres are open intervals. -/
structure IsProductChart (o : Manifold.Orientation I N) (J : ModelWithCorners ℝ E' H')
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] (p : N → F)
    (φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- The chart of the manifold is smooth. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ φ.source
  /-- Its differential is an isomorphism which preserves the orientation. -/
  preservesAt : ∀ x ∈ φ.source, o.PreservesAt (Manifold.Orientation.euclidean 3) φ x
  /-- The chart of the surface is smooth, and so is its inverse. -/
  base : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target
  /-- The coordinates are defined at the interior points over the domain of `e`, and the heights
  fill the interval from `-1` to `1`. -/
  domain : φ.source = {x | I.IsInteriorPoint x ∧ p x ∈ e.source} ∧
    φ.target = {q | Diagram.vertProj q ∈ e.target ∧ q 2 ∈ Set.Ioo (-1) 1}
  /-- In the coordinates, `p` is the vertical projection. -/
  vertProj_eq : ∀ x ∈ φ.source, Diagram.vertProj (φ x) = e (p x)

omit [IsManifold I ∞ N] in
variable (I) in
/-- The map `p` is a smooth bundle of intervals: a smooth fibre bundle whose fibres are lines, that
is, open intervals, or one whose fibres are closed intervals. -/
def IsBundleOfIntervals (J : ModelWithCorners ℝ E' H') {F : Type*} [TopologicalSpace F]
    [ChartedSpace H' F] (p : N → F) : Prop :=
  Manifold.IsSmoothFiberBundle J I ℝ p ∨ ∃ s, Manifold.IsIBundleWithZeroSection I J p s

/-- An oriented three-manifold `N` as an interval bundle over a surface `F`, with projection `p`.
The projection is a smooth fibre bundle, whose fibres are all open intervals or all closed ones.
The bundle has a set of product coordinates which cover the interior of the surface.  Two of them
give a point the same height up to sign: on every fibre they agree or differ by its reflection.
The surface is part of the notion: `F` is a Hausdorff smooth manifold, and it may have a boundary.

See more: standard textbooks
Convention: the fibres may be open or closed; the product coordinates, which are those of the interior points, reduce the structure group to the identity and the reflection of the interval. -/
structure IntervalBundle (o : Manifold.Orientation I N) (J : ModelWithCorners ℝ E' H')
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] (p : N → F) where
  /-- The surface is a smooth manifold: its charts are smoothly compatible. -/
  [isManifold : IsManifold J ∞ F]
  /-- The surface is a Hausdorff space. -/
  [t2Space : T2Space F]
  /-- The projection is a smooth bundle of intervals. -/
  isBundleOfIntervals : IsBundleOfIntervals I J p
  /-- The product coordinates: a chart of `N` and a chart of `F`. -/
  charts : Set (OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)) ×
    OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
  /-- They are product coordinates for `p`. -/
  isProductChart' : ∀ c ∈ charts, IsProductChart o J p c.1 c.2
  /-- They cover the interior of the surface. -/
  exists_mem_source' : ∀ y, J.IsInteriorPoint y → ∃ c ∈ charts, y ∈ c.2.source
  /-- The height of a point is determined up to sign. -/
  abs_height_eq' : ∀ c ∈ charts, ∀ c' ∈ charts, ∀ x ∈ c.1.source ∩ c'.1.source,
    |c'.1 x 2| = |c.1 x 2|

/-- The curves `c` and `d` in an interval bundle form a **positive crossing** at the parameters `s`
and `t`: the points `c s` and `d t` lie over the same point of the surface, and in product
coordinates the pair of the velocities of the projected branches is positively oriented if the first
branch is the higher one, and negatively oriented if it is the lower one.

See more: standard textbooks
Convention: a crossing is positive when the velocities of the upper and the lower branch, in this order, are a positive basis of the plane of the coordinates `(x, y)`. -/
def IsPositiveCrossing (o : Manifold.Orientation I N) (J : ModelWithCorners ℝ E' H')
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] (p : N → F) (c d : ℝ → N) (s t : ℝ) :
    Prop :=
  p (c s) = p (d t) ∧ ∃ φ e, IsProductChart o J p φ e ∧ c s ∈ φ.source ∧ d t ∈ φ.source ∧
    0 < Diagram.planeDet (deriv (e ∘ p ∘ c) s) (deriv (e ∘ p ∘ d) t) * (φ (c s) 2 - φ (d t) 2)

end Published3
