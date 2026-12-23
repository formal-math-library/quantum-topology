/-
Ideal triangles: an oriented closed disc without three points of its boundary circle.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Ideal triangles

An ideal triangle is what is left of an oriented closed disc when three points of its boundary
circle are removed.  The boundary circle without the three points falls into three open arcs,
the sides of the ideal triangle.  Ideal triangulations of punctured surfaces are made of ideal
triangles glued along their sides.

Here the disc is any smooth manifold that is diffeomorphic to the closed unit disc of the plane,
and the three points are any three different points of its boundary.  The space that is left is
homeomorphic to `Surface.idealTriangle` (`Canon.Surface.IdealTriangulation`), the closed
triangle of barycentric coordinates without its vertices, and `Surface.IsIdealTriangle`
(`Canon.Surface.IdealTriangle`) says when a smooth oriented surface is parametrised by that
triangle.

## Main definitions

* `Surface.IdealTriangle I D`: an ideal triangle in the closed disc `D`, given by an orientation
  of `D` and three different points of the boundary of `D`; it has the set `carrier` of its
  points and the set `sides` of its sides.
-/

open scoped Manifold ContDiff

namespace Surface

/-- An *ideal triangle* in the smooth manifold `D`: an oriented closed disc without three points
of its boundary circle, together with its sides.

The manifold `D` is required to be a closed disc, that is, to be diffeomorphic to the closed
unit disc of the plane: there is a smooth map `Φ` from `D` to the plane whose image is the closed
unit disc, with an inverse `Ψ` that is smooth on the closed unit disc.  The data are an
orientation of `D` and three different points `vertex 0`, `vertex 1`, `vertex 2` of the boundary
of `D`.  The ideal triangle is `carrier`, the set of the points of `D` other than these three
points.  The part of the boundary circle that is left in it is the boundary of `D` without the
three points, and the *sides* of the ideal triangle are the connected components of this set;
`sides` is the set of the sides.

Both sets are determined by the three points, so an ideal triangle in `D` amounts to an
orientation of `D` and three different points of its boundary.

See more: fkl-unicity p.16
See more: frohman-kb-structure p.5
See more: abdiel-frohman-frobenius p.7
Convention: the disc is a smooth manifold over any model with corners, with a diffeomorphism onto the closed unit disc of the plane; its boundary circle is the boundary of the manifold and its orientation is that of the smooth manifold; the sides form a set of subsets of the disc. -/
structure IdealTriangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (D : Type*) [TopologicalSpace D]
    [ChartedSpace H D] [IsManifold I ∞ D] where
  /-- The manifold `D` is a closed disc: it is diffeomorphic to the closed unit disc of the
  plane. -/
  isClosedDisc : ∃ (Φ : D → EuclideanSpace ℝ (Fin 2)) (Ψ : EuclideanSpace ℝ (Fin 2) → D),
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ Ψ (Metric.closedBall 0 1) ∧
    Set.range Φ = Metric.closedBall 0 1 ∧ ∀ x, Ψ (Φ x) = x
  /-- The orientation of the disc. -/
  orientation : Manifold.Orientation I D
  /-- The three points that are removed from the disc. -/
  vertex : Fin 3 → D
  /-- The three points are different. -/
  vertex_injective : Function.Injective vertex
  /-- The three points lie on the boundary circle of the disc. -/
  vertex_mem_boundary : ∀ k, vertex k ∈ I.boundary D
  /-- The set of the points of the ideal triangle. -/
  carrier : Set D
  /-- The ideal triangle consists of the points of the disc other than the three points. -/
  carrier_eq : carrier = (Set.range vertex)ᶜ
  /-- The set of the sides of the ideal triangle. -/
  sides : Set (Set D)
  /-- The sides are the connected components of the boundary circle without the three points. -/
  mem_sides_iff : ∀ s : Set D, s ∈ sides ↔ ∃ x ∈ I.boundary D \ Set.range vertex,
    s = connectedComponentIn (I.boundary D \ Set.range vertex) x

end Surface
