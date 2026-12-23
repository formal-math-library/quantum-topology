import Canon.Diagram.Plane
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.Basic

/-!
# The checkerboard colouring of a plane diagram with a white outer region

The curves of a plane diagram cut the plane into regions.  A checkerboard colouring paints the
regions black and white so that neighbours along an arc never get the same colour.  A diagram has
two of them, which differ by the exchange of the colours; one of the two leaves the unbounded
region white.

## Main definitions

* `Published.LinkDiagram.IsOuterColouring D B`: the set `B` is the union of the black regions of a
  checkerboard colouring of the plane diagram `D` in which the unbounded region is white.
-/

namespace Published.LinkDiagram

open Diagram Filter Topology

/-- The set `black` is the set of the black points in a **checkerboard colouring with a white outer
region** of the plane diagram `D`.

* No point of the curves of `D` is black.
* The points of one region, that is, of one connected component of the complement of the curves,
  have one colour: all of them are black or all of them are white.
* A curve separates the colours: off the crossings, exactly one of the two points at a small
  distance `s` from a point of the curve, to its left and to its right along the normal, is black.
* The black points form a bounded set, so that the unbounded region is white.

See more: clay-rolfsen-ordered-groups p.66
Convention: a colouring is given by the set of its black points; the points on the curves have no colour, and the unbounded region is white. -/
structure IsOuterColouring {n : ℕ} (D : PlaneDiagram n)
    (black : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- No point of the curves is black. -/
  disjoint : ∀ i t, D i t ∉ black
  /-- The points of one region have the same colour. -/
  region : ∀ p, ∀ q ∈ connectedComponentIn (⋃ i, Set.range (D i))ᶜ p, (q ∈ black ↔ p ∈ black)
  /-- The two sides of a curve have different colours. -/
  sides : ∀ i t, D i t ∉ D.crossings → ∀ᶠ s in 𝓝[>] (0 : ℝ),
    (D i t + s • !₂[-deriv (D i) t 1, deriv (D i) t 0] ∈ black ↔
      D i t - s • !₂[-deriv (D i) t 1, deriv (D i) t 0] ∉ black)
  /-- The unbounded region is white. -/
  outer : Bornology.IsBounded black

end Published.LinkDiagram
