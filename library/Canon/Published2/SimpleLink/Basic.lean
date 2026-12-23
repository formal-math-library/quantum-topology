/-
The links of the points of a simple polyhedron.
-/
import Canon.Published2.PureComplex
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homeomorph.Defs

/-!
# The links of the points of a simple polyhedron

A polyhedron of dimension two is simple when the link of every point is one of three graphs: a
circle, a circle with a diameter, or the edges of a tetrahedron.  The points with a link of the
second kind make up the triple lines; in a triangulation of the polyhedron these consist of edges
that lie in three triangles.

## Main definitions

* `Published2.SimpleLink.circleWithDiameter`, `Published2.SimpleLink.tetrahedralGraph`: two graphs.
* `Published2.SimpleLink.IsSimpleLink X`: the space `X` is the link of a point of a simple
  polyhedron.
* `Published2.SimpleLink.IsTripleEdge K e`: the edge `e` of the complex `K` lies in three triangles.
-/

namespace Published2.SimpleLink

/-- The circle with a diameter: the unit circle of the complex plane with the segment from `-1` to
`1`.

See more: cmmn-complexity-non-orientable p.3 -/
def circleWithDiameter : Set ℂ :=
  Metric.sphere 0 1 ∪ segment ℝ (-1) 1

/-- The complete graph with four vertices as a space: the union of the edges of a tetrahedron,
whose points have at most two nonzero barycentric coordinates.

See more: cmmn-complexity-non-orientable p.3 -/
def tetrahedralGraph : Set (Fin 4 → ℝ) :=
  {x ∈ stdSimplex ℝ (Fin 4) | ∃ i j, ∀ k, k ≠ i → k ≠ j → x k = 0}

/-- The space `X` is homeomorphic to a circle, to a circle with a diameter or to the complete graph
with four vertices.  These are the links of the points of a simple polyhedron, and those with the
third link are its true vertices.

See more: cmmn-complexity-non-orientable p.3 -/
def IsSimpleLink (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ Circle) ∨ Nonempty (X ≃ₜ circleWithDiameter) ∨ Nonempty (X ≃ₜ tetrahedralGraph)

/-- The edge `e` of the 2-dimensional simplicial complex `K` lies in exactly three triangles.  In a
triangulated simple polyhedron these edges make up the triple lines.

See more: standard textbooks -/
def IsTripleEdge {V : Type*} (K : PreAbstractSimplicialComplex V) (e : Finset V) : Prop :=
  e ∈ PureComplex.ridges K 2 ∧ {t ∈ PureComplex.facets K 2 | e ⊆ t}.ncard = 3

end Published2.SimpleLink
