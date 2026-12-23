/-
Corner arcs of a triangulated surface.
-/
import Canon.Published2.TriangulatedPath.Route
import Canon.Surface.IdealTriangulation.Vertex
import Mathlib.Topology.Homotopy.Path

/-!
# Corner arcs

Let `v` be an ideal vertex on the boundary of a triangulated surface. One boundary edge leaves `v`
and one arrives at `v`. An arc that leads from the first to the second close to `v` is a corner arc.
On its way it crosses all edges that end at `v`, and it turns left around `v` in every face.

## Main definitions

* `Published2.TriangulatedPath.IsCornerArc T v γ`: the path `γ` is a corner arc at `v`.
-/

namespace Published2

namespace TriangulatedPath

/-- The path `γ` in the surface with the ideal triangulation `T` is a *corner arc* at the ideal
vertex `v`: it starts on the boundary edge that leaves `v`, goes around `v` counterclockwise,
turning left all the time, and ends on the boundary edge that arrives at `v`, up to a homotopy that
fixes its ends.

That is, `γ` is homotopic with fixed ends to a path with a route
(`Published2.TriangulatedPath.HasRoute`) that starts on a boundary edge and ends on a boundary edge,
and each step of which leads from the side `a` of a face to its side `a + 2` around its vertex `a`,
which is `v`.

See more: le-yu-quantum-traces-sl p.76 ; karuo-korinman-semi-weight p.7 ; korinman-unicity-reduced-stated p.4
Convention: the arc is oriented counterclockwise about `v` and is taken up to homotopy with fixed ends, so it need not be embedded; the boundary edges are oriented with the surface on their left. -/
def IsCornerArc {S : Type*} [TopologicalSpace S] {F E : Type*}
    (T : Surface.IdealTriangulation S F E) (v : T.Vertex) {x y : S} (γ : Path x y) : Prop :=
  ∃ (γ' : Path x y) (l : List (F × Fin 3 × Fin 3)) (h : l ≠ []), γ.Homotopic γ' ∧ HasRoute T γ' l ∧
    T.IsBoundaryEdge (T.side (l.head h).1 (l.head h).2.1) ∧
    T.IsBoundaryEdge (T.side (l.getLast h).1 (l.getLast h).2.2) ∧
    ∀ s ∈ l, T.vertex s.1 s.2.1 = v ∧ s.2.2 = s.2.1 + 2

end TriangulatedPath

end Published2
