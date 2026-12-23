/-
Paths transverse to an ideal triangulation.
-/
import Canon.Published2.IdealTriangulation.Cells
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.UnitInterval

/-!
# Paths transverse to an ideal triangulation

Transversality is meant topologically here: a path need not be smooth, but it must pass from one
side of an edge to the other whenever it meets the edge.

Two triangles lie along an edge, or one triangle lies along it with two of its sides, unless the
edge is on the boundary of the surface.  So a point of an edge is glued from two points of
triangles, one for each side of the edge.

## Main definitions

* `Published2.IdealTriangulation.CrossesAt T γ t`: the path `γ` crosses an edge at the time `t`.
* `Published2.IdealTriangulation.IsTransverse T γ`: the path `γ` is transverse to `T`.
-/

open Filter Set Surface Topology

namespace Published2.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S P F E)

/-- The path `γ` **crosses** an edge of the ideal triangulation `T` at the time `t`: the point `γ t`
lies on an open edge, and the path passes there from one side of the edge to the other.  That is,
just before `t` the path runs inside a triangle `p.1` and tends in it to a point `p.2`, just after
`t` it runs inside a triangle `q.1` and comes in it from a point `q.2`, and these two points, which
are glued to `γ t`, are different points of triangles.

See more: bonahon-wong-quantum-traces p.5
Convention: a path does not cross an edge at its first and at its last point. -/
def CrossesAt (γ : C(unitInterval, S)) (t : unitInterval) : Prop :=
  t ∈ Ioo 0 1 ∧ (∃ e, γ t ∈ openEdge T e) ∧ ∃ p q : F × stdSimplex ℝ (Fin 3), p ≠ q ∧
    Tendsto γ (𝓝[<] t) (map (T.faceMap p.1) (𝓝[{x | ∀ i, 0 < x i}] p.2)) ∧
    Tendsto γ (𝓝[>] t) (map (T.faceMap q.1) (𝓝[{x | ∀ i, 0 < x i}] q.2))

/-- The path `γ` is **transverse** to the ideal triangulation `T`: it meets the open edges only
finitely often, and each time it crosses the edge from one side to the other.

See more: bonahon-wong-quantum-traces p.5
See more: fomin-shapiro-thurston-triangulated-surfaces p.29
Convention: paths are continuous and transversality is topological; a path may start, end or pass at marked points, where nothing is asked of it. -/
def IsTransverse (γ : C(unitInterval, S)) : Prop :=
  {t | ∃ e, γ t ∈ openEdge T e}.Finite ∧ ∀ t e, γ t ∈ openEdge T e → CrossesAt T γ t

end Published2.IdealTriangulation
