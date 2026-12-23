/-
Planar graphs in a disc.
-/
import Canon.PL.Map
import Canon.Published3.Topology.SimplePath
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.List.Triplewise

/-!
# Planar graphs in a disc

The coloured graphs of string nets are evaluated in discs.  A graph in a disc has vertices in the
interior, and edges that join these vertices or end on the boundary, the legs.  The value of the
graph depends on the counterclockwise orders of the edges at the vertices and of the legs on the
boundary.

## Main definitions

* `Published3.DiscGraph V E`: the graphs in the unit disc with interior vertices `V` and edges `E`.
* `Published3.DiscGraph.IsEdgeOrder Γ v l`: the list `l` is that of the edges at the vertex `v`,
  taken counterclockwise.
* `Published3.DiscGraph.IsLegOrder Γ l`: the list `l` is that of the legs, taken counterclockwise.
-/

open Filter Topology
open scoped Manifold unitInterval

namespace Published3

/-- The edge of an oriented edge `a`, as a path in the direction of the orientation: `(e, true)` is
the edge `e` with the orientation of its parameter, and `(e, false)` has the opposite one. -/
def orientedPath {E X : Type*} [TopologicalSpace X] (edge : E → C(I, X)) (a : E × Bool) (t : I) :
    X :=
  edge a.1 (if a.2 then t else σ t)

/-- A **planar graph in a disc**, with interior vertices `V` and edges `E`: a finite graph embedded
in the closed unit disc of `ℂ`.

An edge is an arc or a loop, and away from its ends it meets neither the vertices nor another edge.
The graph may have one-valent vertices on the boundary of the disc, which are not counted in `V`,
but it has no other points there.

See more: kirillov-string-net-turaev-viro p.3
Convention: the surface is a disc, the closed unit disc of ℂ; as everywhere in the source, edges are piecewise linear; a circle has a vertex on it. -/
structure DiscGraph (V E : Type*) [Finite V] [Finite E] where
  /-- The interior vertices. -/
  vertex : V → ℂ
  /-- The edges, each with one of its two orientations. -/
  edge : E → C(I, ℂ)
  /-- Different interior vertices are different points. -/
  vertex_injective : Function.Injective vertex
  /-- They lie in the interior of the disc. -/
  norm_vertex_lt_one : ∀ v, ‖vertex v‖ < 1
  /-- The edges are piecewise linear. -/
  isPLMap_edge : ∀ e, PL.IsPLMap 𝓘(ℝ, ℂ) (edge e)
  /-- The edges are arcs and loops. -/
  isSimplePath_edge : ∀ e, IsSimplePath (edge e)
  /-- Away from its ends an edge lies in the interior of the disc. -/
  norm_edge_lt_one : ∀ e t, t ≠ 0 → t ≠ 1 → ‖edge e t‖ < 1
  /-- Away from its ends an edge contains no vertex. -/
  edge_ne_vertex : ∀ e t, t ≠ 0 → t ≠ 1 → ∀ v, edge e t ≠ vertex v
  /-- Away from its ends an edge meets no other edge. -/
  edge_ne_edge : ∀ e t, t ≠ 0 → t ≠ 1 → ∀ e', e' ≠ e → ∀ s, edge e t ≠ edge e' s
  /-- An edge ends at an interior vertex, or at a point of the boundary at which no edge ends
  besides. -/
  edge_end : ∀ a, (∃ v, orientedPath edge a 1 = vertex v) ∨ ‖orientedPath edge a 1‖ = 1 ∧
    ∀ b, orientedPath edge b 1 = orientedPath edge a 1 → b = a

namespace DiscGraph

variable {V E : Type*} [Finite V] [Finite E]

/-- The list `l` consists of the edges of the graph `Γ` incident to the interior vertex `v`, taken
in
**counterclockwise order** and with outward orientation.  Both ends of a loop at `v` are counted.

Near `v` the edges are straight, so for small `t` the points with the parameter `t` on them lie in
their directions from `v`; these follow each other counterclockwise within one turn.

See more: kirillov-string-net-turaev-viro p.4
Convention: `(e, true)` is the edge `e` with the orientation of its parameter, `(e, false)` has the opposite one; the list may start with any of the edges. -/
def IsEdgeOrder (Γ : DiscGraph V E) (v : V) (l : List (E × Bool)) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l ↔ orientedPath Γ.edge a 0 = Γ.vertex v) ∧ ∀ᶠ t in 𝓝[>] (0 : I),
    (l.map fun a => ((orientedPath Γ.edge a t - Γ.vertex v).arg : Real.Angle)).Triplewise sbtw

/-- The list `l` consists of the **legs** of the graph `Γ`, the edges that meet the boundary of the
disc, taken in counterclockwise order and with outgoing orientation.  An edge with both ends on the
boundary is counted twice.

See more: kirillov-string-net-turaev-viro p.5
Convention: oriented edges as for `IsEdgeOrder`; the list may start with any of the legs. -/
def IsLegOrder (Γ : DiscGraph V E) (l : List (E × Bool)) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l ↔ ‖orientedPath Γ.edge a 1‖ = 1) ∧
    (l.map fun a => ((orientedPath Γ.edge a 1).arg : Real.Angle)).Triplewise sbtw

end DiscGraph

end Published3
