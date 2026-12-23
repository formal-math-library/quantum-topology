/-
The geometric realization of a graph.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Mathlib.Topology.UnitInterval

/-!
# The geometric realization of a graph

A graph whose edges carry two directions each, exchanged by the reversal, is realized as a space:
one interval for every edge, glued at its ends to the vertices.

## Main definitions

* `Published2.Graph.Realization Γ`: the space.
* `Published2.Graph.Realization.vertex Γ v`: the point of a vertex.
* `Published2.Graph.Realization.edgePoint Γ e t`: the point of an oriented edge at the time `t`.
-/

open unitInterval

namespace Published2.Graph

variable {V L : Type*}

/-- The identifications of the geometric realization of a graph, on the disjoint union of the
vertices and of one interval for every oriented edge: an edge starts at its source, and it is run
backwards by its reverse. -/
def RealizationGlue (Γ : LinkGraph V L) (x y : V ⊕ Σ _ : L, I) : Prop :=
  (∃ e, x = .inr ⟨e, 0⟩ ∧ y = .inl (Γ.source e)) ∨
    ∃ e t, x = .inr ⟨e, t⟩ ∧ y = .inr ⟨Γ.reverse e, σ t⟩

/-- The **geometric realization** of a graph: the space glued from one point for every vertex and
one interval `[0, 1]` for every oriented edge.  The ends `0` and `1` of an edge are its source and
its target, and the point at the time `t` of an edge is the point at the time `1 - t` of the reverse
edge.

See more: standard textbooks
See more: loday-vallette-algebraic-operads p.506
Convention: an edge is one interval, where the second source joins two half-edges in the middle, and there are none of its free half-edges; loops, multiple edges, vertices without edges and infinite graphs are allowed; the topology is the quotient topology, with the vertices discrete. -/
def Realization (Γ : LinkGraph V L) : Type _ := Quot (RealizationGlue Γ)

instance (Γ : LinkGraph V L) : TopologicalSpace (Realization Γ) :=
  letI : TopologicalSpace V := ⊥
  inferInstanceAs (TopologicalSpace (Quot (RealizationGlue Γ)))

namespace Realization

/-- The point of the geometric realization of a graph at the vertex `v`. -/
def vertex (Γ : LinkGraph V L) (v : V) : Realization Γ := Quot.mk _ (.inl v)

/-- The point of the geometric realization of a graph at the time `t` on the oriented edge `e`. -/
def edgePoint (Γ : LinkGraph V L) (e : L) (t : I) : Realization Γ := Quot.mk _ (.inr ⟨e, t⟩)

end Realization

end Published2.Graph
