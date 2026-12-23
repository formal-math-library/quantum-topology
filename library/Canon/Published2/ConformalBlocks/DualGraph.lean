/-
Trivalent graphs dual to a family of discs.
-/
import Canon.Manifold3.TrivalentGraph

/-!
# Trivalent graphs dual to a family of discs

A pants decomposition of the boundary surface of a handlebody whose curves bound discs in the
handlebody is encoded by a trivalent graph in the handlebody that is dual to these discs: the
edges of the graph correspond to the discs, and every edge passes once through its own disc and
through no other.

## Main definitions

* `Published2.ConformalBlocks.IsDualGraph ends vert edge D`: the trivalent graph with vertices
  `vert v`, edges `edge e` and incidences `ends` is dual to the discs `D e`.
-/

namespace Published2.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] {V E : Type*}

/-- The points `vert v` and the sets `edge e` are the vertices and the edges of a trivalent graph
embedded in `X`, with the incidences `ends`, and this graph is *dual* to the family of discs `D`,
which has one disc `D e` for every edge `e`: the disc `D e` meets the edge `edge e` in exactly one
point and meets no other edge.

See more: standard textbooks
See more: korinman-stated-skein-survey p.40
Convention: `X` is the handlebody, given with or without its boundary surface, or any space; the discs enter through their points only and may be any subsets; that they are properly embedded discs bounded by given curves, and that the handlebody retracts onto the graph, are conditions of their own. -/
def IsDualGraph (ends : V → Fin 3 → E) (vert : V → X) (edge D : E → Set X) : Prop :=
  Manifold3.IsTrivalentGraph ends vert edge ∧
    (∀ e, ∃! x, x ∈ D e ∩ edge e) ∧ ∀ e e', e' ≠ e → Disjoint (D e) (edge e')

end Published2.ConformalBlocks
