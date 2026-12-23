import Canon.Published2.GraphMap.Basic

/-!
# Tight maps of graphs

## Main definitions

* `Published2.GraphMap.IsTight f`: the map `f` of graphs does not backtrack inside any edge.
-/

namespace Published2.GraphMap

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K}

/-- A map of graphs is tight if its restriction to each edge is either constant or an immersion:
the edge path over which an edge runs never turns back.

See more: Kapovich and Pfaff, A train track directed random walk on Out(F_r), arXiv:1409.8044,
Definition 2.3; Dowdall, Kapovich and Leininger, Dynamics on free-by-cyclic groups, arXiv:1301.7739
(after Bestvina and Handel, 1992) -/
def IsTight (f : GraphMap Γ Δ) : Prop :=
  ∀ e, Graph.IsReduced Δ (f.onEdge e)

end Published2.GraphMap
