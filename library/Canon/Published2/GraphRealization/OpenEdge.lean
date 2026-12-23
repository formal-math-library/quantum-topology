import Canon.Published2.GraphRealization.Space

/-!
# Open edges of a graph

An edge of a graph without its two ends is an open subset of the geometric realization, an open
interval.

## Main definitions

* `Published2.Graph.Realization.openEdge Γ e`: the open edge.
-/

namespace Published2.Graph.Realization

variable {V L : Type*}

/-- The **open edge** of an edge `e` of a graph `Γ`: the points of the geometric realization of `Γ`
that lie on the edge between its two ends.

See more: standard textbooks
Convention: the edge is given with a direction, and the reverse edge has the same open edge. -/
def openEdge (Γ : LinkGraph V L) (e : L) : Set (Realization Γ) :=
  edgePoint Γ e '' Set.Ioo 0 1

end Published2.Graph.Realization
