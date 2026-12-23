import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Mathlib.Data.Set.Card

/-!
# Graphs that are at least trivalent

A vertex of valence one or two can be removed from a graph without changing its homotopy type. When
the graph is the spine of a surface with marked points, only the marked vertices have to stay.

## Main definition

* `Published2.Graph.IsAtLeastTrivalent Γ P`: the vertices of the graph `Γ` that are not in `P` are at
  least trivalent.
-/

namespace Published2.Graph

variable {V L : Type*}

/-- The graph `Γ` with the marked vertices `P` is **at least trivalent** if every vertex that is not
marked has the valence three or more.

See more: standard notion (M. Bestvina and M. Handel, Train-tracks for surface homeomorphisms, Topology 34 (1995))
See more: loday-vallette-algebraic-operads p.506
Convention: the valence of a vertex is the number of oriented edges that start there, so that a loop counts twice; a vertex without edges has to be marked; the source has no marked vertices, which is `P = ∅`. -/
def IsAtLeastTrivalent (Γ : LinkGraph V L) (P : Set V) : Prop :=
  ∀ x ∉ P, 3 ≤ {e | Γ.source e = x}.encard

end Published2.Graph
