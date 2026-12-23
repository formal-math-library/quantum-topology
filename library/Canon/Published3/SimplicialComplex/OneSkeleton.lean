import Canon.SimplicialComplex.SingularManifold
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The one-skeleton of a simplicial complex as a graph

The vertices and the edges of a simplicial complex form a graph. Edge paths of the complex are the
walks of this graph, and the vertices that an edge path can reach from a given one are those of one
component of the complex.

## Main definitions

* `Published3.SimplicialComplex.oneSkeleton K`: the graph of the vertices and edges of `K`.
-/

namespace Published3.SimplicialComplex

variable {V : Type*}

/-- The **one-skeleton** of a simplicial complex as a graph: its vertices are those of the complex,
and two different vertices are adjacent when they lie in a common simplex.

See more: standard notion (Friedl, Algebraic topology I - VI, §61.1, Example (3) after the definition of
subcomplex)
Convention: a simplicial complex is Mathlib's `PreAbstractSimplicialComplex`: its simplices are finite subsets of `V`, and its vertices need not be all of `V`. -/
def oneSkeleton (K : PreAbstractSimplicialComplex V) : SimpleGraph K.vertices where
  Adj v w := v ≠ w ∧ ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hs => ⟨hs.1, hs.2.2, hs.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Published3.SimplicialComplex
