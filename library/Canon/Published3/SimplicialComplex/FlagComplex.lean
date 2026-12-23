import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The flag complex of a graph

A graph is the one-skeleton of many simplicial complexes. The largest of them is its flag complex,
or clique complex, which is filled in wherever the edges allow it. The flag complex of the Cayley
graph of a Garside group for the simple elements is Bestvina's normal form complex.

## Main definitions

* `Published3.SimplicialComplex.flagComplex Γ`: the flag complex of the graph `Γ`.
-/

namespace Published3.SimplicialComplex

/-- The **flag complex** (or clique complex) of a graph `Γ`: the simplicial complex with the
vertices of `Γ` in which a nonempty finite set of vertices is a simplex when any two of its members
are adjacent.

See more: standard textbooks -/
def flagComplex {V : Type*} (Γ : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ Γ.IsClique s}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.subset (Finset.coe_subset.2 hts)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

end Published3.SimplicialComplex
