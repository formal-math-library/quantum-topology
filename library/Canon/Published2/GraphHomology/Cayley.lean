import Canon.Published2.Graph.Cayley
import Canon.Published2.GraphHomology.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Chains of the Cayley graph

## Main definitions

* `Published2.GraphHomology.cayleyChain ν g w`: the chain of the Cayley graph that the element `w`
  of the free group traces from the vertex `g`.
-/

noncomputable section

namespace Published2.GraphHomology

variable {ι G : Type*} [Group G]

open Classical in
/-- The chain of the Cayley graph relative to the elements `ν a` that the element `w` of the free
group on the indices `a` traces from the vertex `g`: the sum of the oriented edges of the edge path
that starts at `g` and reads the reduced word of `w`.

See more: wilkes-profinite-rigidity-seifert p.11
Convention: any other word for `w` gives the same chain, as an edge that is run to and fro counts zero. -/
def cayleyChain (ν : ι → G) (g : G) (w : FreeGroup ι) : chains ℤ (Graph.cayley ν) :=
  pathChain ℤ (Graph.cayley ν) (Graph.cayleyPath ν g w.toWord)

end Published2.GraphHomology
