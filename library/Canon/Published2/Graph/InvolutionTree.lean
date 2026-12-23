import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.CoprodI

/-!
# The Cayley graph of a free product of groups of order two

* `Published2.Graph.involutionTree ι`: the regular tree with one edge at each vertex for each
  element of `ι`, as a Cayley graph.
-/

namespace Published2.Graph

/-- The Cayley graph of the free product of groups of order two, one for each `i` in `ι`, with
respect to the generators `s i` of its factors: an edge joins `g` and `g * s i`. It is a regular
tree, whose edges at each vertex are labelled by `ι`.

Original citation: Serre, Trees.
See more: Diekert and Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297
See more: fomin-zelevinsky-cluster-algebras-i p.4
Convention: as `s i` is an involution, Serre's edges from `g` to `g * s i` and back count as one edge. -/
def involutionTree (ι : Type*) :
    SimpleGraph (Monoid.CoprodI fun _ : ι => Multiplicative (ZMod 2)) :=
  .mulCayley (Set.range fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))

end Published2.Graph
