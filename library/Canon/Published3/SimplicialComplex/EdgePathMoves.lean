/-
Elementary homotopies of edge paths.
-/
import Canon.Published2.SimplicialPath
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Elementary homotopies of edge paths

Two edge paths in a simplicial complex are homotopic when a series of elementary moves leads from
one to the other.  Here the moves are counted.

## Main definition

* `Published3.SimplicialComplex.MovesWithin K n p p'`: at most `n` moves lead from `p` to `p'`.
-/

namespace Published3.SimplicialComplex

variable {V : Type*}

/-- The edge paths `p` and `p'` in the simplicial complex `K` are related by **at most `n`
elementary moves**, each of which may be taken in either direction.  They are equivalent, or
homotopic, if this holds for some `n`.

See more: standard notion (Lackenby, Topology and Groups, Definition III.23; Klee, The fundamental group of
balanced simplicial complexes and posets)
Convention: the usual definition asks for any finite series of moves; here their number is at most `n`. An edge path is given by its list of vertices, and the relation is formed for all lists of vertices. -/
def MovesWithin (K : AbstractSimplicialComplex V) (n : ℕ) (p p' : List V) : Prop :=
  (SimpleGraph.fromRel (Published2.SimplicialPath.ElementaryMove K)).edist p p' ≤ n

end Published3.SimplicialComplex
