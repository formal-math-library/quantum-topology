import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Fin.Basic

/-!
# The Whitehead graph

## Main definitions

* `Published2.WhiteheadGraph.whiteheadGraph w`: the Whitehead graph of the cyclic words `w i`.
-/

namespace Published2.WhiteheadGraph

/-- The **Whitehead graph** of a family of cyclic words `w i` in the generators `α` of a free group
and their inverses.  The generators and their inverses are the vertices.  For each place of each
word, where a letter `x` is followed by a letter `y`, there is an edge between `x` and `y⁻¹`; the
last letter of a word is followed by the first one.

A letter is a pair `(a, b)`, with `b = true` for the generator `a` and `b = false` for its inverse.

Original citation: Whitehead, On equivalent sets of elements in a free group.
See more: Ascari, A fine property of Whitehead's algorithm, arXiv:2110.11936, Definition 3.3 (after
Whitehead, 1936)
Convention: a cyclic word is given by one of the lists of its letters; there is one edge for each place, so that edges may be multiple, and loops if a word is not cyclically reduced. -/
def whiteheadGraph {α ι : Type*} (w : ι → List (α × Bool)) :
    Graph (α × Bool) (Σ i, Fin (w i).length) where
  vertexSet := Set.univ
  IsLink e u v :=
    let y := (w e.1)[((e.2 : ℕ) + 1) % (w e.1).length]'(Nat.mod_lt _ e.2.pos)
    s(u, v) = s((w e.1)[e.2], (y.1, !y.2))
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h => Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ u v u' v' h h' := by
    have : u ∈ s(u', v') := (h.trans h'.symm) ▸ Sym2.mem_mk_left u v
    simpa using this
  edge_mem_iff_exists_isLink _ := ⟨fun _ => ⟨_, _, rfl⟩, fun _ => trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

end Published2.WhiteheadGraph
