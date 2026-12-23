/-
The bipartite double cover of a multigraph.
-/
import Mathlib.Combinatorics.Graph.Basic

/-!
# The bipartite double cover of a multigraph

Two copies of the vertices of a graph are joined crosswise: each edge gives two edges, which lead
from either copy of one end to the other copy of the other end.

## Main definitions

* `Published3.bipartiteDoubleCover G`: the bipartite double cover of the multigraph `G`.
-/

namespace Published3

open Graph

variable {α β : Type*} [LinearOrder α]

/-- The **bipartite double cover** of the multigraph `G`, its Kronecker product with the graph of
one edge.  Each vertex `x` gives the two vertices `(x, false)` and `(x, true)`, and each edge `e`
from `x` to `y` gives an edge that joins `(x, false)` to `(y, true)` and one that joins `(x, true)`
to `(y, false)`.  A loop at `x` gives two parallel edges between `(x, false)` and `(x, true)`.

See more: standard notion (Wikipedia, Bipartite double cover (after Brualdi, Harary, Miller, 1980))
Convention: the order on the vertices only names the two edges over `e`: the edge `(e, b)` has the copy `b` of the smaller end of `e`. -/
def bipartiteDoubleCover (G : Graph α β) : Graph (α × Bool) (β × Bool) where
  vertexSet := {p | p.1 ∈ V(G)}
  IsLink e p q := ∃ x y, x ≤ y ∧ G.IsLink e.1 x y ∧ s(p, q) = s((x, e.2), (y, !e.2))
  isLink_symm e _ := ⟨fun p q ⟨x, y, hxy, h, hpq⟩ => ⟨x, y, hxy, h, Sym2.eq_swap.trans hpq⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e p q v w ⟨x, y, hxy, h, hpq⟩ ⟨x', y', hxy', h', hvw⟩
    have hx : x = x' ∧ y = y' := by
      rcases h.eq_and_eq_or_eq_and_eq h' with hx | ⟨rfl, rfl⟩
      exacts [hx, ⟨le_antisymm hxy hxy', le_antisymm hxy' hxy⟩]
    rw [hx.1, hx.2, ← hvw, Sym2.eq_iff] at hpq
    exact hpq.imp And.left And.left
  left_mem_of_isLink := by
    rintro e p q ⟨x, y, -, h, hpq⟩
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h.left_mem, h.right_mem]

end Published3
