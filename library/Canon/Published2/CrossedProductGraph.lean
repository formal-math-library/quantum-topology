/-
The dual principal graph of the crossed product of a factor by a finite group.
-/
import Canon.PrincipalGraph.Pointed

/-!
# The dual principal graph of a crossed product

Let a finite group `G` act on a factor `N` by outer automorphisms, and let `M = N ⋊ G`.  The dual
principal graph of `N ⊂ M` has one odd vertex, the `M`-`N` bimodule `M`, and its even vertices are
the irreducible representations of `G`.

## Main definition

* `Published2.CrossedProductGraph.dual d i₀`: this graph, for a group whose irreducible
  representations have the dimensions `d i`.
-/

namespace Published2.CrossedProductGraph

/-- The **dual principal graph of a crossed product** `N ⊂ N ⋊ G` by a finite group with the
irreducible representations `V i` of dimensions `d i`, where `V i₀` is the trivial one.  It has one
odd vertex `none` and an even vertex `some i` for every `i`, which is joined to `none` by `d i`
edges.  The base vertex is `some i₀`.

For the symmetric group on three letters, with `d = ![1, 1, 2]`, the odd vertex is joined to two
even vertices by one edge and to a third one by two edges.

See more: jones-morrison-snyder-index-5 p.8
Convention: the group enters by the dimensions of its irreducible representations; for other numbers `d i` this is the star with these multiplicities. -/
def dual {ι : Type*} (d : ι → ℕ) (i₀ : ι) : PointedGraph (Option ι) where
  adj
    | none, some i => d i
    | some i, none => d i
    | none, none => 0
    | some _, some _ => 0
  adj_comm v w := by cases v <;> cases w <;> rfl
  base := some i₀

end Published2.CrossedProductGraph
