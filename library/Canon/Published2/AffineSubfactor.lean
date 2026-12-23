import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The principal graphs of the affine subfactor of index five

The affine maps `x ↦ a x + b` of `ℤ/5` form a group with twenty elements. This group and its
subgroup `ℤ/4` of the maps that fix `0`, acting on a factor, give a subfactor of index `5`.

## Main definitions

* `Published2.AffineSubfactor.principalGraph`: its principal graph.
* `Published2.AffineSubfactor.pair`: the pair of its principal graphs with the dual data.
-/

namespace Published2.AffineSubfactor

open Published2.PointedGraph

/-- The principal graph of the subfactor `ℤ/4 ⊂ ℤ/5 ⋊ ℤ/4` of index `5`. It has nine vertices. Four
arms `2 — 1 — 0`, `2 — 3 — 6`, `2 — 4 — 7` and `2 — 5 — 8` of length two meet at the vertex `2`, and
the end `0` of the first arm is the base vertex.

See more: amp-classification-subfactors-index p.75
See more: jones-morrison-snyder-index-5 p.37 -/
def principalGraph : PointedGraph (Fin 9) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 9 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (2, 4), (2, 5), (3, 6), (4, 7), (5, 8)]) 0

/-- The depths of the vertices. -/
private theorem isLevel : IsLevel principalGraph ![0, 1, 2, 3, 3, 3, 4, 4, 4] :=
  ⟨rfl, by decide, by decide⟩

/-- The pair of principal graphs of the subfactor `ℤ/4 ⊂ ℤ/5 ⋊ ℤ/4` with its dual data. Both graphs
are the same. The ends `7` and `8` of a graph are dual to each other, since they stand for an
automorphism of order four and its inverse, and the other even vertices are self-dual. Odd vertices
are dual to the vertices of the same label in the other graph.

See more: amp-classification-subfactors-index p.75
See more: jones-morrison-snyder-index-5 p.37 -/
def pair : PrincipalGraphPair (Fin 9) (Fin 9) where
  principal := principalGraph
  dualPrincipal := principalGraph
  isConnected_principal := isLevel.isConnected
  isConnected_dualPrincipal := isLevel.isConnected
  depth_ne_principal _ _ := isLevel.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel.depth_ne
  dual := Sum.elim ![.inl 0, .inr 1, .inl 2, .inr 3, .inr 4, .inr 5, .inl 6, .inl 8, .inl 7]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inl 4, .inl 5, .inr 6, .inr 8, .inr 7]
  dual_dual := by decide
  depth_dual := by
    have key (y : Fin 9 ⊕ Fin 9) : Sum.elim (depth principalGraph) (depth principalGraph) y =
        (Sum.elim ![0, 1, 2, 3, 3, 3, 4, 4, 4] ![0, 1, 2, 3, 3, 3, 4, 4, 4] y : ℕ) :=
      y.rec isLevel.depth_eq isLevel.depth_eq
    simp only [key, Nat.cast_inj]
    decide
  isLeft_dual_inl v := by
    rw [isLevel.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel.mem_evenVertices]
    revert w
    decide

end Published2.AffineSubfactor
