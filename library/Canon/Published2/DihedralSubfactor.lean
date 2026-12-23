import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The principal graphs of the dihedral subfactor of index five

The dihedral group `D₁₀` with ten elements and its subgroup `ℤ/2`, acting on a factor, give a
subfactor of index `5`.

## Main definitions

* `Published2.DihedralSubfactor.principalGraph`: its principal graph.
* `Published2.DihedralSubfactor.graphPair`: the pair of its principal graphs with the dual data.
* `Published2.DihedralSubfactor.fourGraphs`: the four graphs with the dimensions of the vertices.
-/

namespace Published2.DihedralSubfactor

open Published2.PointedGraph

/-- The principal graph of the subfactor `ℤ/2 ⊂ D₁₀` of index `5`. It has six vertices. The base
vertex `0` is joined to `1`, from there an edge leads to each of the vertices `2` and `3`, both are
joined to `4`, and `4` is joined to `5`.

See more: amp-classification-subfactors-index p.75
See more: jones-morrison-snyder-index-5 p.37 -/
def principalGraph : PointedGraph (Fin 6) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 6 =>
    (v, w) ∈ [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5)]) 0

private theorem isLevel : IsLevel principalGraph ![0, 1, 2, 2, 3, 4] :=
  ⟨rfl, by decide, by decide⟩

/-- The principal graph is connected. -/
theorem isConnected_principalGraph : principalGraph.IsConnected :=
  isLevel.isConnected

/-- The pair of principal graphs of the subfactor `ℤ/2 ⊂ D₁₀` with its dual data. Both graphs are
the same, all even vertices are self-dual, and the odd vertices `1` and `4` of one graph are dual to
`1` and `4` of the other.

See more: amp-classification-subfactors-index p.75
See more: jones-morrison-snyder-index-5 p.37 -/
def graphPair : PrincipalGraphPair (Fin 6) (Fin 6) where
  principal := principalGraph
  dualPrincipal := principalGraph
  isConnected_principal := isConnected_principalGraph
  isConnected_dualPrincipal := isConnected_principalGraph
  depth_ne_principal _ _ := isLevel.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel.depth_ne
  dual := Sum.elim ![.inl 0, .inr 1, .inl 2, .inl 3, .inr 4, .inl 5]
    ![.inr 0, .inl 1, .inr 2, .inr 3, .inl 4, .inr 5]
  dual_dual := by decide
  depth_dual x := by
    have key : ∀ y, Sum.elim (depth principalGraph) (depth principalGraph) y =
        (Sum.elim ![0, 1, 2, 2, 3, 4] ![0, 1, 2, 2, 3, 4] y : ℕ) :=
      Sum.rec isLevel.depth_eq isLevel.depth_eq
    rw [key, key]
    congr 1
    revert x
    decide
  isLeft_dual_inl v := by
    rw [isLevel.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel.mem_evenVertices]
    revert w
    decide

/-- The four graphs of the subfactor `ℤ/2 ⊂ D₁₀` around a square, on which its biunitary connection
lives. The weight of a vertex is its dimension, the entry of the Perron–Frobenius vector.

See more: amp-classification-subfactors-index p.10
See more: jones-morrison-snyder-index-5 p.10 -/
noncomputable def fourGraphs : Paragroup.FourGraphs (Fin 6) (Fin 6) :=
  graphPair.fourGraphs (Sum.elim (perronVector principalGraph isConnected_principalGraph)
      (perronVector principalGraph isConnected_principalGraph))
    (Sum.rec (perronVector_pos isConnected_principalGraph)
      (perronVector_pos isConnected_principalGraph))

end Published2.DihedralSubfactor
