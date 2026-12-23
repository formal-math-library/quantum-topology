/-
The pair of principal graphs of the subfactor of `S₄ < S₅`.
-/
import Canon.PrincipalGraph.Pointed
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The pair of principal graphs of `S₄ < S₅`

The symmetric group on five letters and the stabiliser of one letter give a subfactor of index five.

## Main definitions

* `Published2.SymmetricFive.pair`: the two principal graphs of this subfactor with their duality.
-/

open Published2.PointedGraph

namespace Published2.SymmetricFive

/-- The graph of the restriction of representations from `S₅` to `S₄`. The even vertices `0`, `2`,
`4`, `5`, `8`, `9`, `11` are the irreducible representations of `S₅`, the odd vertices `1`, `3`,
`6`, `7`, `10` are those of `S₄`. -/
def principalGraph : PointedGraph (Fin 12) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 12 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 8), (7, 9), (9, 10),
      (10, 11)]) 0

/-- The graph of the bimodules over the crossed product with `S₄`. The odd vertices `1`, `3`, `6`,
`7`, `11` are the irreducible representations of `S₄`. Each of them has one end of its own, `0`,
`5`, `10`, `9`, `12`; the remaining even vertices `2`, `4`, `8` are the irreducible representations
of `S₃`, and they are joined to the representations of `S₄` that contain them. -/
def dualPrincipalGraph : PointedGraph (Fin 13) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 13 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (7, 8), (7, 9), (6, 10), (8, 11),
      (11, 12)]) 0

/-- The depths of the vertices of the first graph. -/
private theorem isLevel_principalGraph :
    IsLevel principalGraph ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8] :=
  ⟨rfl, by decide, by decide⟩

/-- The depths of the vertices of the second graph. -/
private theorem isLevel_dualPrincipalGraph :
    IsLevel dualPrincipalGraph ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 7, 8] :=
  ⟨rfl, by decide, by decide⟩

/-- The **pair of principal graphs of `S₄ < S₅`**, with the duality of their vertices. All even
vertices are self-dual, and the two vertices of the same representation of `S₄` are dual to each
other.

See more: amp-classification-subfactors-index p.75
See more: amp-classification-subfactors-index p.66 -/
def pair : PrincipalGraphPair (Fin 12) (Fin 13) where
  principal := principalGraph
  dualPrincipal := dualPrincipalGraph
  isConnected_principal := isLevel_principalGraph.isConnected
  isConnected_dualPrincipal := isLevel_dualPrincipalGraph.isConnected
  depth_ne_principal _ _ := isLevel_principalGraph.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_dualPrincipalGraph.depth_ne
  dual := Sum.elim
    ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inl 5, .inr 6, .inr 7, .inl 8, .inl 9, .inr 11,
      .inl 11]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inl 6, .inl 7, .inr 8, .inr 9, .inr 10,
      .inl 10, .inr 12]
  dual_dual := by decide
  depth_dual := by
    have key (y : Fin 12 ⊕ Fin 13) : Sum.elim (depth principalGraph) (depth dualPrincipalGraph) y =
        (Sum.elim ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8] ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 7, 8] y :
          ℕ) :=
      y.rec isLevel_principalGraph.depth_eq isLevel_dualPrincipalGraph.depth_eq
    simp only [key, Nat.cast_inj]
    decide
  isLeft_dual_inl v := by
    rw [isLevel_principalGraph.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel_dualPrincipalGraph.mem_evenVertices]
    revert w
    decide

end Published2.SymmetricFive
