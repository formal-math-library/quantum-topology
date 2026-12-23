/-
The pair of principal graphs of the subfactor of `A₄ < A₅`.
-/
import Canon.PrincipalGraph.Pointed
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The pair of principal graphs of `A₄ < A₅`

The alternating group on five letters and the stabiliser of one letter give a subfactor of index
five.

## Main definitions

* `Published2.AlternatingFive.pair`: the two principal graphs of this subfactor with their duality.
-/

open Published2.PointedGraph

namespace Published2.AlternatingFive

/-- The graph of the restriction of representations from `A₅` to `A₄`. The even vertices `0`, `2`,
`4`, `5`, `6` are the irreducible representations of `A₅`, of the dimensions `1`, `4`, `3`, `3`,
`5`. The odd vertices `1`, `3`, `7`, `8` are those of `A₄`, of the dimensions `1`, `3`, `1`, `1`. -/
def principalGraph : PointedGraph (Fin 9) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 9 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (6, 7), (6, 8)]) 0

/-- The graph of the bimodules over the crossed product with `A₄`. The odd vertices `1`, `3`, `7`,
`8` are the irreducible representations of `A₄`. Each of them has one end of its own, `0`, `4`,
`9`, `10`; the remaining even vertices `2`, `5`, `6` are the irreducible representations of `A₃`,
and they are joined to the representations of `A₄` that contain them. -/
def dualPrincipalGraph : PointedGraph (Fin 11) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 11 => (v, w) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (5, 7), (6, 8), (7, 9), (8, 10)]) 0

/-- The depths of the vertices of the first graph. -/
private theorem isLevel_principalGraph : IsLevel principalGraph ![0, 1, 2, 3, 4, 4, 4, 5, 5] :=
  ⟨rfl, by decide, by decide⟩

/-- The depths of the vertices of the second graph. -/
private theorem isLevel_dualPrincipalGraph :
    IsLevel dualPrincipalGraph ![0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 6] :=
  ⟨rfl, by decide, by decide⟩

/-- The **pair of principal graphs of `A₄ < A₅`**, with the duality of their vertices. The vertices
of dual representations of `A₄` are dual to each other, so duality exchanges the two non-trivial
representations of dimension one. All representations of `A₅`, and the vertices that stand for
representations of `A₃`, are self-dual.

See more: amp-classification-subfactors-index p.73 -/
def pair : PrincipalGraphPair (Fin 9) (Fin 11) where
  principal := principalGraph
  dualPrincipal := dualPrincipalGraph
  isConnected_principal := isLevel_principalGraph.isConnected
  isConnected_dualPrincipal := isLevel_dualPrincipalGraph.isConnected
  depth_ne_principal _ _ := isLevel_principalGraph.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_dualPrincipalGraph.depth_ne
  dual := Sum.elim
    ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 7]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inr 6, .inl 8, .inl 7, .inr 10, .inr 9]
  dual_dual := by decide
  depth_dual := by
    have key (y : Fin 9 ⊕ Fin 11) : Sum.elim (depth principalGraph) (depth dualPrincipalGraph) y =
        (Sum.elim ![0, 1, 2, 3, 4, 4, 4, 5, 5] ![0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 6] y : ℕ) :=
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

end Published2.AlternatingFive
