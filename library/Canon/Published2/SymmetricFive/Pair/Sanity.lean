/-
Tests for the pair of principal graphs of `S₄ < S₅`.
-/
import Canon.Lemmas.Links2.PrincipalGraph.IntegralDimensions
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.PrincipalGraphPair.Perron
import Canon.Published2.SymmetricFive.Pair

/-!
# Tests for the pair of principal graphs of `S₄ < S₅`

The pair satisfies the associativity constraint. The principal graph is the graph of Young diagrams
with five and with four boxes, and the dual principal graph that of Young diagrams with four and
with three boxes, with one more end at every diagram with four boxes. The dimensions are those of
the representations, times the square root of five at the odd vertices.
-/

namespace Published2.SymmetricFive.PairSanity

open Published2.PointedGraph Published2.PrincipalGraphPair

/-- Property. The pair satisfies the associativity constraint. -/
theorem isAssociative_pair : pair.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- Property. The pair of the dual subfactor satisfies it as well. -/
theorem isAssociative_swap_pair : pair.swap.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- The rows of the Young diagrams of the representations at the vertices of the principal graph. -/
def rows : Fin 12 → List ℕ :=
  ![[5], [4], [4, 1], [3, 1], [3, 2], [3, 1, 1], [2, 2], [2, 1, 1], [2, 2, 1], [2, 1, 1, 1],
    [1, 1, 1, 1], [1, 1, 1, 1, 1]]

/-- The rows of the Young diagrams at the vertices of the dual principal graph. -/
def dualRows : Fin 13 → List ℕ :=
  ![[4], [4], [3], [3, 1], [2, 1], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1], [2, 1, 1], [2, 2],
    [1, 1, 1, 1], [1, 1, 1, 1]]

/-- Link. A representation of `S₅` is joined to the representations of `S₄` whose diagram arises by
removing a box. -/
theorem adj_principal (v w : Fin 12) (hv : (rows v).sum = 5) (hw : (rows w).sum = 4) :
    pair.principal.adj v w =
      if ∀ i : Fin 5, (rows w).getD i 0 ≤ (rows v).getD i 0 then 1 else 0 := by
  revert v w
  decide

/-- Link. The even vertices of the dual principal graph are joined to the odd ones whose diagram is
the same or arises by adding a box. -/
theorem adj_dualPrincipal (v w : Fin 13) (hv : v ∈ [0, 2, 4, 5, 8, 9, 10, 12])
    (hw : w ∈ [1, 3, 6, 7, 11]) : pair.dualPrincipal.adj v w =
      if ∀ i : Fin 5, (dualRows v).getD i 0 ≤ (dualRows w).getD i 0 then 1 else 0 := by
  revert v w
  decide

/-- Value. The dimensions of the vertices of the principal graph. -/
theorem upperWeight_pair : pair.perronFourGraphs.upperWeight =
    ![1, √5, 4, 3 * √5, 5, 6, 2 * √5, 3 * √5, 5, 4, √5, 1] := by
  refine (perronVector_eq_of_integral (G := pair.principal) pair.isConnected_principal (N := 5)
    (n := ![1, 1, 4, 3, 5, 6, 2, 3, 5, 4, 1, 1])
    (odd := fun v => decide (v ∈ [1, 3, 6, 7, 10])) (by decide) (by decide) rfl rfl (by decide)
    (by decide)).trans ?_
  ext v
  fin_cases v <;> simp

/-- Value. The dimensions of the vertices of the dual principal graph. -/
theorem lowerWeight_pair : pair.perronFourGraphs.lowerWeight =
    ![1, √5, 4, 3 * √5, 8, 3, 2 * √5, 3 * √5, 4, 3, 2, √5, 1] := by
  refine (perronVector_eq_of_integral (G := pair.dualPrincipal) pair.isConnected_dualPrincipal
    (N := 5) (n := ![1, 1, 4, 3, 8, 3, 2, 3, 4, 3, 2, 1, 1])
    (odd := fun v => decide (v ∈ [1, 3, 6, 7, 11])) (by decide) (by decide) rfl rfl (by decide)
    (by decide)).trans ?_
  ext v
  fin_cases v <;> simp

end Published2.SymmetricFive.PairSanity
