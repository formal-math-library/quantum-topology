/-
Tests for the pair of principal graphs of `A₄ < A₅`.
-/
import Canon.Lemmas.Links2.PrincipalGraph.IntegralDimensions
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.AlternatingFive.Pair
import Canon.Published2.PrincipalGraphPair.Perron

/-!
# Tests for the pair of principal graphs of `A₄ < A₅`

The pair satisfies the associativity constraint. The edges of the principal graph are the
multiplicities that the character tables of `A₅` and `A₄` give, those of the dual principal graph
come from the eigenvalues of a `3`-cycle. The dimensions are those of the representations, times the
square root of five at the odd vertices.
-/

namespace Published2.AlternatingFive.PairSanity

open Published2.PointedGraph Published2.PrincipalGraphPair

/-- Property. The pair satisfies the associativity constraint. -/
theorem isAssociative_pair : pair.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- Property. The pair of the dual subfactor satisfies it as well. -/
theorem isAssociative_swap_pair : pair.swap.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- The characters at the vertices of the principal graph: the value at `1`, the value at a product
of two transpositions, and the sum of the values at a `3`-cycle and its inverse. -/
def character : Fin 9 → ℤ × ℤ × ℤ :=
  ![(1, 1, 2), (1, 1, 2), (4, 0, 2), (3, -1, 0), (3, -1, 0), (3, -1, 0), (5, 1, -2), (1, 1, -1),
    (1, 1, -1)]

/-- Link. The number of edges between a representation of `A₅` and one of `A₄` is the inner product
of their characters on `A₄`, which consists of `1`, three products of two transpositions and eight
`3`-cycles. -/
theorem adj_principal (v w : Fin 9) (hv : v ∈ [0, 2, 4, 5, 6]) (hw : w ∈ [1, 3, 7, 8]) :
    12 * (pair.principal.adj v w : ℤ) = (character v).1 * (character w).1 +
      3 * ((character v).2.1 * (character w).2.1) +
      2 * ((character v).2.2 * (character w).2.2) := by
  revert v w
  decide

/-- The exponents `k` of the eigenvalues `exp (2πik/3)` of a `3`-cycle in the representations at the
vertices of the dual principal graph. -/
def exponents : Fin 11 → List (Fin 3) :=
  ![[0], [0], [0], [0, 1, 2], [0, 1, 2], [1], [2], [1], [2], [1], [2]]

/-- Link. A representation of `A₃` is joined to the representations of `A₄` that contain it. -/
theorem adj_dualPrincipal (v w : Fin 11) (hv : v ∈ [2, 5, 6]) (hw : w ∈ [1, 3, 7, 8]) :
    pair.dualPrincipal.adj v w = if exponents v ⊆ exponents w then 1 else 0 := by
  revert v w
  decide

/-- Link. Duality inverts the eigenvalues of a `3`-cycle in the representations of `A₄`. -/
theorem exponents_dual (v : Fin 11) (hv : v ∈ [0, 4, 9, 10]) :
    ∃ w, pair.dual (.inr v) = .inr w ∧ (exponents w).Perm ((exponents v).map fun k => -k) := by
  revert v
  decide

/-- Value. The dimensions of the vertices of the principal graph. -/
theorem upperWeight_pair :
    pair.perronFourGraphs.upperWeight = ![1, √5, 4, 3 * √5, 3, 3, 5, √5, √5] := by
  refine (perronVector_eq_of_integral (G := pair.principal) pair.isConnected_principal (N := 5)
    (n := ![1, 1, 4, 3, 3, 3, 5, 1, 1]) (odd := fun v => decide (v ∈ [1, 3, 7, 8])) (by decide)
    (by decide) rfl rfl (by decide) (by decide)).trans ?_
  ext v
  fin_cases v <;> simp

/-- Value. The dimensions of the vertices of the dual principal graph. -/
theorem lowerWeight_pair :
    pair.perronFourGraphs.lowerWeight = ![1, √5, 4, 3 * √5, 3, 4, 4, √5, √5, 1, 1] := by
  refine (perronVector_eq_of_integral (G := pair.dualPrincipal) pair.isConnected_dualPrincipal
    (N := 5) (n := ![1, 1, 4, 3, 3, 4, 4, 1, 1, 1, 1])
    (odd := fun v => decide (v ∈ [1, 3, 7, 8])) (by decide) (by decide) rfl rfl (by decide)
    (by decide)).trans ?_
  ext v
  fin_cases v <;> simp

end Published2.AlternatingFive.PairSanity
