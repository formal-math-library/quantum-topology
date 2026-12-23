/-
Tests for the pair of principal graphs of the 2221 subfactor.
-/
import Canon.Lemmas.Checks.PrincipalGraph.IzumiIndex
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.Izumi2221.Pair
import Canon.Published2.PrincipalGraphPair.Perron.Sanity

/-!
# Tests for the 2221 pair

The pair satisfies the associativity constraint and equals the pair of the dual subfactor. Its three
vertices of dimension one form a group of order three, in which duality is the inverse. The
dimensions satisfy the Perron–Frobenius condition on all four sides of the 4-partite graph, with the
square root of the index `(5 + √21) / 2` as the factor.
-/

namespace Published2.Izumi2221.PairSanity

open Published2.PrincipalGraphPair Published2.PointedGraph

/-- Property. The pair satisfies the associativity constraint. -/
theorem isAssociative_pair : pair.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- Property. The pair is the pair of the dual subfactor. -/
theorem swap_pair : pair.swap = pair := by
  have : pair.swap.dual = pair.dual := funext (by decide)
  rw [swap] at this ⊢
  congr

/-- Value. The three ends at even depth stand for the elements of the group of order three, and the
dual of an element is its inverse. -/
theorem dual_pair_end : ∀ g : ZMod 3, pair.dual (.inl (![0, 4, 6] g)) = .inl (![0, 4, 6] (-g)) := by
  decide

/-- Value. The vertical edges of the 4-partite graph: fourteen single edges. -/
theorem card_edge_pair (d : Fin 8 ⊕ Fin 8 → ℝ) (hd : ∀ x, 0 < d x) (v w : Fin 8) :
    Fintype.card ((pair.fourGraphs d hd).Edge v w) =
      if (v, w) ∈ [(0, 1), (2, 1), (2, 3), (2, 5), (2, 7), (4, 5), (6, 3), (1, 0), (1, 2), (3, 2),
        (5, 2), (7, 2), (5, 4), (3, 6)] then 1 else 0 := by
  rw [card_edge_fourGraphs]
  revert v w
  decide

/-- The norm of the graph is the square root of the index. -/
theorem graphNorm_izumi2221 : PointedGraph.izumi2221.graphNorm = ENNReal.ofReal √((5 + √21) / 2) := by
  have h := Checks.Izumi2221.graphNorm_sq
  have h0 : (0 : ℝ) ≤ (5 + √21) / 2 := by positivity
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [h, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0]

/-- The dimensions satisfy the Perron–Frobenius condition on all four sides of the 4-partite graph,
and the factor is the square root of the index `(5 + √21) / 2`. -/
theorem isPerronFrobenius_pair :
    pair.perronFourGraphs.IsPerronFrobenius √((5 + √21) / 2) √((5 + √21) / 2) := by
  have h := PerronSanity.isPerronFrobenius_perronFourGraphs pair isAssociative_pair (by decide)
  rwa [show pair.principal = PointedGraph.izumi2221 from rfl, graphNorm_izumi2221,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h

end Published2.Izumi2221.PairSanity
