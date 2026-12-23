/-
Tests for the pair of principal graphs of the extended Haagerup subfactor.
-/
import Canon.Published2.ExtendedHaagerup.Index.Sanity
import Canon.Published2.ExtendedHaagerup.Pair
import Canon.Published2.PrincipalGraphPair.Perron.Sanity

/-!
# Tests for the extended Haagerup pair

The pair satisfies the associativity constraint. The ends of the two arms without the base vertex
are dual to each other, and all other even vertices are self-dual. The vertical edges of the
4-partite graph on one side are those of the second graph, and those on the other side are those of
the first graph, twisted by the duality of its ends. With the dimensions as weights the 4-partite
graph satisfies the Perron–Frobenius condition for the square root of the index.
-/

namespace Published2.ExtendedHaagerup.PairSanity

open Published2.PrincipalGraphPair

/-- Property. The pair satisfies the associativity constraint. -/
theorem isAssociative_pair : pair.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- Property. The pair of the dual subfactor satisfies it as well. -/
theorem isAssociative_swap_pair : pair.swap.IsAssociative :=
  PerronSanity.isAssociative_swap pair isAssociative_pair

/-- Value. The two ends of the arms that do not contain the base vertex are dual to each other. -/
theorem dual_pair_ten : pair.dual (.inl 10) = .inl 13 := rfl

/-- Value. All other even vertices of the principal graph are self-dual. -/
theorem dual_pair_inl_eq_self_iff (v : Fin 14) :
    pair.dual (.inl v) = .inl v ↔ v ∈ [0, 2, 4, 6, 8, 11] := by
  revert v
  decide

/-- Value. All even vertices of the dual principal graph are self-dual. -/
theorem dual_pair_inr_eq_self_iff (w : Fin 12) :
    pair.dual (.inr w) = .inr w ↔ w ∈ [0, 2, 4, 6, 8, 9] := by
  revert w
  decide

/-- Value. The vertical edges of the 4-partite graph. -/
theorem card_edge_pair (d : Fin 14 ⊕ Fin 12 → ℝ) (hd : ∀ x, 0 < d x) (v : Fin 14) (w : Fin 12) :
    Fintype.card ((pair.fourGraphs d hd).Edge v w) =
      if (v, w) ∈ [(0, 1), (2, 1), (2, 3), (4, 3), (4, 5), (6, 5), (6, 7), (8, 7), (11, 7),
        (8, 10), (13, 10), (11, 11), (10, 11), (1, 0), (1, 2), (3, 2), (3, 4), (5, 4), (5, 6),
        (7, 6), (7, 8), (7, 9), (9, 8), (12, 8)] then 1 else 0 := by
  rw [card_edge_fourGraphs]
  revert v w
  decide

/-- Property. The dimensions satisfy the Perron–Frobenius condition on all four sides, and the
factor is the square root of the index. -/
theorem isPerronFrobenius_pair : pair.perronFourGraphs.IsPerronFrobenius √index √index := by
  have h := PerronSanity.isPerronFrobenius_perronFourGraphs pair isAssociative_pair (by decide)
  rwa [show pair.principal = PointedGraph.extendedHaagerup from rfl,
    IndexSanity.graphNorm_extendedHaagerup, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h

end Published2.ExtendedHaagerup.PairSanity
