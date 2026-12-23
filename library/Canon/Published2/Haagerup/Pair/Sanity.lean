/-
Tests for the pair of principal graphs of the Haagerup subfactor.
-/
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.Haagerup.Pair
import Canon.Published2.PrincipalGraphPair.Basic.Sanity

/-!
# Tests for the Haagerup pair

The pair satisfies the associativity constraint. The ends of the two arms without the base vertex
are dual to each other, and all other even vertices are self-dual. The vertical edges of the
4-partite graph on one side are those of the second graph, and those on the other side are those of
the first graph, twisted by the duality of its ends.
-/

namespace Published2.Haagerup.PairSanity

open Published2.PrincipalGraphPair

/-- Property. The pair satisfies the associativity constraint. -/
theorem isAssociative_pair : pair.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- Property. The pair of the dual subfactor satisfies it as well. -/
theorem isAssociative_swap_pair : pair.swap.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- Value. The two ends of the arms that do not contain the base vertex are dual to each other. -/
theorem dual_pair_six : pair.dual (.inl 6) = .inl 9 := rfl

/-- Value. All other even vertices are self-dual. -/
theorem dual_pair_eq_self_iff (v : Fin 10) : pair.dual (.inl v) = .inl v ↔ v ∈ [0, 2, 4, 7] := by
  revert v
  decide

/-- Link. The pair is the example with which pairs of principal graphs are tested. -/
theorem pair_eq_haagerup : pair = PrincipalGraphPair.Sanity.haagerup := rfl

/-- Value. The vertical edges of the 4-partite graph. -/
theorem card_edge_pair (d : Fin 10 ⊕ Fin 8 → ℝ) (hd : ∀ x, 0 < d x) (v : Fin 10) (w : Fin 8) :
    Fintype.card ((pair.fourGraphs d hd).Edge v w) =
      if (v, w) ∈ [(0, 1), (2, 1), (2, 3), (4, 3), (7, 3), (4, 6), (9, 6), (7, 7), (6, 7),
        (1, 0), (1, 2), (3, 2), (3, 4), (3, 5), (5, 4), (8, 4)] then 1 else 0 := by
  rw [card_edge_fourGraphs]
  revert v w
  decide

end Published2.Haagerup.PairSanity
