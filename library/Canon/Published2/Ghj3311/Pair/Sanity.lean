/-
Tests for the pair of principal graphs of the 3311 subfactor.
-/
import Canon.Lemmas.Checks.PrincipalGraph.GoodmanHarpeJonesIndex
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.Ghj3311.Pair
import Canon.Published2.PrincipalGraphPair.Perron.Sanity

/-!
# Tests for the 3311 pair
-/

namespace Published2.Ghj3311.PairSanity

open Published2.PrincipalGraphPair Published2.PointedGraph

/-- The pair satisfies the associativity constraint. -/
theorem isAssociative_pair : pair.IsAssociative :=
  (isAssociative_iff _).2 (by decide)

/-- The two graphs have the same shape and the same duality. -/
theorem swap_pair : pair.swap = pair := by
  have : pair.swap.dual = pair.dual := funext (by decide)
  rw [swap] at this ⊢
  congr

/-- The even vertices are self-dual. -/
theorem dual_inl_eq_self_iff (v : Fin 9) :
    pair.dual (.inl v) = .inl v ↔ v ∈ evenVertices PointedGraph.ghj3311 := by
  have h : IsLevel PointedGraph.ghj3311 ![0, 1, 2, 3, 4, 5, 6, 4, 4] := ⟨rfl, by decide, by decide⟩
  rw [h.mem_evenVertices]
  revert v
  decide

/-- The vertical edges of the 4-partite graph: two copies of the edges of the graph 3311. -/
theorem card_edge_pair (d : Fin 9 ⊕ Fin 9 → ℝ) (hd : ∀ x, 0 < d x) (v w : Fin 9) :
    Fintype.card ((pair.fourGraphs d hd).Edge v w) = PointedGraph.ghj3311.adj v w := by
  rw [card_edge_fourGraphs]
  revert v w
  decide

/-- The norm of the graph is the square root of the index. -/
theorem graphNorm_ghj3311 : PointedGraph.ghj3311.graphNorm = ENNReal.ofReal √(3 + √3) := by
  have h := Checks.Ghj3311.graphNorm_sq
  have h0 : (0 : ℝ) ≤ 3 + √3 := by positivity
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [h, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0]

/-- The dimensions of the bimodules satisfy the Perron–Frobenius condition on all four sides of the
4-partite graph, and the factor is the square root of the index `3 + √3`. -/
theorem isPerronFrobenius_pair :
    pair.perronFourGraphs.IsPerronFrobenius √(3 + √3) √(3 + √3) := by
  have h := PerronSanity.isPerronFrobenius_perronFourGraphs pair isAssociative_pair (by decide)
  rwa [show pair.principal = PointedGraph.ghj3311 from rfl, graphNorm_ghj3311,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h

/-- The dimensions of the vertices: `1`, `2 + √3`, `2 + √3`, `1`, `1 + √3` and `1 + √3` for the even
vertices. -/
theorem upperWeight_pair : pair.perronFourGraphs.upperWeight = ![1, √(3 + √3), 2 + √3,
    √(3 + √3) * (1 + √3), 2 + √3, √(3 + √3), 1, 1 + √3, 1 + √3] := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd : √(3 + √3) ^ 2 = 3 + √3 := Real.sq_sqrt (by positivity)
  refine perronVector_eq (δ := √(3 + √3)) pair.isConnected_principal (fun v => ?_) rfl fun v => ?_
  · fin_cases v <;> simp <;> positivity
  · fin_cases v <;>
      simp [Fin.sum_univ_succ, pair, PointedGraph.ghj3311, PointedGraph.ofSimpleGraph,
        SimpleGraph.adjMatrix_apply] <;>
      first
        | ring1
        | linear_combination -hd
        | linear_combination -(1 + √3) * hd - h3

end Published2.Ghj3311.PairSanity
