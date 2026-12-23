import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.PrincipalGraph.PerronVectors
import Canon.PrincipalGraph.Norm
import Canon.Published2.AsaedaHaagerup.FourGraphs

/-!
# Tests of the four graphs of Asaeda and Haagerup

The edges of the four graphs are those of the published table, the weights satisfy the
Perron–Frobenius condition on all four sides, and `β` is the norm of both principal graphs.
-/

namespace Published2.AsaedaHaagerup.Sanity

/-- The equation of `β` in the paper. -/
theorem beta_pow_four : beta ^ 4 - 5 * beta ^ 2 + 2 = 0 := by
  have h : √17 ^ 2 = (17 : ℝ) := Real.sq_sqrt (by norm_num)
  have h' : beta ^ 2 = (5 + √17) / 2 := Real.sq_sqrt (by positivity)
  linear_combination (beta ^ 2 + (5 + √17) / 2 - 5) * h' + h / 4

/-- The weights of the first graph form an eigenvector. -/
theorem sum_adj_principal (v : Fin 15) : ∑ v', (PointedGraph.asaedaHaagerup.adj v v' : ℝ) *
    weight (.inl v') = beta * weight (.inl v) := by
  have h := beta_pow_four
  simp only [PointedGraph.asaedaHaagerup_adj_eq_table]
  fin_cases v <;> simp [weight, Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination -h

/-- The weights of the second graph form an eigenvector. -/
theorem sum_adj_dualPrincipal (w : Fin 12) : ∑ w', (PointedGraph.asaedaHaagerupDual.adj w w' : ℝ) *
    weight (.inr w') = beta * weight (.inr w) := by
  have h := beta_pow_four
  simp only [PointedGraph.asaedaHaagerupDual_adj_eq_table]
  fin_cases w <;> simp [weight, Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination -h

theorem beta_pos : 0 < beta := Real.sqrt_pos.2 (by positivity)

/-- Both principal graphs have norm `β`. -/
theorem graphNorm_eq :
    PointedGraph.asaedaHaagerup.graphNorm = ENNReal.ofReal beta ∧
      PointedGraph.asaedaHaagerupDual.graphNorm = ENNReal.ofReal beta :=
  ⟨FinsuppOpNorm.eq_ofReal_of_pos_eigenvector _ _ rfl (fun _ _ => Nat.cast_nonneg _)
      (fun v w => by rw [PointedGraph.adj_comm]) _ (fun _ => weight_pos _) sum_adj_principal,
    FinsuppOpNorm.eq_ofReal_of_pos_eigenvector _ _ rfl (fun _ _ => Nat.cast_nonneg _)
      (fun v w => by rw [PointedGraph.adj_comm]) _ (fun _ => weight_pos _) sum_adj_dualPrincipal⟩

/-- Dual vertices have the same weight. -/
theorem weight_dual (x : Fin 15 ⊕ Fin 12) : weight (graphPair.dual x) = weight x := by
  rcases x with x | x <;> fin_cases x <;> rfl

/-- The weights satisfy the Perron–Frobenius condition on all four sides of the square. -/
theorem isPerronFrobenius : fourGraphs.IsPerronFrobenius beta beta :=
  graphPair.isPerronFrobenius_fourGraphs weight_pos beta_pos weight_dual sum_adj_principal
    sum_adj_dualPrincipal

/-- There are equally many paths either way around the square. -/
theorem isAssociative : graphPair.IsAssociative := by
  rw [PrincipalGraphPair.isAssociative_iff]
  decide

/-- The vertical edges, as in the published table of the connection. The edges `∗A`, `bA`, `bC`,
`dC`, `dE`, `fE`, `fG`, `hG`, `h̃C̃`, `h̃Ã`, `d̃E`, `d̃C̃`, `b̃G`, `∗̃Ã` are on the left, and
`a1`, `a2`, `c2`, `c3`, `e3`, `e4`, `e5`, `c̃5`, `g5`, `g6`, `ã6` are on the right. -/
theorem card_edge (v : Fin 15) (w : Fin 12) : Fintype.card (fourGraphs.Edge v w) =
    if (v, w) ∈ [(0, 1), (2, 1), (2, 3), (4, 3), (4, 5), (11, 5), (11, 7), (13, 7), (14, 11),
      (14, 9), (6, 5), (6, 11), (8, 7), (10, 9), (1, 0), (1, 2), (3, 2), (3, 4), (5, 4), (5, 10),
      (5, 6), (7, 6), (12, 6), (12, 8), (9, 8)] then 1 else 0 := by
  rw [show Fintype.card (fourGraphs.Edge v w) = _ from
    graphPair.card_edge_fourGraphs weight_pos v w]
  revert v w
  decide

end Published2.AsaedaHaagerup.Sanity
