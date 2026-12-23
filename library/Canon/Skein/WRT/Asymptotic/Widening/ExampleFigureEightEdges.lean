import Canon.Skein.WRT.Asymptotic

namespace WRT.AsymptoticFigureEightProbe

open WRT

/-- The incidence function of the figure-eight graph: one vertex, two edges, each a loop with
both of its ends at the vertex. -/
def figureEightInc : Fin 1 → Fin 2 → ℕ := fun _ _ => 2

/-- The figure-eight graph is not trivalent: its vertex carries `2 + 2 = 4` edge ends.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem figureEight_not_trivalent : ¬ ∀ v, ∑ e, figureEightInc v e = 3 := by
  intro h
  have h0 := h 0
  simp [figureEightInc] at h0

/-- On the figure-eight graph every integer edge function is admissible: each edge is a loop,
counted twice at its vertex, so every sum `Σ_e inc(v, e) w(e) = 2 w(0) + 2 w(1)` is even.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem admissibleEdgeFunctions_figureEight : admissibleEdgeFunctions figureEightInc = ⊤ := by
  refine eq_top_iff.2 fun w _ v => ?_
  refine Finset.even_sum _ fun e _ => ⟨w e, ?_⟩
  simp [figureEightInc, two_mul]

/-- The edge function `(1, 0)`, admissible on the figure-eight graph. -/
theorem oneZero_mem : ![1, 0] ∈ admissibleEdgeFunctions figureEightInc := by
  rw [admissibleEdgeFunctions_figureEight]
  exact AddSubgroup.mem_top _

/-- In `Λ_B` at `b = 1` (`B = lcm(1, 2) = 2`) the class of `(1, 0)` is not zero: `1` is not a
multiple of `2`.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem oneZero_ne_zero_quotient :
    (QuotientAddGroup.mk ⟨![1, 0], oneZero_mem⟩ : AdmissibleEdgeQuotient figureEightInc 1) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_pi]
  intro h
  have h0 := h 0 (Set.mem_univ 0)
  rw [Int.mem_zmultiples_iff] at h0
  revert h0
  decide

/-- The printed case: the dumbbell graph (loops `0` and `1`, bridge `2`) is trivalent, three edge
ends at each vertex.
Catalogue: qt-def-admissible-edge-function-group-and-its-finite-quotient-b. -/
theorem dumbbell_trivalent :
    ∀ v : Fin 2, ∑ e, (![![2, 0, 1], ![0, 2, 1]] : Fin 2 → Fin 3 → ℕ) v e = 3 := by
  decide

end WRT.AsymptoticFigureEightProbe
