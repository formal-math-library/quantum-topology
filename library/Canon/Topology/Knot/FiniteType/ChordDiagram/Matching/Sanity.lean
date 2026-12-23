import Canon.Topology.Knot.FiniteType.ChordDiagram.Matching

namespace MatchingSanity

/-- Example for `qt-def-perfect-matching`: the complete graph on two vertices has exactly one
perfect matching. -/
theorem existsUnique_isPerfectMatching_top_fin_two :
    ∃! M : (⊤ : SimpleGraph (Fin 2)).Subgraph, M.IsPerfectMatching := by
  refine ⟨⊤, ?_, ?_⟩
  · change (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).IsPerfectMatching
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    fin_cases v
    · refine ⟨1, ?_, fun w hw => ?_⟩
      · simp only [Fin.zero_eta, Fin.isValue, SimpleGraph.Subgraph.top_adj, SimpleGraph.top_adj,
          ne_eq, zero_ne_one, not_false_eq_true]
      · fin_cases w <;>
          simp_all only [Fin.zero_eta, Fin.isValue, Fin.mk_one, SimpleGraph.Subgraph.top_adj,
            SimpleGraph.top_adj, SimpleGraph.irrefl, ne_eq, zero_ne_one, not_false_eq_true]
    · refine ⟨0, ?_, fun w hw => ?_⟩
      · simp only [Fin.mk_one, Fin.isValue, SimpleGraph.Subgraph.top_adj, SimpleGraph.top_adj,
          ne_eq, one_ne_zero, not_false_eq_true]
      · fin_cases w <;>
          simp_all only [Fin.mk_one, Fin.isValue, Fin.zero_eta, SimpleGraph.Subgraph.top_adj,
            SimpleGraph.top_adj, SimpleGraph.irrefl, ne_eq, one_ne_zero, not_false_eq_true]
  · intro M hM
    have hspan := hM.2
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    obtain ⟨w, hw, -⟩ := hM 0
    have h01 : M.Adj 0 1 := by
      fin_cases w
      · exact absurd (M.adj_sub hw) (by simp)
      · exact hw
    ext v w
    · simp only [SimpleGraph.Subgraph.isSpanning_iff.1 hspan, Set.mem_univ,
        SimpleGraph.Subgraph.verts_top]
    · refine ⟨fun h => SimpleGraph.Subgraph.top_adj.2 (M.adj_sub h), fun h => ?_⟩
      rw [SimpleGraph.Subgraph.top_adj, SimpleGraph.top_adj] at h
      fin_cases v <;> fin_cases w <;>
        simp_all only [Fin.forall_fin_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, ne_eq,
          zero_ne_one, one_ne_zero, not_false_eq_true, not_true_eq_false, h01.symm]

/-- Degenerate case of `qt-def-perfect-matching`: an odd number of vertices admits no perfect
matching; no subgraph of the complete graph on three vertices is one. -/
theorem not_isPerfectMatching_top_fin_three (M : (⊤ : SimpleGraph (Fin 3)).Subgraph) :
    ¬ M.IsPerfectMatching := fun hM => by
  have h := hM.even_card
  rw [Fintype.card_fin] at h
  exact Nat.not_even_iff_odd.2 (by decide) h

end MatchingSanity
