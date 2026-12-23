import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.Graph.TransitionMatrix
import Canon.Published2.GraphMap.TransitionMatrix

/-!
# Tests for the transition matrix

On the rose with two petals `a`, `b` the map `a ↦ b a b⁻¹ a`, `b ↦ a` has the matrix with rows
`2 1` and `2 0`.  The identity has the identity matrix, the matrix of a composite is the product of
the matrices, and the sum of a column is the length of the image of its edge.
-/

namespace Published2.GraphMap.TransitionMatrixSanity

/-- Value. The image of `a` runs twice over `a` and twice over `b`, once in each direction; the
image of `b` runs once over `a` and not over `b`. -/
theorem transitionMatrix_exampleMap :
    exampleMap.transitionMatrix (Graph.edge _ (false, true)) (Graph.edge _ (false, true)) = 2 ∧
    exampleMap.transitionMatrix (Graph.edge _ (true, true)) (Graph.edge _ (false, true)) = 2 ∧
    exampleMap.transitionMatrix (Graph.edge _ (false, true)) (Graph.edge _ (true, true)) = 1 ∧
    exampleMap.transitionMatrix (Graph.edge _ (true, true)) (Graph.edge _ (true, true)) = 0 := by
  simp [transitionMatrix_edge, exampleMap, Graph.edge_eq_edge_iff, Graph.rose]

variable {V L W K U J : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} {Θ : LinkGraph U J}

/-- Property. The identity has the identity matrix, and the matrix of a composite is the product of
the matrices. -/
theorem transitionMatrix_functorial [Fintype (Graph.Edge Δ)] [DecidableEq (Graph.Edge Γ)]
    (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) :
    (id Γ).transitionMatrix = 1 ∧
      (g.comp f).transitionMatrix = g.transitionMatrix * f.transitionMatrix :=
  ⟨transitionMatrix_id, transitionMatrix_comp g f⟩

/-- Property. The entries of a column add up to the length of the image of its edge. -/
theorem sum_column [Fintype (Graph.Edge Δ)] (f : GraphMap Γ Δ) (e : L) :
    ∑ a, f.transitionMatrix a (Graph.edge Γ e) = (f.onEdge e).length :=
  sum_transitionMatrix f e

/-- Property. An entry is zero exactly if the image of the one edge does not meet the other. -/
theorem transitionMatrix_eq_zero_iff (f : GraphMap Γ Δ) (k : K) (e : L) :
    f.transitionMatrix (Graph.edge Δ k) (Graph.edge Γ e) = 0 ↔
      k ∉ f.onEdge e ∧ Δ.reverse k ∉ f.onEdge e := by
  rw [transitionMatrix_edge, List.countP_eq_zero]
  simp only [decide_eq_true_eq, Graph.edge_eq_edge_iff]
  refine ⟨fun h => ⟨fun hk => h k hk (.inl rfl), fun hk => h _ hk (.inr ?_)⟩, ?_⟩
  · rw [Δ.reverse_reverse]
  · rintro ⟨h, h'⟩ k' hk' (rfl | rfl)
    · exact h hk'
    · exact h' ((Δ.reverse_reverse k').symm ▸ hk')

end Published2.GraphMap.TransitionMatrixSanity
