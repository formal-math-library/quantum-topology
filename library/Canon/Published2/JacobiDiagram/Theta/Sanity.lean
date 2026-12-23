import Canon.Published2.JacobiDiagram.Theta
import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Tests for the theta graph

The edges of the theta graph, its class modulo AS and IHX, and the other graphs with two trivalent
vertices and no legs.
-/

namespace Published2.JacobiDiagram.ThetaSanity

open Jacobi

/-- The three edges of the theta graph join its two vertices, in opposite orders. -/
theorem pair_theta : ∀ i : Fin 3, theta.pair (Sum.inl (0, i)) = Sum.inl (1, -i) := by
  decide

/-- The theta graph is connected. -/
theorem theta_connected : theta.Connected := Diagram.theta_connected

/-- Every graph with two trivalent vertices, no legs and no loop has the class of the theta graph
or the opposite one. -/
theorem cls_eq_or_eq_neg (R : Type*) [CommRing R] (D : Diagram (Fin 2) Empty)
    (h : ∀ i j, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j)) :
    D.cls R = theta.cls R ∨ D.cls R = -theta.cls R := by
  obtain ⟨τ, rfl⟩ := Diagram.exists_eq_theta_conj_slotPerm D h
  rw [Diagram.cls_conj_slotPerm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
  · exact Or.inl (one_smul ℤ _)
  · exact Or.inr ((neg_smul _ _).trans (congrArg _ (one_smul ℤ _)))

/-- The class of the theta graph does not vanish. -/
theorem cls_theta_ne_zero : theta.cls ℚ ≠ 0 := Jacobi.cls_theta_ne_zero ℚ

/-- The weight system of the cross product on `ℝ³` has the value `-6` at the theta graph: each of
the six colourings of the edges by different colours contributes `-1`, because the colours follow
each other in opposite orders at the two vertices. -/
theorem epsilonWeight_theta : Space.epsilonWeight ℚ Empty.elim (theta.cls ℚ) = -6 := by
  refine (Space.epsilonWeight_cls ℚ Empty.elim Diagram.theta).trans ?_
  rw [stateSum_epsilonInt_theta]
  norm_num

end Published2.JacobiDiagram.ThetaSanity
