import Canon.Topology.Knot.Virtual.Link

namespace EmptyGaussDiagramExample

/-- A plane diagram with `n = 0` has the Gauss diagram with no arrow and no circle as a
Gauss diagram, and every Gauss diagram of it has no circle. -/
theorem empty_planeDiagram_gaussDiagram_no_circle :
    ∃ D : Khovanov.PlaneDiagram, D.n = 0 ∧
      (⟨0, 1, fun a => a.elim0, 0⟩ : LinkGaussDiagram).IsGaussDiagramOf D ∧
      ∀ A : LinkGaussDiagram, A.IsGaussDiagramOf D → A.numCircles = 0 := by
  refine ⟨⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    Set.finite_empty.subset fun _ ⟨i, _⟩ => i.elim0⟩, rfl, ?_, ?_⟩
  · refine ⟨fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0, fun i => i.elim0,
      fun a => a.elim0, fun p => p.1.elim0, ?_⟩
    exact ((Set.ncard_eq_zero (Set.toFinite _)).2
      (Set.eq_empty_of_forall_notMem fun i => i.elim0)).symm
  · rintro A ⟨t, -, -, -, -, -, hfree⟩
    have hE : IsEmpty (Fin A.m × Bool) := ⟨fun p => (t p).1.elim0⟩
    have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid A.next)) = 0 :=
      Nat.card_eq_zero.2 (Or.inl ⟨fun q => Quotient.inductionOn q fun p => isEmptyElim p⟩)
    unfold LinkGaussDiagram.numCircles
    rw [h1, hfree, (Set.ncard_eq_zero (Set.toFinite _)).2
      (Set.eq_empty_of_forall_notMem fun i => i.elim0)]

end EmptyGaussDiagramExample
