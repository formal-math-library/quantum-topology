import Canon.TangleGeneral.Descent.Proofs.Family

/-!
# Without labels there are only empty tangles

Over an empty space of labels every family of labelled tangles is empty, so it is given by its
intervals.

## Main results

* `TangleGeneral.Descent.isIso_emptyLabelled_of_isEmpty`
-/

open CategoryTheory Opposite HigherTangle TangleGeneral.Labels

namespace TangleGeneral.Descent

variable {r e n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Planes r e n))

/-- Without labels there are only empty tangles. -/
theorem isIso_emptyLabelled_of_isEmpty [IsEmpty X] : IsIso (emptyLabelled (pathStart π)) := by
  have : ∀ K, IsIso ((emptyLabelled (pathStart π)).app K) := fun K ↦ by
    have : ∀ L, IsIso (((emptyLabelled (pathStart π)).app K).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun _ _ h ↦ congrArg (fun σ :
        LabelledSimplex (pathStart π) _ _ ↦ σ.I) h, fun σ ↦ ⟨σ.I, ?_⟩⟩
      refine (LabelledSimplex.eq_empty σ (Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_)).symm
      exact isEmptyElim (σ.label ⟨(WithLp.toLp 2 (Sum.elim p.1 p.2.1), p.2.2), hp⟩).1.1
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end TangleGeneral.Descent
