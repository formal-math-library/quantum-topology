/-
A taut sutured manifold has an admissible diagram with an isolated generator.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Assembly
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Existence
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Translation
import Canon.Sutured.Floer.Proofs.DetectionInputs

/-!
# The diagram of an isolated flow

A taut balanced sutured manifold copies a side with an isolated flow.  Read on the copy, the flow
gives an admissible diagram with an isolated generator.

## Main results

* `FarFloer.Sutured.exists_isIsolatedGenerator_of_isTaut`: the diagram.
-/

open scoped Manifold ContDiff
open Set Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A taut balanced sutured manifold has an admissible diagram with an isolated
generator.** -/
theorem exists_isIsolatedGenerator_of_isTaut [Nonempty M] (hγ : γ.IsBalanced) (ht : γ.IsTaut) :
    ∃ (E : BalancedDiagram γ) (_ : Nonempty E.Surface) (x : E.Generator),
      E.IsAdmissible ∧ IsIsolatedGenerator E x := by
  obtain ⟨N, _, _, _, _, _, oN, h, s, e, hh, hs, hc, F, x, hx⟩ :=
    TautFlow.exists_sideCopy_of_isTaut ht hγ
  obtain ⟨e', hc', ⟨R⟩⟩ := TautFlow.exists_flowReading F hγ hc hh hs
  have := R.diagram.nonempty_surface hγ
  have hcont : Continuous h := hh.1.continuous
  obtain ⟨t, ht'⟩ := R.exists_isIsolatedGenerator hc' hcont hx
  exact ⟨R.diagram, this, t, R.isAdmissible_of_isIsolated hc' hcont hx, ht'⟩

end FarFloer.Sutured

end
