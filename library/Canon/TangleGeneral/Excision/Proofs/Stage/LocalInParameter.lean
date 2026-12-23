import Canon.CobordismLow.Structured.Proofs.Stage.LocalInParameter
import Canon.TangleGeneral.Excision.Proofs.Stage.Marks
import Canon.TangleGeneral.Local.Proofs.Trimming.Margin

/-!
# Being marked near each parameter is decided near each parameter

A simplex of parameters shrunk towards one of its points still contains a neighbourhood of that
point, so a simplex is marked near each parameter as soon as its small pullbacks are.  Hence
membership in the simplices marked near each parameter, the next stage of a cutting tower, is
decided near each parameter, as the margins of trimmings ask.

The file adapts `CobordismLow.Structured.Proofs.Stage.LocalInParameter` from diagrams with a
monoidal direction to diagrams in `N` directions alone.

## Main results

* `TangleGeneral.Local.IsLocallyMarked.of_locally`.
* `TangleGeneral.Local.isLocalInParameter_locallyMarked`.
-/

open CategoryTheory Simplicial Opposite Set
open scoped Topology
open Canon (TopologicalSimplex)
open CobordismLow.Local (exists_shrinkTo_subset exists_nhds_factor_shrinkTo)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {X : Diagram N} {P : Type} {V : StableMarking X P}
  {pl : ∀ d : Index N, Pullbacks (X.obj d)}

/-- A simplex which is marked near each parameter on small pullbacks is so itself. -/
theorem IsLocallyMarked.of_locally {d : Index N} {l : ℕ} {σ : (X.obj d) _⦋l⦌}
    (h : ∀ s, ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ {l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)),
        range u ⊆ O → IsLocallyMarked V pl ((pl d).pull u σ)) :
    IsLocallyMarked V pl σ := fun s ↦ by
  obtain ⟨O, hO, hs, hu⟩ := h s
  obtain ⟨ε, h₀, h₁, hε⟩ := exists_shrinkTo_subset s (hO.mem_nhds hs)
  obtain ⟨S, O₁, hO₁, hs₁, hS⟩ := hu _ hε s
  obtain ⟨O₂, hO₂, hs₂, hfac⟩ := exists_nhds_factor_shrinkTo s h₀ h₁ hO₁ hs₁
  refine ⟨S, O₂, hO₂, hs₂, fun {m} u hu' ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := hfac u hu'
  rw [← (pl d).pull_pull]
  exact hS v hv

variable (T : Trimming X) (V)

/-- Membership in the simplices marked near each parameter is decided near each parameter. -/
theorem isLocalInParameter_locallyMarked :
    T.IsLocalInParameter (locallyMarked V T.pullbacks T.map_pull) :=
  fun _ h ↦ IsLocallyMarked.of_locally h

end TangleGeneral.Local
