import Canon.Bridge.Proofs.QuantumGroup.Formal.Twist
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.QuantumKillingForm

/-!
# Existence of the quantum Killing form

The quantum group `U_√h` of every simple Lie algebra has a quantum Killing form, along every longest
reduced word: the submodule `X_h` is a core subalgebra, and one bilinear form is the clasp form of all
presentations of the clasp element.

## Main result

* `ComplementaryLemmas.exists_isQuantumKillingForm`: there is a quantum Killing form.
-/

open PowerSeries QuantumGroup

namespace ComplementaryLemmas

/-- The quantum group of every simple Lie algebra has a quantum Killing form. -/
theorem exists_isQuantumKillingForm {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) {w : List I} (hw : C.IsLongestWord w) :
    ∃ (B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C))
      (L : Hadic.closure ℂ (Subalgebra.toSubmodule B) →ₗ[ℂ⟦X⟧] B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧),
      IsQuantumKillingForm C hC w B L := by
  classical
  have h := Bridge.UhFormal.isStandardData_toOther (k := ℂ) hC hw
  obtain ⟨φ, hφ⟩ := Bridge.UhFormal.exists_claspForm_dual h
  obtain ⟨L, -, hL⟩ := (Bridge.UhFormal.isClaspPresentation h hC.1).exists_isClaspForm_forall
    (Bridge.UhFormal.isTopologicalBasis_ofFormal_pbw h) hφ
  exact ⟨_, L, hw, (Bridge.UhFormal.coreSubmodule_eq h).symm, Bridge.UhFormal.isCoreSubalgebra h hC.1,
    fun _ c' c'' hc => hL c' c'' hc⟩

end ComplementaryLemmas
