/-
Charges passing between decorated complexes with equal state sums.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Branching
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration

/-!
# Charges passing between decorated complexes

Charges pass from one decorated complex to another when, for all listings, every charge of the
first has a charge of the second with the same cyclic state sum up to a `2N`-th root of unity, and
each lift of the first then has one of the second with the same sum up to an `N`-th root of unity.
This composes, so that the moves can be followed along a chain of complexes without knowing that
the complexes between have charges or lifts.

## Main definitions and results

* `SpineCalculus.TetComplex.Decoration.Passes`: the charges pass.
* `SpineCalculus.TetComplex.Decoration.Passes.trans`: passing composes.
* `SpineCalculus.TetComplex.Decoration.passes_of_sqBracket_eq`: equal squared brackets.
-/

noncomputable section

namespace SpineCalculus

namespace TetComplex.Decoration

open Dilogarithm

variable {K K' K'' : TetComplex} {N : ℕ} [NeZero N]

/-- For all listings every charge of the first decorated complex has one of the second with the
same state sum up to a phase, and then every lift of the first one of the second with the same
lifted sum up to an `N`-th root of unity. -/
def Passes (N : ℕ) [NeZero N] (D : K.Decoration) (D' : K'.Decoration) : Prop :=
  ∀ ℓ ℓ', K.IsListing ℓ → K'.IsListing ℓ' → ∀ c, K.IsChargeMod N c →
    ∃ c', K'.IsChargeMod N c' ∧ PhaseEq N (D'.decoratedSum N ℓ' c') (D.decoratedSum N ℓ c) ∧
      ∀ V, D.IsLift V → ∃ V', D'.IsLift V' ∧
        RootEq N (D'.liftedSum N ℓ' V' c') (D.liftedSum N ℓ V c)

/-- Passing composes. -/
theorem Passes.trans {D : K.Decoration} {D' : K'.Decoration} {D'' : K''.Decoration}
    (h : Passes N D D') (h' : Passes N D' D'') : Passes N D D'' := fun ℓ ℓ'' hℓ hℓ'' c hc => by
  have hℓ' := K'.isListing_rankOrder ((Fintype.equivFin K'.Vertex).toEmbedding.trans
    Fin.valEmbedding)
  obtain ⟨c', hc', h1, hV⟩ := h ℓ _ hℓ hℓ' c hc
  obtain ⟨c'', hc'', h2, hV'⟩ := h' _ ℓ'' hℓ' hℓ'' c' hc'
  refine ⟨c'', hc'', PhaseEq.trans h2 h1, fun V hlift => ?_⟩
  obtain ⟨V', hlift', e1⟩ := hV V hlift
  obtain ⟨V'', hlift'', e2⟩ := hV' V' hlift'
  exact ⟨V'', hlift'', e2.trans e1⟩

/-- Full decorations of one complex with equal squared brackets pass charges to each other. -/
theorem passes_of_sqBracket_eq (hN : Odd N) {D D' : K.Decoration} (hD : D.IsFull)
    (h : ∀ e, D'.sqBracket e = D.sqBracket e) : Passes N D D' := by
  intro ℓ ℓ' hℓ hℓ' c hc
  have hr : D'.edgeRoot N = D.edgeRoot N := funext fun e => by rw [edgeRoot, edgeRoot, h]
  refine ⟨c, hc, ?_, fun V hV => ⟨V, fun t a b hab => (hV t a b hab).trans (h _).symm, ?_⟩⟩
  · unfold decoratedSum
    rw [hr]
    exact phaseEq_cyclicSum_listing hN hℓ hℓ' (isRootSystem_edgeRoot hD) hc
  · have h' := hV.rootEq_liftedSum_listing hN hD hℓ hℓ' hc
    unfold liftedSum at h' ⊢
    rw [hr]
    exact h'

end TetComplex.Decoration

end SpineCalculus

end
