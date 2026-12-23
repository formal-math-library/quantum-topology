import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# Isotopy keeps the colours of strands

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.exists_strand_equiv`
* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.exists_strandColour_eq_iff`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.ClosedEmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Isotopic graphs have as many strands of each colour. -/
theorem IsIsotopic.exists_strand_equiv {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : T.IsIsotopic T') :
    ∃ f : T.1.Strand ≃ T'.1.Strand, ∀ e, T'.1.strandColour (f e) = T.1.strandColour e := by
  induction h with
  | rel A B h =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, eL, eE, -, hL, hE, -⟩ := h
    exact ⟨eL.sumCongr eE, Sum.rec hL hE⟩
  | refl A => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | symm A B _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f.symm, fun e => by rw [← hf, f.apply_symm_apply]⟩
  | trans A B C _ _ ih ih' =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨f', hf'⟩ := ih'
    exact ⟨f.trans f', fun e => (hf' _).trans (hf e)⟩

/-- Isotopic graphs have strands of the same colours. -/
theorem IsIsotopic.exists_strandColour_eq_iff {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : T.IsIsotopic T') (k : κ) :
    (∃ e, T.1.strandColour e = k) ↔ ∃ e, T'.1.strandColour e = k := by
  obtain ⟨f, hf⟩ := h.exists_strand_equiv
  exact f.exists_congr fun e => by rw [hf]

end Canon.ClosedEmbeddedRibbonGraph

end
