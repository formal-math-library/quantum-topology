/-
The completion of pointed curves of a piece to a marking.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Completion
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Nerve
import Canon.Surface.LegoTeichmuller.Statements

/-!
# The Lego–Teichmüller game: completion of pointed curves

Finitely many compatible pointed curves of a piece occur together in one marking.

## Main results

* `BordismPresentation.Markings.hasCompletion`: the completion of pointed curves.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- Compatible pointed curves of a piece occur together in a marking of the piece. -/
theorem hasCompletion (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0) : HasCompletion X := by
  classical
  intro U M hU Q hQ hq hQd
  have hinj : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q = r := fun q hqQ r hrQ e => by
    by_contra h
    have hd := (hQd hqQ hrQ h).1
    rw [← e] at hd
    exact disjoint_left.1 hd (hq q hqQ).2 (hq q hqQ).2
  have : Nonempty S := hS.nonempty
  let p : Set S → S := fun c =>
    if h : ∃ q ∈ Q, q.1 = c then h.choose.2 else Classical.arbitrary S
  have hp : ∀ q ∈ Q, p q.1 = q.2 := fun q hqQ => by
    have h : ∃ r ∈ Q, r.1 = q.1 := ⟨q, hqQ, rfl⟩
    simp only [p, dif_pos h]
    exact congrArg Prod.snd (hinj _ h.choose_spec.1 q hqQ h.choose_spec.2)
  obtain ⟨N, hN, hND⟩ := exists_agreeOutside_carrying hS hU (hQ.image Prod.fst) (p := p)
    (by rintro _ ⟨q, hqQ, rfl⟩; exact (hq q hqQ).1.1)
    (by rintro _ ⟨q, hqQ, rfl⟩ _ ⟨r, hrQ, rfl⟩ h
        exact (hQd hqQ hrQ fun e => h (e ▸ rfl)).1)
    (by rintro _ ⟨q, hqQ, rfl⟩; exact (hq q hqQ).1.2)
    (by rintro _ ⟨q, hqQ, rfl⟩ _ ⟨r, hrQ, rfl⟩ h
        exact (hQd hqQ hrQ fun e => h (e ▸ rfl)).2)
    (by rintro _ ⟨q, hqQ, rfl⟩; exact hp q hqQ ▸ (hq q hqQ).2)
  refine ⟨⟨N, hN⟩, fun q hqQ => ?_⟩
  obtain ⟨h1, h2⟩ := hND q.1 ⟨q, hqQ, rfl⟩
  exact ⟨h1, (hq q hqQ).1.1, (hq q hqQ).2, hp q hqQ ▸ h2⟩

end BordismPresentation.Markings
