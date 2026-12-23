import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Event
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Extremum
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ExtremumSlide

/-!
# The word of an event

A valid cluster of any event is joined through valid clusters to a standard one, so it has a
word; a path of clusters between standard ones slides through the slice of the event, so the word
is unique up to isotopy.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.IsValid.exists_isWord`: a valid cluster has a word.
* `Canon.Skein.RibbonLevel.Cluster.IsWord.wordIsotopic`: two words of one cluster are isotopic.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon.Skein.RibbonLevel.Cluster

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  [Fintype ι] {e : ι → TangleEnd κ}

/-- A valid cluster has a word. -/
theorem IsValid.exists_isWord : ∀ {g : Event κ Coupon} {C : Cluster g ι}, C.IsValid →
    ∃ w, C.IsWord e w := by
  rintro (a | a | a | x) C h
  · exact h.exists_isWord_pass
  · obtain ⟨γ, hγ, hv, h0, -, hc, hcm⟩ := h.exists_path_legs_minimum
    obtain ⟨S, hS, hstd⟩ := (hv 1 (right_mem_Icc.2 zero_le_one)).joinedIn_isStandard (e := e)
      (fun j => j.elim0) hc (fun i => i.elim0) hcm
    exact exists_isWord_of_joinedIn ((JoinedIn.ofLine hγ h0 rfl fun D hD => by
      obtain ⟨s, hs, rfl⟩ := hD
      exact hv s hs).trans hS) hstd
  · obtain ⟨γ, hγ, hv, h0, -, hb, hbm⟩ := h.exists_path_legs_maximum
    obtain ⟨S, hS, hstd⟩ := (hv 1 (right_mem_Icc.2 zero_le_one)).joinedIn_isStandard (e := e)
      hb (fun j => j.elim0) hbm (fun i => i.elim0)
    exact exists_isWord_of_joinedIn ((JoinedIn.ofLine hγ h0 rfl fun D hD => by
      obtain ⟨s, hs, rfl⟩ := hD
      exact hv s hs).trans hS) hstd
  · exact h.exists_isWord_coupon

/-- Two words of one cluster are isotopic. -/
theorem IsWord.wordIsotopic : ∀ {g : Event κ Coupon} {C : Cluster g ι}
    {w w' : List (Slice κ Coupon)}, C.IsWord e w → C.IsWord e w' →
      WordIsotopic (levelEnds (belowEnd e g) C.belowLevel) (levelEnds (aboveEnd e g) C.aboveLevel)
        w w' := by
  rintro (a | a | a | x) C w w' hw hw' <;>
    refine hw.wordIsotopic_of_slide (fun δ h₁ h₂ h₃ h₄ => ?_) hw'
  · exact wordIsotopic_slide_pass h₁ h₂ h₃ h₄
  · exact wordIsotopic_slide_minimum h₁ h₂ h₃ h₄
  · exact wordIsotopic_slide_maximum h₁ h₂ h₃ h₄
  · exact wordIsotopic_slide_coupon h₁ h₂ h₃ h₄

end Canon.Skein.RibbonLevel.Cluster

end
