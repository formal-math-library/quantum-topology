import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WordFamily

/-!
# Layouts with one word

Layouts of one shape with the same ends whose words are isotopic.
-/

noncomputable section

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

/-- Two layouts with the same ends have one word. -/
def SameWord {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {S : Shape κ Coupon} (L L' : Layout S) : Prop :=
  L'.bottom = L.bottom ∧ L'.top = L.top ∧
    WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L.word L'.word

lemma SameWord.trans {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {S : Shape κ Coupon} {L₁ L₂ L₃ : Layout S} (h : SameWord L₁ L₂) (h' : SameWord L₂ L₃) :
    SameWord L₁ L₃ := by
  obtain ⟨a, b, c⟩ := h'
  exact ⟨a.trans h.1, b.trans h.2.1, h.2.2.trans (c.cast (by rw [h.1]) (by rw [h.2.1]))⟩

end Canon.Skein.RibbonLevel

end
