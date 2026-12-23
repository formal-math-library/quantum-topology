import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WordFamily

/-!
# Words of two layouts compared slab by slab

Two layouts with their vertices and coupons at the same heights have isotopic words when at every
free height a word carries the ends of one over to those of the other and commutes with the slabs.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_word_transport`
-/

noncomputable section

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L L' : Layout S} {T : ℝ → List (Slice κ Coupon)}

/-- With the same heights the starts are the same. -/
theorem IsStart.of_height_eq (hh : L'.height = L.height) {p : ℝ} {l : List S.EventNode}
    (h : L.IsStart p l) : L'.IsStart p l :=
  ⟨h.neg_one_le, h.lt_one, by rw [hh]; exact h.sorted, by rw [hh]; exact h.lt_height,
    by rw [hh]; exact h.height_lt⟩

/-- Layouts with the same heights have the same word up to isotopy if words that carry the ends
of one over to the other commute with the slabs. -/
theorem IsAdmissible.wordIsotopic_word_transport (hL : L.IsAdmissible) (hL' : L'.IsAdmissible)
    (hR : L.IsRegular) (hh : L'.height = L.height) (htop : L'.top = L.top)
    (first : WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.bottom L.bottom) (T (-1)) [])
    (hbottom : L'.bottom = L.bottom)
    (step : ∀ a p q, L.IsSlab a p q → q < 1 → (∀ b, L.height b ≠ p) → (∀ b, L.height b ≠ q) →
      WordIsotopic (L.endsAt p) (L'.endsAt q) (L.slabWord p q a ++ T q)
        (T p ++ L'.slabWord p q a))
    (last : ∀ p, L.IsStart p [] → WordIsotopic (L.endsAt p) (levelEnds S.top L.top)
      (L.wordFrom p []) (T p ++ L'.wordFrom p [])) :
    WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L.word L'.word := by
  have cut : ∀ a l, L'.midCut a l = L.midCut a l := fun a l => by rw [midCut, midCut, hh]
  have main : ∀ l p, L.IsStart p l → WordIsotopic (L.endsAt p) (levelEnds S.top L.top)
      (L.wordFrom p l) (T p ++ L'.wordFrom p l) := by
    intro l
    induction l with
    | nil => exact last
    | cons a l ih =>
      intro p h
      have ht := h.tail hL
      have hS := h.isSlab ht (h.lt_midCut hL)
      have hrest := (ht.of_height_eq hh).isPath_wordFrom hL'
      rw [htop] at hrest
      have k₁ := (ih _ ht).appendLeft (hL.isPath_slabWord hS ht.lt_one)
      have k₂ := (step a p _ hS ht.lt_one h.height_ne ht.height_ne).appendRight hrest
      rw [wordFrom_cons, wordFrom_cons, cut]
      simp only [List.append_assoc] at k₂
      exact k₁.trans k₂
  have hord : L'.eventOrder = L.eventOrder := by simp [eventOrder, hh]
  have h := main _ _ (hL.isStart_eventOrder hR)
  rw [hL.endsAt_neg_one] at h
  have hR' : L'.IsRegular := by rw [IsRegular, hh]; exact hR
  have hp := hL'.isPath_word hR'
  rw [hbottom, htop] at hp
  have k := first.appendRight hp
  simp only [word, hord, List.nil_append] at k ⊢
  exact h.trans k

end Layout

end Canon.Skein.RibbonLevel

end
