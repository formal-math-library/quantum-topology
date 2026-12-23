/-
The moves between the markings of two pairs of pants side by side.
-/
import Canon.Surface.MarkingComplex
import Canon.Lemmas.BordismPresentation.Markings.TwoPants

/-!
# Moves on two pairs of pants

A change of seams in one of two pairs of pants is a change inside that piece, and conversely two
markings that agree outside a piece can differ only there.

## Main results

* `BordismPresentation.TwoPants.agreeOutside_left`, `agreeOutside_right`
* `BordismPresentation.TwoPants.side_eq_of_agreeOutside`
-/

open scoped Manifold ContDiff
open Set Surface Surface.PantsModel

noncomputable section

namespace BordismPresentation.TwoPants

theorem isAdapted_piece (t u b : Bool) : (marking t u).IsAdapted (piece b) :=
  ⟨∅, empty_subset _, isCutComponent_piece b⟩

/-- Changing the seams on one side is a change inside that piece. -/
theorem agreeOutside_left (t t' u : Bool) :
    Marking.AgreeOutside (piece false) (marking t u) (marking t' u) := by
  refine ⟨isAdapted_piece _ _ _, isAdapted_piece _ _ _, rfl, rfl, ?_⟩
  have key : ∀ s, (marking s u).seams \ seamsIn (marking s u).seams (piece false) =
      seamsAt true u := by
    intro s
    ext A
    refine ⟨fun h => h.1.resolve_left fun hA => h.2 ⟨h.1, seam_meets_piece hA⟩,
      fun hA => ⟨Or.inr hA, fun ⟨_, y, hyA, q, _, e⟩ => ?_⟩⟩
    obtain ⟨r, e'⟩ := subset_range_of_mem_seamsAt hA hyA
    exact Bool.noConfusion (side_eq_side_iff.1 (e.trans e'.symm)).1
  rw [key, key]

/-- Changing the seams on the other side is a change inside that piece. -/
theorem agreeOutside_right (t u u' : Bool) :
    Marking.AgreeOutside (piece true) (marking t u) (marking t u') := by
  refine ⟨isAdapted_piece _ _ _, isAdapted_piece _ _ _, rfl, rfl, ?_⟩
  have key : ∀ s, (marking t s).seams \ seamsIn (marking t s).seams (piece true) =
      seamsAt false t := by
    intro s
    ext A
    refine ⟨fun h => h.1.resolve_right fun hA => h.2 ⟨h.1, seam_meets_piece hA⟩,
      fun hA => ⟨Or.inl hA, fun ⟨_, y, hyA, q, _, e⟩ => ?_⟩⟩
    obtain ⟨r, e'⟩ := subset_range_of_mem_seamsAt hA hyA
    exact Bool.noConfusion (side_eq_side_iff.1 (e.trans e'.symm)).1
  rw [key, key]

/-- If two markings agree outside a piece and their seams differ in one of the two pairs of
pants, then the piece is that pair. -/
theorem side_eq_of_agreeOutside {M M' : Marking eSurface} {U : Set Pair} {t u t' u' : Bool}
    (h : M.toClass = (marking t u).toClass) (h' : M'.toClass = (marking t' u').toClass)
    (hU : Marking.AgreeOutside U M M') :
    (t ≠ t' → U = piece false) ∧ (u ≠ u' → U = piece true) := by
  obtain ⟨hc, k, hk⟩ := exists_seams_eq h
  obtain ⟨-, k', hk'⟩ := exists_seams_eq h'
  obtain ⟨c, rfl⟩ : ∃ c, U = piece c := by
    obtain ⟨D, hD, hU⟩ := hU.1
    rw [hc, subset_empty_iff] at hD
    exact exists_eq_piece (hD ▸ hU)
  have key : ∀ b, b ≠ c → (bif b then u else t) = (bif b then u' else t') := by
    intro b hb
    have mem : ∀ N : Marking eSurface, {A ∈ N.seams | A ⊆ range (side b)} =
        {A ∈ N.seams \ seamsIn N.seams (piece c) | A ⊆ range (side b)} := fun N => by
      refine ext fun A => ⟨fun hA => ⟨⟨hA.1, ?_⟩, hA.2⟩, fun hA => ⟨hA.1.1, hA.2⟩⟩
      rintro ⟨-, y, hy, q, -, rfl⟩
      obtain ⟨r, hr⟩ := hA.2 hy
      exact hb (side_eq_side_iff.1 hr).1
    have e := (hk b).symm.trans ((mem M).trans (by rw [hU.2.2.2.2, ← mem M', hk' b]))
    by_contra hne
    revert e hne
    generalize (bif b then u else t) = x, (bif b then u' else t') = y
    cases x <;> cases y <;> intro e hne
    · exact hne rfl
    · exact image_seamsAt_ne _ b (image_inv_mul_image e)
    · exact image_seamsAt_ne _ b (image_inv_mul_image e.symm)
    · exact hne rfl
  refine ⟨fun hne => ?_, fun hne => ?_⟩
  · cases c
    · rfl
    · exact absurd (key false (by simp)) hne
  · cases c
    · exact absurd (key true (by simp)) hne
    · rfl

end BordismPresentation.TwoPants
