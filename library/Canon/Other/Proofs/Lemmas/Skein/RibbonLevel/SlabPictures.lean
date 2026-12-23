import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered

/-!
# Words of slices depend only on the slab

Whether a picture shows a word of slices between two heights depends only on its part between
these heights.

## Main results

* `Canon.Skein.RibbonLevel.isWordPicture_congr`: pictures with one slab show the same words.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P P' : SpacePicture κ Coupon} {a b : ℝ}

/-- A point of a picture in a region is a point of the part there. -/
lemma mem_points_restrict {U : Set (EuclideanSpace ℝ (Fin 3))} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ P.points) (hU : z ∈ U) : z ∈ (P.restrict U).points := by
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · exact .inl ⟨d, ⟨hd, hU⟩, rfl⟩
  · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hz
    exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hU⟩, p, rfl⟩)

/-- A slice depends only on the part of a picture in its slab. -/
lemma isSlice_congr {x : SlicedTangle.Slice κ Coupon}
    (h : P.restrict {z | z 1 ∈ Icc a b} = P'.restrict {z | z 1 ∈ Icc a b})
    (hx : IsSlice P x a b) : IsSlice P' x a b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := hx
  have key : ∀ V : Set (EuclideanSpace ℝ (Fin 3)), V ⊆ {z | z 1 ∈ Icc a b} →
      P.restrict V = P'.restrict V := fun V hV => by
    rw [← RibbonPicture.restrict_restrict P hV, h, RibbonPicture.restrict_restrict P' hV]
  refine ⟨p, q, hp, hq, hpq, fun z hz' hzy => hz z ?_ hzy, ?_, ?_, ?_⟩
  · exact RibbonPicture.points_restrict_subset P _ (h ▸ mem_points_restrict hz' hzy)
  all_goals rw [← key _ fun z hz => hz.1]
  exacts [hl, hm, hr]

/-- Words of slices depend only on the part of a picture in their slab. -/
theorem isWordPicture_congr {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)}
    (h : P.restrict {z | z 1 ∈ Icc a b} = P'.restrict {z | z 1 ∈ Icc a b})
    (hw : IsWordPicture P w s a b) : IsWordPicture P' w s a b := by
  induction w generalizing s a with
  | nil =>
    show IsVertical _ _ _ _
    rw [← h]
    exact hw
  | cons x w ih =>
    obtain ⟨c, hc, hx, hrest⟩ := hw
    have key : ∀ {a' b' : ℝ}, a ≤ a' → b' ≤ b →
        P.restrict {z | z 1 ∈ Icc a' b'} = P'.restrict {z | z 1 ∈ Icc a' b'} := fun ha hb => by
      have hV : {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc _ _} ⊆ {z | z 1 ∈ Icc a b} :=
        fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
      rw [← RibbonPicture.restrict_restrict P hV, h, RibbonPicture.restrict_restrict P' hV]
    exact ⟨c, hc, isSlice_congr (key le_rfl hc.2.le) hx, ih (key hc.1.le le_rfl) hrest⟩

end Canon.Skein.RibbonLevel
