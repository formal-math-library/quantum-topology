import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.CylinderDrawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitArcs

/-!
# The ends of the pants with the ball and of the cylinder agree

Below, above and outside the cube of the drawing the pants with the ball and the moved cylinder
consist of the same radii, so they go straight on below and above the cube at the same places.

## Main results

* `Canon.RoundPants.restrict_unit_ends_eq`, `Canon.RoundPants.restrict_compl_box_unit_eq`;
* `Canon.RoundPants.isStraightRow_unit_heads`, `Canon.RoundPants.isStraightRow_unit_feet`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (RibbonPicture RibbonPoint SpacePicture IsStraightRow closedBox columnBox flatCoupon)
open UnrolledWeightModule (unitEnds)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (r : ℕ) [r.AtLeastTwo] (l : ℤ)

private theorem endBand_shell_iff {i m : Fin 3} :
    (∀ j, endBand false i m ≠ .inl (true, j)) ↔ i = 0 := by
  constructor
  · intro h
    obtain rfl | rfl | rfl := fin_three i
    · rfl
    all_goals exact absurd rfl (h _)
  · rintro rfl j
    simp [endBand, holeSite]

/-- The coupon of the outer pants is between the two ends of the cube. -/
private theorem outerSquare_height (q : Icc (0 : ℝ × ℝ) 1) :
    preHeight ((outerSquare false l 0 0 r).1 q 1) ∈ Ioo (29 / 200 : ℝ) (579 / 200) := by
  obtain ⟨⟨-, h2⟩, -, h4⟩ := q.2
  simp at h2 h4
  simp [flatCoupon, outerCorner, viewY, preHeight]
  constructor <;> linarith

/-- In a region that meets the cube at most near its bottom and top the pants with the ball and
the moved cylinder are equal. -/
theorem restrict_unit_ends_eq {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ v ∈ U, v ∉ closedBox ∨ preHeight (v 1) ∉ Ioo (29 / 200 : ℝ) (579 / 200)) :
    (unitViewed l r).restrict U =
      ((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict U := by
  refine Prod.ext (Set.ext fun d ↦ ?_) ?_
  swap
  · refine Eq.trans (b := ∅) (eq_empty_of_forall_notMem ?_) (eq_empty_of_forall_notMem ?_).symm
    · rintro c ⟨hc, q, hq⟩
      rcases hU _ hq with h | h
      · exact h (coupons_unit_subset_box l r hc q)
      · rw [coupons_unitViewed, mem_singleton_iff] at hc
        subst hc
        exact h (outerSquare_height r l q)
    · rintro c ⟨hc, -⟩
      simp [RibbonPicture.map, RibbonPicture.coupons, coupons_cylinderPicture r l] at hc
  refine Iff.trans ?_ (mem_ribbons_cylinder_ends r l hU).symm
  constructor
  · rintro ⟨hd, hin⟩
    refine ⟨hin, ?_⟩
    rcases (mem_ribbons_unitViewed l r).1 hd with ⟨q, t, ht, a, ha, rfl⟩ | ⟨t, ht, a, ha, rfl⟩
    · set z := movedCurve false l 0 0 q.1.1 t 2
      have hz : z ∉ Ioo (29 / 200 : ℝ) (579 / 200) := fun h ↦ by
        rcases hU _ hin with h' | h'
        · exact h' ((viewedCurve_mem_closedBox false l 0 0 ht).2
            ⟨by linarith [h.1], by linarith [h.2]⟩)
        · refine h' ?_
          show preHeight (viewedCurve false l 0 0 q.1.1 t 1) ∈ _
          rwa [viewedCurve_one, preHeight_viewY]
      rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
      · obtain ⟨i, m, hqe, hm, ρ, hρ, a', ha', ez, e⟩ := band_point_bottom r q.1.2 ht h ha
        obtain rfl : i = 0 := endBand_shell_iff.1 (hqe ▸ q.2)
        refine ⟨m, by simpa [holeDegrees] using hm, innerStretch ρ, a', ha', .inl ⟨?_, ?_, ?_⟩⟩
        · exact innerStretch_ends.1 ▸ strictMono_innerStretch.monotone hρ.1
        · exact ez ▸ h
        · exact e.trans (by simp [holeDegrees])
      · obtain ⟨m, hm, ρ, hρ, -, a', ha', ez, e⟩ := band_point_top r q.1.2 ht h ha
        refine ⟨m, by simpa using hm, outerStretch ρ, a', ha', .inr ⟨?_, ez ▸ h, ?_⟩⟩
        · refine outerStretch_ends.2 ▸ strictMono_outerStretch.monotone ?_
          obtain rfl | rfl | rfl := fin_three m <;> simp [endRange] at hρ <;> exact hρ.2
        · exact e.trans (by simp)
    · exfalso
      rcases hU _ hin with h | h
      · exact h (viewedMove_holeArc_mem_box ht).1
      · refine h ?_
        obtain ⟨-, h1, h2⟩ := holeArc_bounds ht
        show preHeight (viewedMove false (holeArc t) 1) ∈ _
        rw [viewedMove_holeArc ht]
        simp [preHeight_viewY]
        constructor <;> linarith
  · rintro ⟨hin, m, hm, g, a, ha, ⟨h0, h1, rfl⟩ | ⟨h0, h1, rfl⟩⟩
    · obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 57 / 200 by norm_num)
        continuous_innerStretch.continuousOn (show g ∈ Icc _ _ from ⟨innerStretch_ends.1 ▸ h0, by
          rw [innerStretch_ends.2]
          obtain rfl | rfl | rfl := fin_three m <;> simp at h1 <;> linarith⟩)
      obtain ⟨t, ht, a', ha', e⟩ := exists_endBand_spokePoint r false (k := l) (l := 0) (p := 0)
        0 m hρ ha
      have hq : bandDegree false l 0 0 (endBand false 0 m) ≠ 0 :=
        (endBand_degree_colour false l 0 0 r 0 m).1.2 (by simpa [holeDegrees] using hm)
      refine ⟨(mem_ribbons_unitViewed l r).2 (.inl
        ⟨⟨⟨_, hq⟩, endBand_shell_iff.2 rfl⟩, t, ht, a', ha', ?_⟩), hin⟩
      exact (by simp [holeDegrees] : spokePoint r (nestCentre 0) l m (innerStretch ρ) a =
        spokePoint r (nestCentre 0) (holeDegrees l 0 0 0) m (innerStretch ρ) a).trans e
    · obtain ⟨hlow, h4⟩ := outerStretch_ends
      have hg : 11 / 4 ≤ g := by obtain rfl | rfl | rfl := fin_three m <;> simp at h1 <;> linarith
      obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Icc (show (11 / 4 : ℝ) ≤ 4 by norm_num)
        continuous_outerStretch.continuousOn (show g ∈ Icc _ _ from
          ⟨by rw [hlow _ (by norm_num) (by norm_num)]; exact hg, h4 ▸ h0⟩)
      have hside : m ≠ 1 → 193 / 50 < ρ := fun hm1 ↦ lt_of_not_ge fun h ↦ by
        have := (hlow ρ (by linarith [hρ.1]) (h.trans (by norm_num))) ▸ h1
        obtain rfl | rfl | rfl := fin_three m <;> simp at this hm1 <;> linarith
      have hρ' : ρ ∈ endRange 2 m := by
        obtain rfl | rfl | rfl := fin_three m
        exacts [⟨(hside (by decide)).le, hρ.2⟩, hρ, ⟨(hside (by decide)).le, hρ.2⟩]
      have hor : 77 / 20 < ρ ∨ m = 1 ∧ 11 / 4 ≤ ρ :=
        (em (m = 1)).elim (fun h ↦ .inr ⟨h, hρ.1⟩) fun h ↦ .inl (by linarith [hside h])
      obtain ⟨t, ht, a', ha', e⟩ := exists_outerEndBand_spokePoint r false (k := l) (l := 0)
        (p := 0) hρ' hor ha
      have hq : bandDegree false l 0 0 (outerEndBand m) ≠ 0 :=
        (outerEndBand_degree_colour false l 0 0 r m).1.2 (by simpa using hm)
      refine ⟨(mem_ribbons_unitViewed l r).2 (.inl
        ⟨⟨⟨_, hq⟩, fun i ↦ by simp [outerEndBand]⟩, t, ht, a', ha', ?_⟩), hin⟩
      exact (by simp : spokePoint r 0 l m (outerStretch ρ) a =
        spokePoint r 0 (l + 0 + 0) m (outerStretch ρ) a).trans e

/-- Off the cube the pants with the ball and the moved cylinder are equal. -/
theorem restrict_compl_box_unit_eq :
    (unitViewed l r).restrict closedBoxᶜ =
      ((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict closedBoxᶜ :=
  restrict_unit_ends_eq r l fun _ h ↦ .inl h

variable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4000)

include hδ hδ' in
private theorem restrict_column_end_eq {a b : ℝ} (hab : -(1 + δ) ≤ a ∧ b ≤ 1 + δ)
    (h : b ≤ -1 ∨ 1 ≤ a) :
    ((unitViewed l r).restrict (columnBox (-(1 + δ)) (1 + δ))).restrict (columnBox a b) =
      (((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))).restrict
          (columnBox (-(1 + δ)) (1 + δ))).restrict (columnBox a b) := by
  have hsub : columnBox a b ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    Skein.columnBox_subset hab.1 hab.2
  rw [RibbonPicture.restrict_restrict _ hsub, RibbonPicture.restrict_restrict _ hsub]
  refine restrict_unit_ends_eq r l fun v hv ↦ .inr fun hz ↦ ?_
  obtain ⟨-, -, h1, h2⟩ := hv
  simp only [preHeight, mem_Ioo] at hz
  rcases h with h | h <;> linarith [hz.1, hz.2]

include hδ hδ' in
/-- Below the cube the heads of the pants with the ball stand upright. -/
theorem isStraightRow_unit_heads :
    IsStraightRow ((unitViewed l r).restrict (columnBox (-(1 + δ)) (1 + δ))) (unitEnds r l)
      (rowPlace r (cylinderMarks l) headPlace (map_markTip_cylinder r l)) (-(1 + δ)) (-1) :=
  (isStraightRow_cylinder_heads r l hδ hδ').congr
    (restrict_column_end_eq r l hδ hδ' ⟨le_rfl, by linarith⟩ (.inl le_rfl))

include hδ hδ' in
/-- Above the cube the feet of the pants with the ball stand upright. -/
theorem isStraightRow_unit_feet :
    IsStraightRow ((unitViewed l r).restrict (columnBox (-(1 + δ)) (1 + δ))) (unitEnds r l)
      (rowPlace r (cylinderMarks l) (fun m ↦ footPlace (0, m)) (map_markTip_cylinder r l))
      1 (1 + δ) :=
  (isStraightRow_cylinder_feet r l hδ hδ').congr
    (restrict_column_end_eq r l hδ hδ' ⟨by linarith, le_rfl⟩ (.inr le_rfl))

end Canon.RoundPants

end
