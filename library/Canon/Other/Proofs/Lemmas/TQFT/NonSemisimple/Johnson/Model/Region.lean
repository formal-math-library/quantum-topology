import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.LayoutOrder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Surface

/-!
# Inside and outside the model handlebody

In the coordinates of drawings a point of the plane of the holes is inside exactly off the holes and
within the rim, a point deeper than the root of the edge is outside, and over the flat part of the
top sheet only the depth matters. The legs of the model graph keep inside.

## Main results

* `Canon.JohnsonModel.spaceLevel_neg_of_inDisc`, `Canon.JohnsonModel.spaceLevel_pos_of_edge_lt`
* `Canon.JohnsonModel.Layout.inDisc_leg`
-/

noncomputable section

open Real Set

namespace Canon.JohnsonModel

open HandlebodyProfile
open StandardSurface (holeAbscissa arcMiddle rim Space)

/-- A point of the plane of the drawing within the rim and off the holes. -/
def InDisc (g : ℕ) (X h : ℝ) : Prop :=
  X ^ 2 + h ^ 2 < (3 * (g : ℝ) + 2) ^ 2 ∧ ∀ i < g, 1 < (h - holeAbscissa i) ^ 2 + X ^ 2

variable {g : ℕ}

lemma factor_turn_symm_none (p : Space) :
    factor g none (turn.symm p) = (3 * (g : ℝ) + 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2) := by
  simp [factor, turn_symm_apply]
  ring

lemma factor_turn_symm_some (i : Fin g) (p : Space) :
    factor g (some i) (turn.symm p) = (p 1 - holeAbscissa i) ^ 2 + p 0 ^ 2 - 1 := by
  simp [factor, turn_symm_apply, holeAbscissa]

/-- Points of the plane of the holes within the rim and off the holes are inside. -/
theorem spaceLevel_neg_of_inDisc {p : Space} (hp : InDisc g (p 0) (p 1)) (hz : p 2 = 0) :
    spaceLevel g p < 0 := by
  have h2 : turn.symm p 2 = p 2 := by simp [turn_symm_apply]
  simp only [spaceLevel, rounded, h2, hz, zero_pow two_ne_zero, sub_zero, neg_lt_zero]
  refine profile_pos_iff.2 fun k => ?_
  cases k with
  | none => rw [factor_turn_symm_none]; linarith [hp.1]
  | some i => rw [factor_turn_symm_some]; linarith [hp.2 i i.2]

/-- Points deeper than the root of the edge are outside. -/
theorem spaceLevel_pos_of_edge_lt {p : Space} (hz : edge < p 2 ^ 2) : 0 < spaceLevel g p := by
  have h2 : turn.symm p 2 = p 2 := by simp [turn_symm_apply]
  simp only [spaceLevel, rounded, h2]
  linarith [profile_le_edge g (turn.symm p)]

/-- Points over the inside of a hole are outside. -/
theorem spaceLevel_pos_of_hole {p : Space} {i : ℕ} (hi : i < g)
    (h : (p 1 - holeAbscissa i) ^ 2 + p 0 ^ 2 < 1) : 0 < spaceLevel g p := by
  simp only [spaceLevel, rounded, neg_sub]
  by_contra hn
  have := factor_nonneg (q := turn.symm p)
    (le_trans (sq_nonneg (turn.symm p 2)) (by linarith [not_lt.1 hn])) (some ⟨i, hi⟩)
  rw [factor_turn_symm_some] at this
  linarith

/-- Points beyond the rim are outside. -/
theorem spaceLevel_pos_of_rim {p : Space} (h : (3 * (g : ℝ) + 2) ^ 2 < p 0 ^ 2 + p 1 ^ 2) :
    0 < spaceLevel g p := by
  simp only [spaceLevel, rounded, neg_sub]
  by_contra hn
  have := factor_nonneg (q := turn.symm p)
    (le_trans (sq_nonneg (turn.symm p 2)) (by linarith [not_lt.1 hn])) none
  rw [factor_turn_symm_none] at this
  linarith

/-- Over the flat part of the top sheet only the depth matters. -/
theorem spaceLevel_eq_of_far {p : Space}
    (hrim : p 0 ^ 2 + p 1 ^ 2 + 1 / 2 ≤ (3 * (g : ℝ) + 2) ^ 2)
    (hhole : ∀ i < g, 3 / 2 ≤ (p 1 - holeAbscissa i) ^ 2 + p 0 ^ 2) :
    spaceLevel g p = p 2 ^ 2 - edge := by
  have h2 : turn.symm p 2 = p 2 := by simp [turn_symm_apply]
  simp only [spaceLevel, rounded, h2, neg_sub]
  rw [profile_eq_edge fun k => ?_]
  cases k with
  | none => rw [factor_turn_symm_none]; linarith
  | some i => rw [factor_turn_symm_some]; linarith [hhole i i.2]

lemma edge_lt_one : edge < 1 := by
  have h : ∀ t : ℝ, expNegInvGlue t < 1 := fun t => by
    unfold expNegInvGlue
    split_ifs with ht
    · exact one_pos
    · exact Real.exp_lt_one_iff.2 (neg_neg_of_pos (inv_pos.2 (not_le.1 ht)))
  exact h _

namespace Layout

lemma depth_pos : 0 < depth := mul_pos two_pos (Real.sqrt_pos.2 edge_pos)

lemma depth_lt_two : depth < 2 := by
  have : √edge < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using edge_lt_one)
  unfold depth
  linarith

lemma edge_lt_depth_sq : edge < depth ^ 2 := by
  rw [depth, mul_pow, Real.sq_sqrt edge_pos.le]
  linarith [edge_pos]

variable (l : Layout) {i : ℕ} {h : ℝ}

lemma rim_sq_of_le (hlo : -1 ≤ h) (hhi : h ≤ 3 * (l.genus : ℝ) + 152 / 100) :
    4 + h ^ 2 < (3 * (l.genus : ℝ) + 2) ^ 2 := by
  have : (1 : ℝ) ≤ l.genus := by exact_mod_cast Nat.one_le_iff_ne_zero.2 l.pair_lt.ne_bot
  nlinarith

/-- A point in the strip of the legs is in the disc with holes if it is beside or off the holes. -/
lemma inDisc_of_strip {X : ℝ} (hlo : -1 ≤ h) (hhi : h ≤ 3 * (l.genus : ℝ) + 152 / 100)
    (hX : X ∈ Icc (-2 : ℝ) (3 / 2 + 1 / 100))
    (hhole : ∀ j < l.genus, 1 < |h - holeAbscissa j| ∨ 1 < |X|) : InDisc l.genus X h := by
  refine ⟨?_, fun j hj => ?_⟩
  · nlinarith [l.rim_sq_of_le hlo hhi, hX.1, hX.2]
  · rcases hhole j hj with h1 | h1 <;>
      · have := (one_lt_sq_iff_one_lt_abs _).2 h1
        nlinarith [sq_nonneg X, sq_nonneg (h - holeAbscissa j)]

/-- The legs of a hole run within the rim and off the holes. -/
theorem inDisc_leg (hi : i < l.genus) (s : Bool) (hlo : -1 ≤ h)
    (hhi : h ≤ 3 * (l.genus : ℝ) + 152 / 100) : InDisc l.genus (l.leg i s h) h := by
  have hfar : ∀ j, |h - holeAbscissa j| ≤ 1 → -(3 / 10) ≤ h ∧
      (j ≠ i → 14 / 10 ≤ |h - holeAbscissa i|) := fun j hj => by
    obtain ⟨h1, h2⟩ := abs_le.1 hj
    refine ⟨by linarith [three_le_holeAbscissa j], fun hne => ?_⟩
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact le_abs.2 (.inr (by linarith [holeAbscissa_add_three_le h']))
    · exact le_abs.2 (.inl (by linarith [holeAbscissa_add_three_le h']))
  have hside : ∀ j, |h - holeAbscissa j| ≤ 1 → 1 < |l.leg i s h| := fun j hj => by
    obtain ⟨h3, hne⟩ := hfar j hj
    cases s with
    | false => exact lt_abs.2 (.inr (by
        show 1 < -l.leftLeg i h
        linarith [l.leftLeg_lt hi fun _ => h3]))
    | true =>
      show 1 < |l.rightLeg i h|
      rcases eq_or_ne j i with rfl | hji
      · rw [l.rightLeg_of_window (hj.trans (by norm_num))]
        exact lt_abs.2 (.inl (by linarith [(l.rightPath_mem hi (h := h)).1]))
      · rw [l.rightLeg_of_swing_zero (hne hji)]
        exact lt_abs.2 (.inr (by linarith [l.base_lt hi (s := true) fun _ => h3]))
  rcases l.leg_mem_disc hi s (h := h) with hX | ⟨hd, hX⟩
  · exact l.inDisc_of_strip hlo hhi (Ioo_subset_Icc_self hX)
      fun j _ => (le_or_gt |h - holeAbscissa j| 1).symm.imp id (hside j)
  · obtain ⟨h1, h2⟩ := arcMiddle_mem hi hd
    have hpos : 0 < (3 * (l.genus : ℝ) + 2) ^ 2 - h ^ 2 := by
      linarith [l.rim_sq_of_le hlo hhi]
    refine ⟨?_, fun j _ => ?_⟩
    · have hr : rim l.genus h ^ 2 = (3 * (l.genus : ℝ) + 2) ^ 2 - h ^ 2 := Real.sq_sqrt hpos.le
      have hlt : max 2 (arcMiddle l.genus i h) < rim l.genus h :=
        max_lt ((Real.lt_sqrt (by norm_num)).2 (by linarith [l.rim_sq_of_le hlo hhi])) h2
      have := (hX.trans_lt hlt)
      nlinarith [sq_abs (l.leg i s h), abs_nonneg (l.leg i s h)]
    · rcases le_or_gt |h - holeAbscissa j| 1 with hj | hj
      · have := (one_lt_sq_iff_one_lt_abs _).2 (hside j hj)
        nlinarith [sq_nonneg (h - holeAbscissa j)]
      · have := (one_lt_sq_iff_one_lt_abs _).2 hj
        nlinarith [sq_nonneg (l.leg i s h)]

end Layout

end Canon.JohnsonModel

end
