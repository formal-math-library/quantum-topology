import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkStar
import Canon.TangleGeneral.Higher.Proofs.Birth.SpanMargins

/-!
# The shift of the flattening which shrinks the span

Flattening by `a` about the profile less a shift `e` has on the axis the profile plus `a` times
`e`.  For `e` the rise of the shrink divided by the full magnification these are the profiles on
the straight line to the cubic.  So with magnifications above the flattening of the shrink the
shifted profile stays inside the outer levels, and at every magnification up to the full one the
fold stays off the intervals of the axis over the window and takes the levels of the last time
rising.

## Main definitions

* `TangleGeneral.Higher.shrinkShift C S δ Λ`: the shift.

## Main results

* `TangleGeneral.Higher.profile_add_mul_shrinkShift`: the profiles on the way.
* `TangleGeneral.Higher.profile_sub_shrinkShift_mem`: the levels.
* `TangleGeneral.Higher.shrunkStarProfile_avoid`, `shrunkStarProfile_rise`: the fold on the way.
* `TangleGeneral.Higher.second_shrinkShift_mem_uIcc`: the second derivatives.
-/

open Set HigherBord CobordismLow
open CobordismLow.Sites (lowerLevel upperLevel isLevel_lowerLevel isLevel_upperLevel)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ} {k : Fin 2 → ℕ} {D : MovingGrid (ExtSimplex l) k}
  (C : StarProfile D) (S δ Λ : (Fin (l + 1) → ℝ) → ℝ)

/-- **The shift**: the rise of the shrink at time one over the magnification. -/
def shrinkShift (z : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  (shrunkProfile (profileFunction C) S (levelReach D) δ (z.1, z.2, 1) - profileFunction C z) /
    Λ z.2

variable {C S δ Λ}

/-- **The profiles on the way**: a magnification `a` reaches the time `a / Λ`. -/
theorem profile_add_mul_shrinkShift (a X : ℝ) (w : Fin (l + 1) → ℝ) :
    profileFunction C (X, w) + a * shrinkShift C S δ Λ (X, w) =
      shrunkProfile (profileFunction C) S (levelReach D) δ (X, w, a / Λ w) := by
  simp only [shrinkShift, shrunkProfile]
  ring

variable (hC : IsSmoothProfile C.profile)
  (hlo : ∀ j, ExtSimplex.IsSmooth (D.lo 1 j)) (hhi : ∀ j, ExtSimplex.IsSmooth (D.hi 1 j))
  (h : IsShrinkRoom (profileFunction C) (pointValue C.straightStart) (pointValue C.straightEnd)
    S (levelReach D) δ)

section Room

include hC hlo hhi h

/-- The shift is smooth. -/
theorem contDiff_shrinkShift (hΛ : ContDiff ℝ ∞ Λ) (hΛ₀ : ∀ w, Λ w ≠ 0) :
    ContDiff ℝ ∞ (shrinkShift C S δ Λ) :=
  ((h.contDiff_shrunkProfile.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).sub
    (isTiltRoom_starProfile C hC hlo hhi).smooth).div (hΛ.comp contDiff_snd) fun z ↦ hΛ₀ z.2

/-- **The shifted profile is inside the outer levels** over the span when the magnification is
above the flattening of the shrink. -/
theorem profile_sub_shrinkShift_mem {w : Fin (l + 1) → ℝ} {X : ℝ}
    (hX : X ∈ Icc (pointValue C.spanStart w) (pointValue C.spanEnd w))
    (hΛ : shrinkFlattening (profileFunction C) S (levelReach D) (pointValue C.spanStart)
      (pointValue C.spanEnd) (pointValue (D.lo 1 0)) (pointValue (D.hi 1 (Fin.last _))) w < Λ w) :
    profileFunction C (X, w) - shrinkShift C S δ Λ (X, w) ∈
      Ioo (pointValue (D.lo 1 0) w) (pointValue (D.hi 1 (Fin.last _)) w) := by
  have hT := isTiltRoom_starProfile C hC hlo hhi
  obtain ⟨g₀, g₁⟩ := hT.value_mem_levels hX
  obtain ⟨r₀, r₁⟩ := h.abs_rise_le_flattening hT (hT.outer_left w) (hT.outer_right w)
    (right_mem_Icc.2 zero_le_one) hX
  have hΛ₀ : 0 < Λ w := lt_of_le_of_lt
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans r₀) (sub_pos.2 g₀)) hΛ
  have e₀ := r₀.trans_lt (mul_lt_mul_of_pos_right hΛ (sub_pos.2 g₀))
  have e₁ := r₁.trans_lt (mul_lt_mul_of_pos_right hΛ (sub_pos.2 g₁))
  simp only [shrinkShift]
  rw [abs_lt] at e₀ e₁
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ hΛ₀]
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hΛ₀]
    linarith

end Room

section Fold

variable {s : ExtSimplex l} {X : ℝ}
include hC hlo hhi h

omit hC hlo hhi h in
/-- Before the straight part the fold is below the window and rises. -/
theorem profile_le_of_le_straightStart (hX : X ∈ C.foldSet s) (hle : X ≤ C.straightStart s) :
    C.profile (X, s) ≤ C.squeezedGrid.lo 1 0 s ∧ 0 < deriv (fun Y ↦ C.profile (Y, s)) X := by
  have hv : C.profile (X, s) ≤ lowerLevel D (1 / 3) s := by
    rcases hle.eq_or_lt with rfl | hlt
    · exact (C.lowerPoint_spec _ _ s).2.le
    · exact ((C.star.lt_levelPoint_iff C.smooth (isLevel_lowerLevel (by norm_num) (by norm_num))
        hX).2 hlt).le
  refine ⟨hv, C.star.rise s 0 _ ⟨(C.star.subset s hX 1).1, hv.trans_lt ?_⟩ X hX rfl⟩
  have := D.lo_lt_hi 1 0 s
  show D.lo 1 0 s + (1 / 3) * (D.hi 1 0 s - D.lo 1 0 s) < D.hi 1 0 s
  linarith

omit hC hlo hhi h in
/-- After the straight part the fold is above the window and rises. -/
theorem le_profile_of_straightEnd_le (hX : X ∈ C.foldSet s) (hle : C.straightEnd s ≤ X) :
    C.squeezedGrid.hi 1 (Fin.last _) s ≤ C.profile (X, s) ∧
      0 < deriv (fun Y ↦ C.profile (Y, s)) X := by
  have hv : upperLevel D (1 / 3) s ≤ C.profile (X, s) := not_lt.1 fun hlt ↦
    hle.not_gt ((C.star.lt_levelPoint_iff C.smooth (isLevel_upperLevel (by norm_num) (by norm_num))
      hX).1 hlt)
  refine ⟨hv, C.star.rise s (Fin.last _) _ ⟨lt_of_lt_of_le ?_ hv, (C.star.subset s hX 1).2⟩
    X hX rfl⟩
  have := D.lo_lt_hi 1 (Fin.last _) s
  show D.lo 1 (Fin.last _) s <
    D.hi 1 (Fin.last _) s - (1 / 3) * (D.hi 1 (Fin.last _) s - D.lo 1 (Fin.last _) s)
  linarith

/-- Outside the straight part the fold stays out of the window on the way, rising. -/
theorem shrunkStarProfile_outside {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hX : X ∈ C.foldSet s) :
    (X ≤ C.straightStart s →
      shrunkStarProfile C S δ (fun _ ↦ t) (X, s) ≤ C.squeezedGrid.lo 1 0 s ∧
        0 < deriv (fun Y ↦ shrunkStarProfile C S δ (fun _ ↦ t) (Y, s)) X) ∧
    (C.straightEnd s ≤ X →
      C.squeezedGrid.hi 1 (Fin.last _) s ≤ shrunkStarProfile C S δ (fun _ ↦ t) (X, s) ∧
        0 < deriv (fun Y ↦ shrunkStarProfile C S δ (fun _ ↦ t) (Y, s)) X) := by
  obtain ⟨g₀, g₁⟩ := inflection_mem_levels C S δ hC hlo hhi h s.1
  simp only [pointValue_val] at g₀ g₁
  have hlev : D.lo 1 0 s < C.squeezedGrid.lo 1 0 s ∧
      C.squeezedGrid.hi 1 (Fin.last _) s < D.hi 1 (Fin.last _) s := by
    rw [show C.squeezedGrid.lo 1 0 s = D.lo 1 0 s + (1 / 3) * (D.hi 1 0 s - D.lo 1 0 s) from rfl,
      show C.squeezedGrid.hi 1 (Fin.last _) s = D.hi 1 (Fin.last _) s -
        (1 / 3) * (D.hi 1 (Fin.last _) s - D.lo 1 (Fin.last _) s) from rfl]
    have := D.lo_lt_hi 1 0 s
    have := D.lo_lt_hi 1 (Fin.last _) s
    constructor <;> linarith
  have hg : profileFunction C (X, s.1) = C.profile (X, s) := by
    simp [profileFunction, simplexPoint_val]
  have hd : deriv (fun Y ↦ profileFunction C (Y, s.1)) X =
      deriv (fun Y ↦ C.profile (Y, s)) X := by simp [profileFunction, simplexPoint_val]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨v₁, v₂⟩ := profile_le_of_le_straightStart hX hle
    refine h.shrunkProfile_left (w := s.1) ht (by simpa using hle) (hg ▸ v₁) (hd ▸ v₂) ?_
    simp only [levelReach, pointValue_val]
    linarith
  · obtain ⟨v₁, v₂⟩ := le_profile_of_straightEnd_le hX hle
    refine h.shrunkProfile_right (w := s.1) ht (by simpa using hle) (hg ▸ v₁) (hd ▸ v₂) ?_
    simp only [levelReach, pointValue_val]
    linarith

/-- **The fold stays off the intervals of the axis over the window** on the way. -/
theorem shrunkStarProfile_avoid {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hX : X ∈ C.foldSet s)
    {j : Fin (k 0 + 1)} (hj : X ∈ Icc (C.squeezedGrid.lo 0 j s) (C.squeezedGrid.hi 0 j s)) :
    shrunkStarProfile C S δ (fun _ ↦ t) (X, s) ∉
      Ioo (C.squeezedGrid.lo 1 0 s) (C.squeezedGrid.hi 1 (Fin.last _) s) := fun hv ↦ by
  obtain ⟨hl, hr⟩ := shrunkStarProfile_outside hC hlo hhi h ht hX
  rcases C.isStraightFold_squeeze.first s j with e | e
  · exact ((hl (hj.2.trans e)).1).not_gt hv.1
  · exact ((hr (e.trans hj.1)).1).not_gt hv.2

/-- **The levels of the last time are taken rising** on the way. -/
theorem shrunkStarProfile_rise {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hX : X ∈ C.foldSet s)
    {j : Fin (k 1 + 1)} (hj : shrunkStarProfile C S δ (fun _ ↦ t) (X, s) ∈
      Icc (C.squeezedGrid.lo 1 j s) (C.squeezedGrid.hi 1 j s)) :
    0 < deriv (fun Y ↦ shrunkStarProfile C S δ (fun _ ↦ t) (Y, s)) X := by
  obtain ⟨hl, hr⟩ := shrunkStarProfile_outside hC hlo hhi h ht hX
  by_cases h₁ : X ≤ C.straightStart s
  · exact (hl h₁).2
  by_cases h₂ : C.straightEnd s ≤ X
  · exact (hr h₂).2
  exact (isStraightFold_shrunkStarProfile C S δ hC hlo hhi h (τ := fun _ ↦ t) contDiff_const
    fun _ ↦ ht).rise s X ⟨(not_le.1 h₁).le, (not_le.1 h₂).le⟩ j hj

end Fold

include h in
/-- **The second derivative of the shifted profile lies between zero and the magnified one**
where the full magnification takes the third derivative above that of the cubic. -/
theorem second_shrinkShift_mem_uIcc {w : Fin (l + 1) → ℝ} {a X : ℝ} (ha : 0 ≤ a)
    (hle : a ≤ Λ w)
    (hΛ : ∀ Y ∈ uIcc (spanInflection (profileFunction C) w) X,
      24 * levelReach D w / S w ^ 3 ≤
        Λ w * iteratedDeriv 3 (fun Z ↦ profileFunction C (Z, w)) Y) :
    deriv (deriv fun Y ↦ profileFunction C (Y, w) + a * shrinkShift C S δ Λ (Y, w)) X ∈
      uIcc 0 ((1 + a) * deriv (deriv fun Y ↦ profileFunction C (Y, w)) X) := by
  simp only [profile_add_mul_shrinkShift]
  have ht : a / Λ w ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha (ha.trans hle), div_le_one_of_le₀ hle (ha.trans hle)⟩
  refine h.second_mem_uIcc ht fun Y hY ↦ ?_
  have h₃ := h.third Y w
  rcases eq_or_lt_of_le (ha.trans hle) with e | e
  · obtain rfl : a = 0 := le_antisymm (hle.trans e.symm.le) ha
    simp
  calc a / Λ w * (24 * levelReach D w / S w ^ 3)
      ≤ a / Λ w * (Λ w * iteratedDeriv 3 (fun Z ↦ profileFunction C (Z, w)) Y) :=
        mul_le_mul_of_nonneg_left (hΛ Y hY) ht.1
    _ = a * iteratedDeriv 3 (fun Z ↦ profileFunction C (Z, w)) Y := by
        rw [← mul_assoc, div_mul_cancel₀ _ e.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht.1) h₃.le

end TangleGeneral.Higher
