import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndLabels
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Member

/-!
# The vertical parts of the stages

Without a line part a stage is vertical beyond two, where its height has the sign of the
parameter, and on the zigzag also where the height is within one, in the three branches.  Where a
stage is vertical and steep its turning vectors span the lines of those of the labels of the ends.

## Main definitions

* `TangleGeneral.DimensionOne.StageData.IsVerticalAt`: vertical and steep on the side of an end.

## Main results

* `TangleGeneral.DimensionOne.exists_zigHeight_branch`, `exists_branch_of_zigHeight`: the three
  branches of the zigzag within one.
* `TangleGeneral.DimensionOne.ZigStage.exists_height_eq`: every height is attained.
* `TangleGeneral.DimensionOne.StageData.IsVerticalAt.normalPlane_line`: the planes.
-/

open Real Set TangleGeneral.Generation HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

/-- Beyond two the ramp is constant. -/
theorem deriv_birthAcross_eq_zero {τ : ℝ} (h : 2 ≤ |τ|) : deriv birthAcross τ = 0 := by
  rcases le_abs'.1 h with h | h
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [birthAcross, smoothTransition.zero_of_nonpos (show (τ + 2) / 4 ≤ 0 by linarith)]
    linarith [smoothTransition.nonneg ((x + 2) / 4)]
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [birthAcross, smoothTransition.one_of_one_le (show 1 ≤ (τ + 2) / 4 by linarith)]
    linarith [smoothTransition.le_one ((x + 2) / 4)]

/-- **Where the height of the zigzag is within one it is in one of three vertical branches**, the
middle one falling and the outer ones rising, all steeply. -/
theorem exists_zigHeight_branch {τ : ℝ} (h : |zigHeight τ| ≤ 1) :
    ∃ j : Fin 3, zigAcross τ = ![-(1 / 2), 0, 1 / 2] j ∧ deriv zigAcross τ = 0 ∧
      2 ≤ signOf (decide (j ≠ 1)) * zigHeightSlope τ := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rcases (show τ ≤ -(5 / 4) ∨ |τ| ≤ 1 / 4 ∨ 5 / 4 ≤ τ by
    by_contra hn
    simp only [not_or, not_le] at hn
    obtain ⟨hn₁, hn₂, hn₃⟩ := hn
    rcases lt_abs.1 hn₂ with hn₂ | hn₂
    · rw [zigHeight_of_ge (by linarith)] at h₁ h₂
      nlinarith [mul_pos (show 0 < τ - 1 / 4 by linarith) (sub_pos.2 hn₃)]
    · rw [zigHeight_of_le (by linarith)] at h₁ h₂
      nlinarith [mul_pos (show 0 < -τ - 1 / 4 by linarith) (sub_pos.2 hn₁)]) with hτ | hτ | hτ
  · refine ⟨0, ?_, deriv_zigAcross_eq_zero ((show (1 / 2 : ℝ) ≤ -(τ + 3 / 4) by linarith).trans
      (neg_le_abs _)) ((show (1 / 2 : ℝ) ≤ -(τ - 3 / 4) by linarith).trans (neg_le_abs _)), ?_⟩
    · simp [zigAcross, bend_of_le_neg_half (τ := τ + 3 / 4) (by linarith),
        bend_of_le_neg_half (τ := τ - 3 / 4) (by linarith)]
    · rw [zigHeightSlope_of_abs (by rw [abs_of_neg (by linarith)]; linarith),
        abs_of_neg (by linarith)]
      simp [signOf]
      linarith
  · obtain ⟨hτ₁, hτ₂⟩ := abs_le.1 hτ
    refine ⟨1, ?_, deriv_zigAcross_eq_zero ((show (1 / 2 : ℝ) ≤ τ + 3 / 4 by linarith).trans
      (le_abs_self _)) ((show (1 / 2 : ℝ) ≤ -(τ - 3 / 4) by linarith).trans (neg_le_abs _)), ?_⟩
    · simp [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith),
        bend_of_le_neg_half (τ := τ - 3 / 4) (by linarith)]
    · rcases le_or_gt |τ| (1 / 8) with h₈ | h₈
      · have := zigHeightSlope_le h₈
        simp [signOf]
        linarith
      · rw [zigHeightSlope_of_abs h₈.le]
        simp [signOf]
        linarith
  · refine ⟨2, ?_, deriv_zigAcross_eq_zero ((show (1 / 2 : ℝ) ≤ τ + 3 / 4 by linarith).trans
      (le_abs_self _)) ((show (1 / 2 : ℝ) ≤ τ - 3 / 4 by linarith).trans (le_abs_self _)), ?_⟩
    · simp [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith),
        bend_of_half_le (τ := τ - 3 / 4) (by linarith)]
    · rw [zigHeightSlope_of_abs (by rw [abs_of_pos (by linarith)]; linarith),
        abs_of_pos (by linarith)]
      simp [signOf]
      linarith

/-- **Each branch attains every height within one.** -/
theorem exists_branch_of_zigHeight {y : ℝ} (hy : |y| ≤ 1) (j : Fin 3) :
    ∃ τ, zigHeight τ = y ∧ zigAcross τ = ![-(1 / 2), 0, 1 / 2] j := by
  have hc : Continuous zigHeight := by
    have := contDiff_zigStep.continuous
    unfold zigHeight
    fun_prop
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  match j with
  | 0 =>
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc (show (-4 : ℝ) ≤ -(5 / 4) by norm_num)
      hc.continuousOn (show y ∈ Icc (zigHeight (-4)) (zigHeight (-(5 / 4))) by
        rw [zigHeight_of_le (by norm_num), zigHeight_of_le (by norm_num)]
        constructor <;> norm_num <;> linarith)
    exact ⟨τ, e, by simp [zigAcross, bend_of_le_neg_half (τ := τ + 3 / 4) (by linarith [hτ.2]),
      bend_of_le_neg_half (τ := τ - 3 / 4) (by linarith [hτ.2])]⟩
  | 1 =>
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc' (show (-(1 / 4) : ℝ) ≤ 1 / 4 by norm_num)
      hc.continuousOn (show y ∈ Icc (zigHeight (1 / 4)) (zigHeight (-(1 / 4))) by
        rw [zigHeight_of_ge (by norm_num), zigHeight_of_le (by norm_num)]
        constructor <;> norm_num <;> linarith)
    exact ⟨τ, e, by simp [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith [hτ.1]),
      bend_of_le_neg_half (τ := τ - 3 / 4) (by linarith [hτ.2])]⟩
  | 2 =>
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc (show (5 / 4 : ℝ) ≤ 4 by norm_num)
      hc.continuousOn (show y ∈ Icc (zigHeight (5 / 4)) (zigHeight 4) by
        rw [zigHeight_of_ge (by norm_num), zigHeight_of_ge (by norm_num)]
        constructor <;> norm_num <;> linarith)
    exact ⟨τ, e, by simp [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith [hτ.1]),
      bend_of_half_le (τ := τ - 3 / 4) (by linarith [hτ.1])]⟩

namespace ZigStage

variable (Z : ZigStage)

/-- **Beyond two the height has the sign of the parameter and rises steeply.** -/
theorem outer_branch {τ : ℝ} (h : 2 ≤ |τ|) :
    0 < τ * Z.height τ ∧ 2 ≤ zigSlope Z.mix Z.centre Z.factor τ := by
  obtain ⟨h₀, h₁⟩ := Z.isParams.mem
  have hs : 4 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
  have hc := Z.isParams.centre.2
  have ha := Z.isParams.factor.1
  constructor
  · have e₁ : 0 < τ * zigHeight τ := by
      rcases le_abs'.1 h with h | h
      · rw [zigHeight_of_le (by linarith)]
        exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
      · rw [zigHeight_of_ge (by linarith)]
        exact mul_pos (by linarith) (by nlinarith)
    have e₂ : 0 < τ * (Z.factor * (τ ^ 3 - 3 * Z.centre * τ)) := by
      rw [show τ * (Z.factor * (τ ^ 3 - 3 * Z.centre * τ)) =
        Z.factor * τ ^ 2 * (τ ^ 2 - 3 * Z.centre) by ring]
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rw [height, zigMix, mul_add, mul_left_comm τ (1 - Z.mix), mul_left_comm τ Z.mix]
    exact convex_Ioi (0 : ℝ) e₁ e₂ (sub_nonneg.2 h₁) h₀ (sub_add_cancel _ _)
  · rw [zigSlope, zigHeightSlope_of_abs (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show (9 / 4 : ℝ) ≤ 3 * Z.factor * (τ ^ 2 - Z.centre) by
      nlinarith) h₀, mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ 4 * (|τ| - 3 / 4) by linarith)
        (sub_nonneg.2 h₁)]

/-- The height is continuous. -/
theorem continuous_height : Continuous Z.height :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_zigMix _ _ _ τ).continuousAt

/-- **Every height is attained.** -/
theorem exists_height_eq (y : ℝ) : ∃ τ, Z.height τ = y := by
  set T := max 4 |y|
  have h₄ : 4 ≤ T := le_max_left _ _
  have hy := abs_le.1 (show |y| ≤ T from le_max_right _ _)
  have key : ∀ τ, T ≤ |τ| → T ≤ |Z.height τ| := fun τ h ↦
    h.trans (Z.abs_le_abs_height (h₄.trans h))
  have hu : T ≤ Z.height T := by
    have hp := (Z.outer_branch (τ := T) (by rw [abs_of_pos (by linarith)]; linarith)).1
    have := key T (le_abs_self _)
    rwa [abs_of_pos ((mul_pos_iff_of_pos_left (by linarith)).1 hp)] at this
  have hd : Z.height (-T) ≤ -T := by
    have hp := (Z.outer_branch (τ := -T) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1
    have := key (-T) (by rw [abs_neg]; exact le_abs_self _)
    rw [abs_of_neg (by nlinarith)] at this
    linarith
  exact intermediate_value_univ (-T) T Z.continuous_height
    ⟨by linarith, by linarith⟩

/-- Beyond two a stage without line is vertical. -/
theorem deriv_across_eq_zero (ht : Z.tilt = 0) {τ : ℝ} (h : 2 ≤ |τ|) :
    deriv Z.across τ = 0 := by
  have h₁ : 1 / 2 ≤ |τ + 3 / 4| ∧ 1 / 2 ≤ |τ - 3 / 4| := by
    rcases le_abs'.1 h with h | h
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      constructor <;> linarith
  rw [(Z.hasDerivAt_across τ).deriv, deriv_birthAcross_eq_zero h,
    deriv_zigAcross_eq_zero h₁.1 h₁.2, ht]
  ring

end ZigStage

namespace StageData

variable {k l : ℕ} (D : StageData k l)

/-- **At the parameter `τ` the stage is vertical at `c`** and steep on the side of the end `e`, and
`c` is zero or half the span in absolute value. -/
structure IsVerticalAt (τ : ℝ) (s : ExtSimplex l) (c : ℝ) (e : Bool) : Prop where
  /-- The horizontal coordinate. -/
  across_eq : (D.stage s.1).across τ = c
  /-- It is stationary. -/
  deriv_eq : deriv (D.stage s.1).across τ = 0
  /-- The clock is at a half. -/
  steep : 4 * (D.stage s.1).threshold ≤ signOf e * D.climb (τ, s)
  /-- The scale is the vertical velocity. -/
  span_le : (D.stage s.1).mix < 1 → (D.stage s.1).span / 2 ≤ signOf e * D.climb (τ, s)
  /-- The coordinate is one of the outer or middle ones. -/
  coord : c = 0 ∨ |c| = (D.stage s.1).span / 2

/-- A horizontal coordinate along the starts is that of the stage. -/
theorem along_path (τ : ℝ) (s : ExtSimplex l) :
    D.member.along (D.path (τ, s.1), s.1) = (D.stage s.1).across τ := by
  rw [Member.along_val, show (fun i : Fin k ↦ D.path (τ, s.1) i.castSucc) =
    (D.stage s.1).across τ • D.dir s.1 from funext fun i ↦ by simp [path, acrossAt],
    dotProduct_smul, smul_eq_mul, show D.member.dir s.1 = D.dir s.1 from rfl,
    mul_div_cancel_right₀ _
      (show D.dir s.1 ⬝ᵥ D.dir s.1 ≠ 0 from D.member.dotProduct_dir_ne_zero s)]

variable {D}

/-- Before the straightening the mark vanishes there. -/
theorem IsVerticalAt.markFactor_eq_zero {τ c : ℝ} {s : ExtSimplex l} {e : Bool}
    (h : D.IsVerticalAt τ s c e) (hW : D.straight s.1 ≤ 0) :
    D.markFactor (D.path (τ, s.1), s) = 0 := by
  have hV : smoothTransition (2 * D.straight s.1) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  simp only [markFactor, hV, sub_zero, one_mul, zero_mul, add_zero, D.along_path, h.across_eq]
  rcases le_or_gt (1 / 3) (D.time s.1) with ht | ht
  · rw [smoothTransition.one_of_one_le (show 1 ≤ 3 * D.time s.1 by linarith), sub_self, zero_mul]
  · refine mul_eq_zero_of_right _ (zigCutoff_eq_zero ?_)
    have hσ : (D.stage s.1).span = 1 - D.time s.1 := by simp [stage, stageAt, stageSpan, hV]
    rw [max_eq_right (by linarith)]
    rcases h.coord with hc | hc
    · exact Or.inl (by rw [hc, zero_div])
    · refine Or.inr (le_of_eq ?_)
      rw [abs_div, hc, abs_of_pos (show (0 : ℝ) < (D.stage s.1).span by linarith)]
      field_simp [show (D.stage s.1).span ≠ 0 by linarith]

/-- **Where the stage is vertical** the clock is at a half on the side of the end, the scale is the
vertical velocity and the weight is two. -/
theorem IsVerticalAt.turning_eq {τ c : ℝ} {s : ExtSimplex l} {e : Bool}
    (h : D.IsVerticalAt τ s c e) :
    D.turning.clock (τ, s) = signOf e / 2 ∧ D.turning.scale (τ, s) = signOf e * D.climb (τ, s) ∧
      D.turning.weight (τ, s) = 2 := by
  have hθ := (D.stage s.1).threshold_pos
  have hb : 0 < signOf e * D.climb (τ, s) := by linarith [h.steep]
  have habs : |D.climb (τ, s)| = signOf e * D.climb (τ, s) := by
    cases e <;> simp [signOf] at hb ⊢ <;> linarith
  have hm : D.turning.clock (τ, s) = signOf e / 2 := by
    change middlePart (D.climb (τ, s) / (8 * (D.stage s.1).threshold)) = _
    have h₈ : 0 < 8 * (D.stage s.1).threshold := by linarith
    have h' := h.steep
    cases e <;> simp only [signOf, Bool.false_eq_true, if_false, if_true] at h' ⊢
    · rw [middlePart, min_eq_right ((div_le_iff₀ h₈).2 (by linarith)),
        max_eq_left ((div_le_iff₀ h₈).2 (by linarith))]
      norm_num
    · rw [middlePart, min_eq_left ((le_div_iff₀ h₈).2 (by linarith)),
        max_eq_right (by norm_num)]
  have hN : D.turning.scale (τ, s) = signOf e * D.climb (τ, s) := by
    change (D.stage s.1).scale τ (D.climb (τ, s)) = _
    rw [(D.stage s.1).scale_of_le (by rw [habs]; linarith [h.steep])
      fun hm ↦ by rw [habs]; exact h.span_le hm, habs]
  have hg : D.turning.weight (τ, s) = 2 := by
    have he := D.turning.climb_eq (τ, s)
    rw [hm, hN, show D.turning.climb (τ, s) = D.climb (τ, s) from rfl] at he
    have hne : D.climb (τ, s) ≠ 0 := fun h0 ↦ by simp [h0] at hb
    have : D.climb (τ, s) * D.turning.weight (τ, s) = D.climb (τ, s) * 2 := by
      have := signOf_mul_self e
      linear_combination (-2) * he - D.climb (τ, s) * D.turning.weight (τ, s) * this
    exact mul_left_cancel₀ hne this
  exact ⟨hm, hN, hg⟩

/-- **Where the stage is vertical its turning vectors span the lines of those of the end.** -/
theorem IsVerticalAt.normalPlane_line {τ c : ℝ} {s : ExtSimplex l} {e : Bool}
    (h : D.IsVerticalAt τ s c e) (t : unitInterval)
    (hv : boxVector (D.turning.line D.member (τ, s, t)) ≠ 0) :
    Curve.normalPlane hv = Curve.normalPlane (endLine_ne_zero (((D.turns s).1, e), t)) := by
  obtain ⟨hm, -, hg⟩ := h.turning_eq
  have ha : D.turning.across (τ, s) = 0 := h.deriv_eq
  have hdir : ∀ i, D.turning.direction D.member (τ, s, t) i =
      endLine (((D.turns s).1, e), t) (Sum.inr i) := by
    intro i
    simp only [PlanarTurning.direction, hm, ha, hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PlanarTurning.acrossWeight, zero_div, zero_sub]
    have habs₂ : |signOf e / 2| = (1 / 2 : ℝ) := by cases e <;> norm_num [signOf]
    rw [habs₂, show max (1 / 8 : ℝ) (1 / 2) = 1 / 2 by norm_num]
    have ht₀ := t.2.1
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [endLine, if_pos ht, PlanarTurning.turnAtClock_of_le (by rw [habs₂])
        (ht.trans habs₂.ge), D.member.turn_zero, max_eq_right (show (0 : ℝ) ≤ 1 - (t : ℝ) /
        (1 / 2) by linarith)]
      have hu : ∀ j, ((D.turns s).1.1 0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr j) =
          D.member.turn (s, 0) j := fun j ↦ rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu, D.member.turn_zero]
      cases i using Fin.lastCases with
      | cast i =>
        cases e <;> simp [endSign, upward, startVector] <;> ring
      | last =>
        cases e <;> simp [endSign, upward, startVector, PlanarTurning.climbWeight, signOf]
        · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [endLine, if_neg ht, max_eq_left (show 1 - (t : ℝ) / (1 / 2) ≤ 0 by linarith),
        show PlanarTurning.climbWeight (2 : ℝ) (signOf e / 2) t = 0 by
          cases e <;> simp [PlanarTurning.climbWeight, signOf] <;>
            rw [max_eq_left (by linarith), min_eq_left (by linarith)] <;> ring]
      simp only [zero_mul, add_zero]
      change ((D.turns s).1.1 (PlanarTurning.turnAtClock _ t)).1 (Sum.inr i) = _
      rw [PlanarTurning.turnAtClock, habs₂, show ((t : ℝ) - 1 / 2) / (1 - 1 / 2) =
        2 * (t : ℝ) - 1 by ring]
  have e' : boxVector (D.turning.line D.member (τ, s, t)) =
      ((1 - (t : ℝ)) * D.turning.scale (τ, s) + t) • endLine (((D.turns s).1, e), t) := by
    refine PiLp.ext fun i ↦ ?_
    rcases i with i | i
    · exact i.elim0
    · simp [boxVector, PlanarTurning.line, hdir]
  exact (Curve.normalPlane_congr
    (hw := smul_ne_zero (D.turning.lineScale_pos (τ, s) t).ne' (endLine_ne_zero _)) e').trans
    (normalPlane_smul (D.turning.lineScale_pos (τ, s) t).ne' _ _)

end StageData

end TangleGeneral.DimensionOne
