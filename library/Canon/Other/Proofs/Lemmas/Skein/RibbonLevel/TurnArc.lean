import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.FramedCurve

/-!
# Arcs with one turn

A framed arc in the plane of drawings that runs between two points of one horizontal line, leaving
and reaching it vertically, with one lowest or highest point, framed by the unit normal to its
left: the strands of a minimum or of a maximum.

## Main definitions

* `Canon.Skein.RibbonLevel.turnBand`: the framed arc.

## Main results

* `Canon.Skein.RibbonLevel.isRegularBand_turnBand`: it is a regular band.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)

universe u v

/-- The way from one side of a turn to the other: `0` up to a quarter, `1` from three quarters. -/
def turnStep (u : ℝ) : ℝ := smoothTransition (2 * u - 1 / 2)

/-- The height of a turn above the line of its ends, for a unit height at the parameter rate one. -/
def turnHeight (u : ℝ) : ℝ := (1 - turnStep u) * u + turnStep u * (1 - u)

/-- The step is smooth. -/
lemma contDiff_turnStep : ContDiff ℝ ∞ turnStep :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The height is smooth. -/
lemma contDiff_turnHeight : ContDiff ℝ ∞ turnHeight :=
  ((contDiff_const.sub contDiff_turnStep).mul contDiff_id).add
    (contDiff_turnStep.mul (contDiff_const.sub contDiff_id))

/-- Before a quarter the step is nought. -/
lemma turnStep_of_le {u : ℝ} (h : u ≤ 1 / 4) : turnStep u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- After three quarters the step is one. -/
lemma turnStep_of_ge {u : ℝ} (h : 3 / 4 ≤ u) : turnStep u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The two halves of the step are symmetric. -/
lemma turnStep_one_sub (u : ℝ) : turnStep (1 - u) = 1 - turnStep u := by
  have hp := (smoothTransition.pos_denom (2 * u - 1 / 2)).ne'
  simp only [turnStep, smoothTransition, show 2 * (1 - u) - 1 / 2 = 1 - (2 * u - 1 / 2) by ring,
    sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - (2 * u - 1 / 2))), eq_sub_iff_add_eq, ← add_div, add_comm,
    div_self hp]

/-- Both sides of a turn have the same heights. -/
lemma turnHeight_one_sub (u : ℝ) : turnHeight (1 - u) = turnHeight u := by
  simp only [turnHeight, turnStep_one_sub]
  ring

/-- The step is at most one half in the first half. -/
lemma turnStep_lt_half {u : ℝ} (h : u < 1 / 2) : turnStep u < 1 / 2 :=
  smoothTransition_lt_half (by linarith)

/-- The step is more than one half in the second half. -/
lemma half_lt_turnStep {u : ℝ} (h : 1 / 2 < u) : 1 / 2 < turnStep u := by
  have := turnStep_lt_half (show 1 - u < 1 / 2 by linarith)
  rw [turnStep_one_sub] at this
  linarith

/-- The derivative of the height. -/
lemma hasDerivAt_turnHeight (u : ℝ) :
    HasDerivAt turnHeight (1 - 2 * turnStep u + (1 - 2 * u) * deriv turnStep u) u := by
  have hs := (contDiff_turnStep.differentiable (by simp) u).hasDerivAt
  refine (((hs.const_sub 1).mul (hasDerivAt_id' u)).add
    (hs.mul ((hasDerivAt_id' u).const_sub 1))).congr_deriv ?_
  ring

/-- The step does not decrease. -/
lemma deriv_turnStep_nonneg (u : ℝ) : 0 ≤ deriv turnStep u :=
  Monotone.deriv_nonneg fun _ _ h => smoothTransition.monotone (by linarith)

/-- On the first half the height increases. -/
lemma deriv_turnHeight_pos {u : ℝ} (h : u < 1 / 2) : 0 < deriv turnHeight u := by
  rw [(hasDerivAt_turnHeight u).deriv]
  nlinarith [turnStep_lt_half h, deriv_turnStep_nonneg u]

/-- On the second half the height decreases. -/
lemma deriv_turnHeight_neg {u : ℝ} (h : 1 / 2 < u) : deriv turnHeight u < 0 := by
  rw [(hasDerivAt_turnHeight u).deriv]
  nlinarith [half_lt_turnStep h, deriv_turnStep_nonneg u]

/-- In the middle the step increases. -/
lemma deriv_turnStep_half_pos : 0 < deriv turnStep (1 / 2) := by
  have h : HasDerivAt turnStep (deriv smoothTransition (2 * (1 / 2) - 1 / 2) * (2 * 1)) (1 / 2) :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp (1 / 2 : ℝ)
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const (1 / 2))
  rw [h.deriv]
  exact mul_pos (deriv_smoothTransition_pos (by norm_num) (by norm_num)) (by norm_num)

/-- The height increases strictly up to the middle. -/
lemma strictMonoOn_turnHeight : StrictMonoOn turnHeight (Icc 0 (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_turnHeight.continuous.continuousOn
    fun u hu => deriv_turnHeight_pos (interior_subset hu |>.2.lt_of_ne fun e => by
      rw [interior_Icc] at hu
      exact hu.2.ne e)

/-- The heights at the ends and in the middle. -/
lemma turnHeight_zero_half :
    turnHeight 0 = 0 ∧ turnHeight 1 = 0 ∧ turnHeight (1 / 2) = 1 / 2 := by
  refine ⟨by simp [turnHeight, turnStep_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)],
    by simp [turnHeight, turnStep_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)], ?_⟩
  simp only [turnHeight]
  ring

/-- The heights on the unit interval. -/
lemma turnHeight_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : turnHeight u ∈ Icc (0 : ℝ) (1 / 2) := by
  have key : ∀ v ∈ Icc (0 : ℝ) (1 / 2), turnHeight v ∈ Icc (0 : ℝ) (1 / 2) := fun v hv => by
    obtain ⟨h0, -, h2⟩ := turnHeight_zero_half
    refine ⟨h0 ▸ strictMonoOn_turnHeight.monotoneOn (left_mem_Icc.2 (by norm_num)) hv hv.1, ?_⟩
    exact (strictMonoOn_turnHeight.monotoneOn hv (right_mem_Icc.2 (by norm_num)) hv.2).trans_eq h2
  rcases le_or_gt u (1 / 2) with h | h
  · exact key u ⟨hu.1, h⟩
  · rw [← turnHeight_one_sub]
    exact key _ ⟨by linarith [hu.2], by linarith⟩

/-- The heights vanish only at the ends. -/
lemma eq_of_turnHeight_eq_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : turnHeight u = 0) :
    u = 0 ∨ u = 1 := by
  obtain ⟨h0, -, -⟩ := turnHeight_zero_half
  rcases le_or_gt u (1 / 2) with hle | hgt
  · exact .inl (strictMonoOn_turnHeight.injOn ⟨hu.1, hle⟩ ⟨le_rfl, by norm_num⟩ (h.trans h0.symm))
  · rw [← turnHeight_one_sub] at h
    refine .inr ?_
    have := strictMonoOn_turnHeight.injOn (x₁ := 1 - u) ⟨by linarith [hu.2], by linarith⟩
      ⟨le_rfl, by norm_num⟩ (h.trans h0.symm)
    linarith

/-- The time at which the first half has a height. -/
lemma exists_turnTime : ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ y, τ y ∈ Icc (0 : ℝ) (1 / 2)) ∧
    (∀ y ∈ Icc (0 : ℝ) (1 / 2), turnHeight (τ y) = y) ∧
    ∀ u ∈ Icc (0 : ℝ) (1 / 2), τ (turnHeight u) = u := by
  have him : turnHeight '' Icc 0 (1 / 2) = Icc 0 (1 / 2) := by
    rw [contDiff_turnHeight.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
      strictMonoOn_turnHeight.monotoneOn, turnHeight_zero_half.1, turnHeight_zero_half.2.2]
  let e : Icc (0 : ℝ) (1 / 2) ≃o Icc (0 : ℝ) (1 / 2) :=
    (strictMonoOn_turnHeight.orderIso _ _).trans (OrderIso.setCongr _ _ him)
  refine ⟨fun y => (e.symm (projIcc 0 (1 / 2) (by norm_num) y) : ℝ),
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_projIcc (h := by norm_num))),
    fun y => (e.symm _).2, fun y hy => ?_, fun u hu => ?_⟩
  · have := congrArg Subtype.val (e.apply_symm_apply (projIcc 0 (1 / 2) (by norm_num) y))
    show turnHeight (e.symm (projIcc 0 (1 / 2) (by norm_num) y)) = y
    rw [projIcc_of_mem _ hy] at this ⊢
    exact this
  · show (e.symm (projIcc 0 (1 / 2) (by norm_num) (turnHeight u)) : ℝ) = u
    rw [projIcc_of_mem _ (turnHeight_mem ⟨hu.1, hu.2.trans (by norm_num)⟩)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)

/-- The point of the arc from `x₀` to `x₁` on the line at height `h`, turning at distance `K / 2`
from it, above for positive and below for negative `K`. -/
def turnPoint (x₀ x₁ h K u : ℝ) : Space :=
  !₂[x₀ + (x₁ - x₀) * turnStep u, h + K * turnHeight u, 0]

/-- The velocity of the arc. -/
def turnVelocity (x₀ x₁ K u : ℝ) : Space :=
  !₂[(x₁ - x₀) * deriv turnStep u, K * deriv turnHeight u, 0]

/-- The unit normal to the left of the arc in the plane of drawings. -/
def turnNormal (x₀ x₁ K u : ℝ) : Space :=
  ‖turnVelocity x₀ x₁ K u‖⁻¹ • !₂[-(K * deriv turnHeight u), (x₁ - x₀) * deriv turnStep u, 0]

/-- The arc with its framing. -/
def turnBand (x₀ x₁ h K u : ℝ) : TangentBundle (𝓡 3) Space :=
  framedPoint (turnPoint x₀ x₁ h K u) (turnNormal x₀ x₁ K u)

variable {x₀ x₁ h K : ℝ}

/-- The velocity is the derivative. -/
lemma hasDerivAt_turnPoint (u : ℝ) :
    HasDerivAt (turnPoint x₀ x₁ h K) (turnVelocity x₀ x₁ K u) u := by
  have e : ∀ a b : ℝ, a • (EuclideanSpace.single 0 1 : Space) +
      b • EuclideanSpace.single 1 1 = !₂[a, b, 0] :=
    fun a b => by ext i; fin_cases i <;> simp
  have key : HasDerivAt (fun s => (x₀ + (x₁ - x₀) * turnStep s) •
      (EuclideanSpace.single 0 1 : Space) + (h + K * turnHeight s) • EuclideanSpace.single 1 1)
      (((x₁ - x₀) * deriv turnStep u) • (EuclideanSpace.single 0 1 : Space) +
        (K * deriv turnHeight u) • EuclideanSpace.single 1 1) u :=
    ((((contDiff_turnStep.differentiable (by simp) u).hasDerivAt.const_mul
        (x₁ - x₀)).const_add x₀).smul_const _).fun_add
      ((((contDiff_turnHeight.differentiable (by simp) u).hasDerivAt.const_mul
        K).const_add h).smul_const _)
  simp only [e] at key
  exact key

/-- The velocity does not vanish. -/
lemma turnVelocity_ne_zero (hx : x₀ ≠ x₁) (hK : K ≠ 0) (u : ℝ) :
    turnVelocity x₀ x₁ K u ≠ 0 := fun e => by
  have e0 : (x₁ - x₀) * deriv turnStep u = 0 := by
    simpa [turnVelocity] using congrArg (fun p : Space => p 0) e
  have e1 : K * deriv turnHeight u = 0 := by
    simpa [turnVelocity] using congrArg (fun p : Space => p 1) e
  rcases lt_trichotomy u (1 / 2) with hu | rfl | hu
  · exact (deriv_turnHeight_pos hu).ne' ((mul_eq_zero.1 e1).resolve_left hK)
  · exact deriv_turnStep_half_pos.ne' ((mul_eq_zero.1 e0).resolve_left (sub_ne_zero.2 hx.symm))
  · exact (deriv_turnHeight_neg hu).ne ((mul_eq_zero.1 e1).resolve_left hK)

/-- The arc is smooth. -/
lemma contDiff_turnPoint : ContDiff ℝ ∞ (turnPoint x₀ x₁ h K) := contDiff_euclidean.2 fun j => by
  have := contDiff_turnStep
  have := contDiff_turnHeight
  fin_cases j <;> simp [turnPoint] <;> fun_prop

/-- The framed arc is smooth. -/
lemma contMDiff_turnBand (hx : x₀ ≠ x₁) (hK : K ≠ 0) :
    ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ (turnBand x₀ x₁ h K) := by
  have hs : ContDiff ℝ ∞ (deriv turnStep) := (contDiff_infty_iff_deriv.1 contDiff_turnStep).2
  have hh : ContDiff ℝ ∞ (deriv turnHeight) := (contDiff_infty_iff_deriv.1 contDiff_turnHeight).2
  have hv : ContDiff ℝ ∞ (turnVelocity x₀ x₁ K) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [turnVelocity] <;> fun_prop
  have hl : ContDiff ℝ ∞ fun u =>
      (!₂[-(K * deriv turnHeight u), (x₁ - x₀) * deriv turnStep u, 0] : Space) :=
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
  exact RibbonExamples.contMDiff_framedPoint contDiff_turnPoint
    (((hv.norm ℝ fun u => turnVelocity_ne_zero hx hK u).inv fun u =>
      norm_ne_zero_iff.2 (turnVelocity_ne_zero hx hK u)).smul hl)

/-- The velocity within the unit interval. -/
lemma velocityIn_turnBand {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (velocityIn (turnBand x₀ x₁ h K) (Icc 0 1) u : Space) = turnVelocity x₀ x₁ K u :=
  RibbonExamples.velocityWithin_eq _ (hasDerivAt_turnPoint u) hu

/-- The normal is to the left of the velocity. -/
lemma turnNormal_cross (hx : x₀ ≠ x₁) (hK : K ≠ 0) (u : ℝ) :
    0 < turnVelocity x₀ x₁ K u 0 * turnNormal x₀ x₁ K u 1 -
      turnVelocity x₀ x₁ K u 1 * turnNormal x₀ x₁ K u 0 := by
  have hn := norm_pos_iff.2 (turnVelocity_ne_zero hx hK u)
  simp only [turnNormal, turnVelocity] at hn ⊢
  simp
  have hpos : 0 < ((x₁ - x₀) * deriv turnStep u) ^ 2 + (K * deriv turnHeight u) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : (x₁ - x₀) * deriv turnStep u = 0 := by
      nlinarith [sq_nonneg ((x₁ - x₀) * deriv turnStep u), sq_nonneg (K * deriv turnHeight u)]
    have h1 : K * deriv turnHeight u = 0 := by
      nlinarith [sq_nonneg ((x₁ - x₀) * deriv turnStep u), sq_nonneg (K * deriv turnHeight u)]
    apply turnVelocity_ne_zero hx hK u
    simp only [turnVelocity, h0, h1]
    ext i
    fin_cases i <;> simp
  nlinarith [mul_pos (inv_pos.2 hn) hpos]

/-- The arc is a regular band. -/
lemma isRegularBand_turnBand (hx : x₀ ≠ x₁) (hK : K ≠ 0) :
    IsRegularBand (turnBand x₀ x₁ h K) (Icc 0 1) where
  smooth := (contMDiff_turnBand hx hK).contMDiffOn
  independent u hu := by
    rw [velocityIn_turnBand hu, show ((turnBand x₀ x₁ h K u).2 : Space) = turnNormal x₀ x₁ K u
      from rfl, LinearIndependent.pair_iff]
    intro a b hab
    have hc := turnNormal_cross hx hK u
    have h0 := congrArg (fun p : Space => p 0) hab
    have h1 := congrArg (fun p : Space => p 1) hab
    simp at h0 h1
    constructor
    · have : a * (turnVelocity x₀ x₁ K u 0 * turnNormal x₀ x₁ K u 1 -
          turnVelocity x₀ x₁ K u 1 * turnNormal x₀ x₁ K u 0) = 0 := by
        linear_combination (turnNormal x₀ x₁ K u 1) * h0 - (turnNormal x₀ x₁ K u 0) * h1
      exact (mul_eq_zero.1 this).resolve_right hc.ne'
    · have : b * (turnVelocity x₀ x₁ K u 0 * turnNormal x₀ x₁ K u 1 -
          turnVelocity x₀ x₁ K u 1 * turnNormal x₀ x₁ K u 0) = 0 := by
        linear_combination (turnVelocity x₀ x₁ K u 0) * h1 - (turnVelocity x₀ x₁ K u 1) * h0
      exact (mul_eq_zero.1 this).resolve_right hc.ne'

/-- The arc passes through each of its points once. -/
lemma injOn_turnPoint (hx : x₀ ≠ x₁) (hK : K ≠ 0) :
    InjOn (turnPoint x₀ x₁ h K) (Icc 0 1) := by
  intro u hu v hv e
  have es : turnStep u = turnStep v := by
    have := congrArg (fun p : Space => p 0) e
    simpa [turnPoint, sub_ne_zero.2 hx.symm] using this
  have eh : turnHeight u = turnHeight v := by
    have := congrArg (fun p : Space => p 1) e
    simpa [turnPoint, hK] using this
  rcases le_or_gt u (1 / 2) with h1 | h1 <;> rcases le_or_gt v (1 / 2) with h2 | h2
  · exact strictMonoOn_turnHeight.injOn ⟨hu.1, h1⟩ ⟨hv.1, h2⟩ eh
  · rcases h1.eq_or_lt with rfl | h1
    · have := half_lt_turnStep h2
      rw [← es] at this
      have h' := turnStep_one_sub (1 / 2)
      norm_num at h'
      linarith
    · linarith [turnStep_lt_half h1, half_lt_turnStep h2]
  · rcases h2.eq_or_lt with rfl | h2
    · have := half_lt_turnStep h1
      rw [es] at this
      have h' := turnStep_one_sub (1 / 2)
      norm_num at h'
      linarith
    · linarith [turnStep_lt_half h2, half_lt_turnStep h1]
  · rw [← turnHeight_one_sub u, ← turnHeight_one_sub v] at eh
    have := strictMonoOn_turnHeight.injOn (x₁ := 1 - u) (x₂ := 1 - v)
      ⟨by linarith [hu.2], by linarith⟩ ⟨by linarith [hv.2], by linarith⟩ eh
    linarith

/-- Near the ends the arc is vertical and framed by a unit vector. -/
lemma turnBand_of_le {u : ℝ} (hK : K ≠ 0) (hu : u < 1 / 4) :
    turnBand x₀ x₁ h K u = framedPoint !₂[x₀, h + K * u, 0]
      ((bif 0 < K then -1 else 1 : ℝ) • EuclideanSpace.single 0 1) := by
  have hs : deriv turnStep u = 0 := by
    have : turnStep =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hu] with v hv using turnStep_of_le hv.le
    simp [this.deriv_eq]
  have hh : deriv turnHeight u = 1 := by
    rw [(hasDerivAt_turnHeight u).deriv, hs, turnStep_of_le hu.le]
    ring
  refine congrArg₂ framedPoint ?_ ?_
  · simp [turnPoint, turnHeight, turnStep_of_le hu.le]
  · rw [turnNormal, turnVelocity, hs, hh,
      show ‖(!₂[(x₁ - x₀) * 0, K * 1, 0] : Space)‖ = |K| by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]]
    ext i
    fin_cases i <;> simp
    by_cases hpos : 0 < K
    · simp [hpos, abs_of_pos hpos, hK]
    · simp [hpos, abs_of_nonpos (not_lt.1 hpos), hK]

/-- Near the last end the arc is vertical and framed by a unit vector. -/
lemma turnBand_of_ge {u : ℝ} (hK : K ≠ 0) (hu : 3 / 4 < u) :
    turnBand x₀ x₁ h K u = framedPoint !₂[x₁, h + K * (1 - u), 0]
      ((bif 0 < K then 1 else -1 : ℝ) • EuclideanSpace.single 0 1) := by
  have hs : deriv turnStep u = 0 := by
    have : turnStep =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds hu] with v hv using turnStep_of_ge hv.le
    simp [this.deriv_eq]
  have hh : deriv turnHeight u = -1 := by
    rw [(hasDerivAt_turnHeight u).deriv, hs, turnStep_of_ge hu.le]
    ring
  refine congrArg₂ framedPoint ?_ ?_
  · simp [turnPoint, turnHeight, turnStep_of_ge hu.le]
  · rw [turnNormal, turnVelocity, hs, hh,
      show ‖(!₂[(x₁ - x₀) * 0, K * -1, 0] : Space)‖ = |K| by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]]
    ext i
    fin_cases i <;> simp
    by_cases hpos : 0 < K
    · simp [hpos, abs_of_pos hpos, hK]
    · simp [hpos, abs_of_nonpos (not_lt.1 hpos), hK]

end Canon.Skein.RibbonLevel
