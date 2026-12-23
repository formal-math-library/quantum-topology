/-
The plane curve along which the coupon on an arc is turned round.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze

/-!
# The turning curve

The curve in the plane of the centres that rises from the bottom, turns round at the top of an
arc, descends, turns round again and rises to the top: an `S` whose two turns are the arcs of
drawn cups and caps and whose ends slide to the middle, in the heights of a composite of four
pairs of slabs.  Its height and its place are one formula each, built from smooth steps.

## Main definitions

* `BordismPresentation.ModularFunctor.turnHeight`, `turnPlace`: the curve.
* `BordismPresentation.ModularFunctor.turnTime`: the parameter, linear near the middle.
* `BordismPresentation.ModularFunctor.turnTilt`: a tilt which grows along the turns.

## Main results

* `BordismPresentation.ModularFunctor.mem_span_of_turnHeight_le`: where the height goes back the
  place does not.
* `BordismPresentation.ModularFunctor.turnPlace_lt_of_turnHeight_eq`: it is simple.
* `BordismPresentation.ModularFunctor.deriv_turnPlace_comp_pos`: the curve is regular.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The profile of the slides and of the turns. -/
def turnStep (s : ℝ) : ℝ :=
  smoothStep (1 / 3) (2 / 3) s

/-- The bend which turns a rising line round once, in a slab of height `1 / 8`. -/
def turnBend (w : ℝ) : ℝ :=
  (2 * w - 1 / 8) * turnStep (8 * w)

/-- The height of the turning curve. -/
def turnHeight (v : ℝ) : ℝ :=
  v - turnBend (v - 1 / 2) + turnBend (v - 7 / 8)

/-- The place of the turning curve. -/
def turnPlace (v : ℝ) : ℝ :=
  1 / 2 - 1 / 8 * turnStep (8 * v) + 1 / 4 * turnStep (8 * v - 4) +
    1 / 4 * turnStep (8 * v - 7) - 1 / 8 * turnStep (8 * v - 11)

/-- The parameter of the turning curve: a translation near the middle. -/
def turnTime (t : ℝ) : ℝ :=
  t + 5 / 16 * smoothStep (1 / 8) (1 / 4) t + 7 / 16 * smoothStep (3 / 4) (7 / 8) t

/-- A tilt which grows along the turns and vanishes near the ends. -/
def turnTilt (t : ℝ) : ℝ :=
  (t - 1 / 2) / 4 * plateau (1 / 16) (1 / 8) (7 / 8) t

/-- The profile is smooth. -/
theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep :=
  contDiff_smoothStep _ _

/-- The profile vanishes up to `1 / 3`. -/
theorem turnStep_of_le {s : ℝ} (h : s ≤ 1 / 3) : turnStep s = 0 :=
  smoothStep_of_le (by norm_num) h

/-- The profile is `1` from `2 / 3` on. -/
theorem turnStep_of_ge {s : ℝ} (h : 2 / 3 ≤ s) : turnStep s = 1 :=
  smoothStep_of_ge (by norm_num) h

/-- The height is smooth. -/
theorem contDiff_turnHeight : ContDiff ℝ ∞ turnHeight := by
  have := contDiff_turnStep
  unfold turnHeight turnBend
  fun_prop

/-- The place is smooth. -/
theorem contDiff_turnPlace : ContDiff ℝ ∞ turnPlace := by
  have := contDiff_turnStep
  unfold turnPlace
  fun_prop

/-- The parameter is smooth. -/
theorem contDiff_turnTime : ContDiff ℝ ∞ turnTime := by
  have := contDiff_smoothStep (1 / 8) (1 / 4)
  have := contDiff_smoothStep (3 / 4) (7 / 8)
  unfold turnTime
  fun_prop

/-- The tilt is smooth. -/
theorem contDiff_turnTilt : ContDiff ℝ ∞ turnTilt := by
  have := contDiff_plateau (1 / 16) (1 / 8) (7 / 8)
  unfold turnTilt
  fun_prop

/-- Through the upper turn the height is that of an arc hung from the height `1 / 2`. -/
theorem turnHeight_upper {v : ℝ} (h : v ≤ 11 / 12) :
    turnHeight v = 1 / 2 + arcHeight (8 * v - 4) / 8 := by
  rw [turnHeight, turnBend, turnBend, turnStep_of_le (s := 8 * (v - 7 / 8)) (by linarith),
    arcHeight, turnStep, show 8 * (v - 1 / 2) = 8 * v - 4 by ring]
  ring

/-- Through the lower turn the height is that of an arc standing on the height `1 / 4`. -/
theorem turnHeight_lower {v : ℝ} (h : 7 / 12 ≤ v) :
    turnHeight v = 1 / 4 - arcHeight (8 * v - 7) / 8 := by
  rw [turnHeight, turnBend, turnBend, turnStep_of_ge (s := 8 * (v - 1 / 2)) (by linarith),
    arcHeight, turnStep, show 8 * (v - 7 / 8) = 8 * v - 7 by ring]
  ring

/-- Before the turns the height is the parameter. -/
theorem turnHeight_of_le {v : ℝ} (h : v ≤ 1 / 2) : turnHeight v = v := by
  rw [turnHeight_upper (by linarith), arcHeight_of_le (by linarith)]
  ring

/-- After the turns the height is the parameter less their detour. -/
theorem turnHeight_of_ge {v : ℝ} (h : 1 ≤ v) : turnHeight v = v - 3 / 4 := by
  rw [turnHeight_lower (by linarith), arcHeight_of_ge (by linarith)]
  ring

/-- The derivative of the height through the upper turn. -/
theorem hasDerivAt_turnHeight_upper {v : ℝ} (h : v < 11 / 12) :
    HasDerivAt turnHeight (deriv arcHeight (8 * v - 4)) v := by
  have h1 : HasDerivAt (fun v : ℝ => 8 * v - 4) 8 v := by
    simpa using ((hasDerivAt_id v).const_mul 8).sub_const 4
  have h2 := (((contDiff_arcHeight.differentiable (by simp)) _).hasDerivAt.comp v h1).div_const 8
  refine ((h2.const_add (1 / 2)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with w hw using turnHeight_upper (le_of_lt hw)

/-- The derivative of the height through the lower turn. -/
theorem hasDerivAt_turnHeight_lower {v : ℝ} (h : 7 / 12 < v) :
    HasDerivAt turnHeight (-deriv arcHeight (8 * v - 7)) v := by
  have h1 : HasDerivAt (fun v : ℝ => 8 * v - 7) 8 v := by
    simpa using ((hasDerivAt_id v).const_mul 8).sub_const 7
  have h2 := (((contDiff_arcHeight.differentiable (by simp)) _).hasDerivAt.comp v h1).div_const 8
  refine ((h2.const_sub (1 / 4)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with w hw using turnHeight_lower (le_of_lt hw)

/-- The height grows up to the first turn. -/
theorem strictMonoOn_turnHeight_left : StrictMonoOn turnHeight (Iic (9 / 16)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_turnHeight.continuous.continuousOn
    fun v hv => ?_
  rw [interior_Iic, mem_Iio] at hv
  rw [(hasDerivAt_turnHeight_upper (by linarith)).deriv]
  exact deriv_arcHeight_pos (by linarith)

/-- The height falls between the turns. -/
theorem strictAntiOn_turnHeight : StrictAntiOn turnHeight (Icc (9 / 16) (15 / 16)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_turnHeight.continuous.continuousOn
    fun v hv => ?_
  rw [interior_Icc, mem_Ioo] at hv
  rcases lt_or_ge v (3 / 4) with h | h
  · rw [(hasDerivAt_turnHeight_upper (by linarith)).deriv]
    exact deriv_arcHeight_neg (by linarith)
  · rw [(hasDerivAt_turnHeight_lower (by linarith)).deriv, neg_lt_zero]
    exact deriv_arcHeight_pos (by linarith)

/-- The height grows from the second turn on. -/
theorem strictMonoOn_turnHeight_right : StrictMonoOn turnHeight (Ici (15 / 16)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_turnHeight.continuous.continuousOn
    fun v hv => ?_
  rw [interior_Ici, mem_Ioi] at hv
  rw [(hasDerivAt_turnHeight_lower (by linarith)).deriv, neg_pos]
  exact deriv_arcHeight_neg (by linarith)

/-- The first turn is at the height `9 / 16`. -/
theorem turnHeight_top : turnHeight (9 / 16) = 9 / 16 := by
  rw [turnHeight_upper (by norm_num), show (8 : ℝ) * (9 / 16) - 4 = 1 / 2 by norm_num,
    arcHeight_half]
  norm_num

/-- The second turn is at the height `3 / 16`. -/
theorem turnHeight_bottom : turnHeight (15 / 16) = 3 / 16 := by
  rw [turnHeight_lower (by norm_num), show (8 : ℝ) * (15 / 16) - 7 = 1 / 2 by norm_num,
    arcHeight_half]
  norm_num

/-- After the first turn the height stays above the second one. -/
theorem le_turnHeight {v : ℝ} (h : 9 / 16 ≤ v) : 3 / 16 ≤ turnHeight v := by
  rw [← turnHeight_bottom]
  rcases le_total v (15 / 16) with h' | h'
  · exact strictAntiOn_turnHeight.antitoneOn ⟨h, h'⟩ ⟨by norm_num, le_rfl⟩ h'
  · exact strictMonoOn_turnHeight_right.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h') h'

/-- Before the second turn the height stays below the first one. -/
theorem turnHeight_le {v : ℝ} (h : v ≤ 15 / 16) : turnHeight v ≤ 9 / 16 := by
  rw [← turnHeight_top]
  rcases le_total v (9 / 16) with h' | h'
  · exact strictMonoOn_turnHeight_left.monotoneOn (mem_Iic.2 h') (mem_Iic.2 le_rfl) h'
  · exact strictAntiOn_turnHeight.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨h', h⟩ h'

/-- **Where the height goes back, both parameters lie between the outer slides.** -/
theorem mem_span_of_turnHeight_le {v w : ℝ} (hvw : v < w) (h : turnHeight w ≤ turnHeight v) :
    3 / 16 ≤ v ∧ w ≤ 21 / 16 := by
  have h1 : 9 / 16 < w := by
    by_contra hc
    exact h.not_gt (strictMonoOn_turnHeight_left (mem_Iic.2 (by linarith [not_lt.1 hc]))
      (mem_Iic.2 (not_lt.1 hc)) hvw)
  have h2 : v < 15 / 16 := by
    by_contra hc
    exact h.not_gt (strictMonoOn_turnHeight_right (mem_Ici.2 (not_lt.1 hc))
      (mem_Ici.2 (by linarith [not_lt.1 hc])) hvw)
  constructor
  · by_contra hc
    have := le_turnHeight h1.le
    rw [turnHeight_of_le (v := v) (by linarith)] at h
    linarith
  · by_contra hc
    have := turnHeight_le h2.le
    rw [turnHeight_of_ge (v := w) (by linarith)] at h
    linarith

/-- The place grows between the outer slides. -/
theorem monotoneOn_turnPlace : MonotoneOn turnPlace (Icc (1 / 12) (4 / 3)) := by
  intro v hv w hw hvw
  have hm : Monotone turnStep := monotone_smoothStep (by norm_num)
  have e : ∀ x ∈ Icc (1 / 12 : ℝ) (4 / 3), turnPlace x =
      3 / 8 + 1 / 4 * turnStep (8 * x - 4) + 1 / 4 * turnStep (8 * x - 7) := fun x hx => by
    rw [turnPlace, turnStep_of_ge (s := 8 * x) (by linarith [hx.1]),
      turnStep_of_le (s := 8 * x - 11) (by linarith [hx.2])]
    ring
  rw [e v hv, e w hw]
  linarith [hm (show 8 * v - 4 ≤ 8 * w - 4 by linarith),
    hm (show 8 * v - 7 ≤ 8 * w - 7 by linarith)]

/-- The turning curve does not meet itself. -/
theorem turnPlace_lt_of_turnHeight_eq {v w : ℝ} (hvw : v < w) (h : turnHeight w = turnHeight v) :
    turnPlace v < turnPlace w := by
  obtain ⟨h1, h2⟩ := mem_span_of_turnHeight_le hvw h.le
  have e : ∀ x ∈ Icc (1 / 12 : ℝ) (4 / 3), turnPlace x =
      3 / 8 + 1 / 4 * turnStep (8 * x - 4) + 1 / 4 * turnStep (8 * x - 7) := fun x hx => by
    rw [turnPlace, turnStep_of_ge (s := 8 * x) (by linarith [hx.1]),
      turnStep_of_le (s := 8 * x - 11) (by linarith [hx.2])]
    ring
  rw [e v ⟨by linarith, by linarith⟩, e w ⟨by linarith, by linarith⟩]
  have hm : Monotone turnStep := monotone_smoothStep (by norm_num)
  have m1 := hm (show 8 * v - 4 ≤ 8 * w - 4 by linarith)
  have m2 := hm (show 8 * v - 7 ≤ 8 * w - 7 by linarith)
  rcases lt_or_ge v (9 / 16) with hv | hv
  · have hw : 9 / 16 < w := by
      by_contra hc
      exact h.le.not_gt (strictMonoOn_turnHeight_left (mem_Iic.2 hv.le) (mem_Iic.2 (not_lt.1 hc))
        hvw)
    have a : turnStep (8 * v - 4) < 1 / 2 := smoothStep_third_lt_half (by linarith)
    have b : 1 / 2 < turnStep (8 * w - 4) := half_lt_smoothStep_third (by linarith)
    linarith
  · have hw : 15 / 16 < w := by
      by_contra hc
      exact h.not_lt (strictAntiOn_turnHeight ⟨hv, by linarith [not_lt.1 hc]⟩
        ⟨by linarith, not_lt.1 hc⟩ hvw)
    have hv' : v < 15 / 16 := by
      by_contra hc
      exact h.le.not_gt (strictMonoOn_turnHeight_right (mem_Ici.2 (not_lt.1 hc))
        (mem_Ici.2 (by linarith [not_lt.1 hc])) hvw)
    have a : turnStep (8 * v - 7) < 1 / 2 := smoothStep_third_lt_half (by linarith)
    have b : 1 / 2 < turnStep (8 * w - 7) := half_lt_smoothStep_third (by linarith)
    linarith

/-- The parameter grows. -/
theorem deriv_turnTime_pos (t : ℝ) : 0 < deriv turnTime t := by
  have h1 := ((contDiff_smoothStep (1 / 8) (1 / 4)).differentiable (by simp) t).hasDerivAt
  have h2 := ((contDiff_smoothStep (3 / 4) (7 / 8)).differentiable (by simp) t).hasDerivAt
  have h : HasDerivAt turnTime _ t :=
    ((hasDerivAt_id t).add (h1.const_mul (5 / 16))).add (h2.const_mul (7 / 16))
  rw [h.deriv]
  have := deriv_smoothStep_nonneg (show (1 / 8 : ℝ) < 1 / 4 by norm_num) t
  have := deriv_smoothStep_nonneg (show (3 / 4 : ℝ) < 7 / 8 by norm_num) t
  positivity

/-- The parameter is strictly increasing. -/
theorem strictMono_turnTime : StrictMono turnTime :=
  strictMono_of_deriv_pos deriv_turnTime_pos

/-- The parameter at the start. -/
theorem turnTime_of_le {t : ℝ} (h : t ≤ 1 / 8) : turnTime t = t := by
  rw [turnTime, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- The parameter at the end. -/
theorem turnTime_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : turnTime t = t + 3 / 4 := by
  rw [turnTime, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
  ring

/-- The parameter near the middle. -/
theorem turnTime_middle {t : ℝ} (h : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : turnTime t = t + 5 / 16 := by
  rw [turnTime, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

/-- **Where the height goes back the place does not, and the tilt grows.** -/
theorem mem_span_of_le {t t' : ℝ} (htt : t < t')
    (h : turnHeight (turnTime t') ≤ turnHeight (turnTime t)) :
    turnPlace (turnTime t) ≤ turnPlace (turnTime t') ∧ turnTilt t < turnTilt t' := by
  have hv := strictMono_turnTime htt
  obtain ⟨h1, h2⟩ := mem_span_of_turnHeight_le hv h
  refine ⟨monotoneOn_turnPlace ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hv.le, ?_⟩
  have ht : 1 / 8 < t := by
    by_contra hc
    rw [turnTime_of_le (not_lt.1 hc)] at h1
    linarith [not_lt.1 hc]
  have ht' : t' < 7 / 8 := by
    by_contra hc
    rw [turnTime_of_ge (not_lt.1 hc)] at h2
    linarith [not_lt.1 hc]
  rw [turnTilt, turnTilt, plateau_eq_one (by norm_num) ht.le (by linarith),
    plateau_eq_one (by norm_num) (by linarith) ht'.le]
  linarith

/-- The derivative of the height along the parameter. -/
theorem deriv_turnHeight_comp (t : ℝ) :
    deriv (turnHeight ∘ turnTime) t = deriv turnHeight (turnTime t) * deriv turnTime t :=
  deriv_comp t (contDiff_turnHeight.differentiable (by simp) _)
    (contDiff_turnTime.differentiable (by simp) _)

/-- The derivative of the place along the parameter. -/
theorem deriv_turnPlace_comp (t : ℝ) :
    deriv (turnPlace ∘ turnTime) t = deriv turnPlace (turnTime t) * deriv turnTime t :=
  deriv_comp t (contDiff_turnPlace.differentiable (by simp) _)
    (contDiff_turnTime.differentiable (by simp) _)

/-- Near the ends the height grows. -/
theorem deriv_turnHeight_comp_pos {t : ℝ} (h : t ≤ 1 / 8 ∨ 7 / 8 ≤ t) :
    0 < deriv (turnHeight ∘ turnTime) t := by
  rw [deriv_turnHeight_comp]
  refine mul_pos ?_ (deriv_turnTime_pos t)
  rcases h with h | h
  · rw [turnTime_of_le h, (hasDerivAt_turnHeight_upper (by linarith)).deriv]
    exact deriv_arcHeight_pos (by linarith)
  · rw [turnTime_of_ge h, (hasDerivAt_turnHeight_lower (by linarith)).deriv, neg_pos]
    exact deriv_arcHeight_neg (by linarith)

/-- The derivative of the place between the outer slides. -/
theorem hasDerivAt_turnPlace {v : ℝ} (h : v ∈ Ioo (1 / 12 : ℝ) (4 / 3)) :
    HasDerivAt turnPlace (2 * deriv turnStep (8 * v - 4) + 2 * deriv turnStep (8 * v - 7)) v := by
  have hd : ∀ c : ℝ, HasDerivAt (fun v : ℝ => turnStep (8 * v - c))
      (deriv turnStep (8 * v - c) * 8) v := fun c =>
    ((contDiff_turnStep.differentiable (by simp)) _).hasDerivAt.comp v
      (by simpa using ((hasDerivAt_id v).const_mul 8).sub_const c)
  refine ((((hd 4).const_mul (1 / 4)).const_add (3 / 8)).add ((hd 7).const_mul (1 / 4))
    |>.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h.1 h.2] with w hw
  simp only [turnPlace, turnStep_of_ge (s := 8 * w) (by linarith [hw.1]),
    turnStep_of_le (s := 8 * w - 11) (by linarith [hw.2]), Pi.add_apply]
  ring

/-- Where the height does not grow, the parameter is between the turns. -/
theorem turnTime_mem_of_deriv_le {t : ℝ} (h : deriv (turnHeight ∘ turnTime) t ≤ 0) :
    turnTime t ∈ Icc (9 / 16 : ℝ) (15 / 16) ∧ t ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_turnHeight_comp] at h
    have h' : deriv turnHeight (turnTime t) ≤ 0 :=
      le_of_not_gt fun hc => h.not_gt (mul_pos hc (deriv_turnTime_pos t))
    constructor <;> by_contra hc
    · rw [(hasDerivAt_turnHeight_upper (by linarith [not_le.1 hc])).deriv] at h'
      exact h'.not_gt (deriv_arcHeight_pos (by linarith [not_le.1 hc]))
    · rw [(hasDerivAt_turnHeight_lower (by linarith [not_le.1 hc])).deriv, neg_nonpos] at h'
      exact h'.not_gt (deriv_arcHeight_neg (by linarith [not_le.1 hc]))
  · exact not_le.1 fun hc => h.not_gt (deriv_turnHeight_comp_pos (Or.inl hc))
  · exact not_le.1 fun hc => h.not_gt (deriv_turnHeight_comp_pos (Or.inr hc))

/-- Where the height does not grow, the place does not fall. -/
theorem deriv_turnPlace_comp_nonneg {t : ℝ} (h : deriv (turnHeight ∘ turnTime) t ≤ 0) :
    0 ≤ deriv (turnPlace ∘ turnTime) t := by
  obtain ⟨hv, -⟩ := turnTime_mem_of_deriv_le h
  rw [deriv_turnPlace_comp, (hasDerivAt_turnPlace ⟨by linarith [hv.1], by linarith [hv.2]⟩).deriv]
  refine mul_nonneg ?_ (deriv_turnTime_pos t).le
  have ha : ∀ s, 0 ≤ deriv turnStep s := deriv_smoothStep_nonneg (by norm_num)
  linarith [ha (8 * turnTime t - 4), ha (8 * turnTime t - 7)]

/-- **The curve is regular**: at a turn its place grows. -/
theorem deriv_turnPlace_comp_pos {t : ℝ} (h : deriv (turnHeight ∘ turnTime) t = 0) :
    0 < deriv (turnPlace ∘ turnTime) t := by
  obtain ⟨hv, -⟩ := turnTime_mem_of_deriv_le h.le
  rw [deriv_turnHeight_comp, mul_eq_zero, or_iff_left (deriv_turnTime_pos t).ne'] at h
  rw [deriv_turnPlace_comp, (hasDerivAt_turnPlace ⟨by linarith [hv.1], by linarith [hv.2]⟩).deriv]
  refine mul_pos ?_ (deriv_turnTime_pos t)
  have ha : ∀ s, 0 ≤ deriv turnStep s := deriv_smoothStep_nonneg (by norm_num)
  have hp : ∀ s ∈ Ioo (1 / 3 : ℝ) (2 / 3), 0 < deriv turnStep s := fun s hs =>
    deriv_smoothStep_pos (by norm_num) hs
  set v := turnTime t
  rcases lt_or_ge v (3 / 4) with hc | hc
  · rw [(hasDerivAt_turnHeight_upper (by linarith)).deriv] at h
    have e : 8 * v - 4 = 1 / 2 := by
      rcases lt_trichotomy (8 * v - 4) (1 / 2) with h1 | h1 | h1
      · exact absurd h (deriv_arcHeight_pos h1).ne'
      · exact h1
      · exact absurd h (deriv_arcHeight_neg h1).ne
    linarith [ha (8 * v - 7), hp (8 * v - 4) (by rw [e]; constructor <;> norm_num)]
  · rw [(hasDerivAt_turnHeight_lower (by linarith)).deriv, neg_eq_zero] at h
    have e : 8 * v - 7 = 1 / 2 := by
      rcases lt_trichotomy (8 * v - 7) (1 / 2) with h1 | h1 | h1
      · exact absurd h (deriv_arcHeight_pos h1).ne'
      · exact h1
      · exact absurd h (deriv_arcHeight_neg h1).ne
    linarith [ha (8 * v - 4), hp (8 * v - 7) (by rw [e]; constructor <;> norm_num)]

/-- The derivative of the tilt between the outer parts. -/
theorem deriv_turnTilt {t : ℝ} (h : t ∈ Ioo (1 / 8 : ℝ) (7 / 8)) : deriv turnTilt t = 1 / 4 := by
  have h0 : HasDerivAt (fun t : ℝ => (t - 1 / 2) / 4) (1 / 4) t := by
    exact ((hasDerivAt_id t).sub_const (1 / 2)).div_const 4
  refine (h0.congr_of_eventuallyEq (f₁ := turnTilt) ?_).deriv
  · filter_upwards [Ioo_mem_nhds h.1 h.2] with w hw
    rw [turnTilt, plateau_eq_one (by norm_num) hw.1.le hw.2.le, mul_one]

end BordismPresentation.ModularFunctor

end
