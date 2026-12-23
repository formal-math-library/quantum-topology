import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The kink and its smoothings as plane curves with heights

The kink with the branch of negative parameter above, the oval and the line into which one
smoothing falls apart, and their deformations into straight lines and a round circle: the
conditions under which these are embedded curves, in coordinates.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.LineKink

/-- The height of the kink. -/
def kinkZ (τ : ℝ) : ℝ := bend (kinkU τ ^ 2) * smoothTransition (-τ)

/-- A height that falls along the whole loop. -/
def slant (τ : ℝ) : ℝ := -τ / 16 * (1 - smoothTransition (τ ^ 2 - 25))

lemma contDiff_kinkZ : ContDiff ℝ ∞ kinkZ :=
  (contDiff_bend.comp (contDiff_kinkU.pow 2)).mul (smoothTransition.contDiff.comp contDiff_neg)

lemma contDiff_slant : ContDiff ℝ ∞ slant := by unfold slant; fun_prop

lemma slant_of_sq_le {τ : ℝ} (h : τ ^ 2 ≤ 25) : slant τ = -τ / 16 := by
  simp [slant, smoothTransition.zero_of_nonpos (show τ ^ 2 - 25 ≤ 0 by linarith)]

lemma slant_of_le_sq {τ : ℝ} (h : 26 ≤ τ ^ 2) : slant τ = 0 := by
  simp [slant, smoothTransition.one_of_one_le (show 1 ≤ τ ^ 2 - 25 by linarith)]

lemma abs_slant_le (τ : ℝ) : |slant τ| ≤ 3 / 8 := by
  rcases le_or_gt 26 (τ ^ 2) with h | h
  · simp [slant_of_le_sq h]; norm_num
  · have h1 := smoothTransition.nonneg (τ ^ 2 - 25)
    have h2 := smoothTransition.le_one (τ ^ 2 - 25)
    have h3 : |τ| ≤ 6 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [slant, abs_mul, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.2 h2)]
    norm_num
    nlinarith [abs_nonneg τ]

lemma sq_lt_of_kinkU_lt {τ : ℝ} (h : kinkU τ < 3) : τ ^ 2 < 15 :=
  lt_of_not_ge fun h' => h.ne (kinkU_of_le_sq h')

lemma kinkP_abs (τ : ℝ) : kinkP |τ| = kinkP τ := by
  rcases abs_choice τ with e | e <;> rw [e]
  exact kinkP_neg τ

lemma kinkU_abs (τ : ℝ) : kinkU |τ| = kinkU τ := congrArg stop (kinkP_abs τ)

lemma pi_lt_abs_of_three_le {τ : ℝ} (h : 3 ≤ kinkP τ) : π < |τ| :=
  pi_lt_of_three_le_kinkP (abs_nonneg τ) (kinkP_abs τ ▸ h)

lemma three_le_kinkP_of_kinkU {τ : ℝ} (h : ¬kinkU τ < 3) : 3 ≤ kinkP τ :=
  not_lt.1 fun hP => h (stop_lt_three hP)

lemma deriv_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have h : deriv (fun y => f (-y)) x = -deriv f (-x) := deriv_comp_neg f x
  rw [show (fun y => f (-y)) = f from funext hf] at h
  linarith

lemma deriv_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (x : ℝ) : deriv f (-x) = deriv f x := by
  have h : deriv (fun y => f (-y)) x = -deriv f (-x) := deriv_comp_neg f x
  rw [show (fun y => f (-y)) = fun y => -f y from funext hf, deriv.fun_neg] at h
  linarith

lemma mul_deriv_kinkU_nonneg (τ : ℝ) : 0 ≤ τ * deriv kinkU τ := by
  have key : ∀ a, 0 < a → 0 ≤ deriv kinkU a := fun a ha => by
    rw [show kinkU = stop ∘ kinkP from rfl, deriv_comp a (contDiff_stop.differentiable (by simp) _)
      (contDiff_kinkP.differentiable (by simp) _)]
    refine mul_nonneg ?_ (deriv_kinkP_pos ha).le
    rcases lt_or_ge (kinkP a) 3 with h | h
    · exact (deriv_stop_pos h).le
    · rw [IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
        rw [stop_of_ge h]; exact stop_le_three y)]
  rcases lt_trichotomy τ 0 with h | h | h
  · have := key (-τ) (by linarith)
    rw [deriv_even kinkU_neg] at this
    nlinarith
  · simp [h]
  · exact mul_nonneg h.le (key τ h)

/-- The coordinate `u` is stationary only at `0` and where it has stopped. -/
lemma eq_zero_or_stopped {τ : ℝ} (h : deriv kinkU τ = 0) : τ = 0 ∨ 3 ≤ kinkP τ := by
  by_contra! hn
  rcases hn.1.lt_or_gt with hτ | hτ
  · have := deriv_kinkU_pos (show 0 < -τ by linarith) (by rw [kinkP_neg]; exact hn.2)
    rw [deriv_even kinkU_neg, h] at this
    simp at this
  · exact (deriv_kinkU_pos hτ hn.2).ne' h

lemma deriv_kinkW_zero : deriv kinkW 0 = 4 := by
  rw [(hasDerivAt_kinkW 0).deriv, tail_eq_zero (by norm_num),
    deriv_smoothTransition_eq_zero (.inl (by norm_num))]
  simp

lemma deriv_kinkW_neg_of_abs {τ : ℝ} (h : π / 2 < |τ|) : deriv kinkW τ < 0 := by
  have := deriv_kinkW_neg h
  rcases abs_choice τ with e | e <;> rw [e] at this
  · exact this
  · rwa [deriv_odd kinkW_neg] at this

/-- The shadow of the kink is immersed. -/
lemma deriv_kink_ne_zero (τ : ℝ) : deriv kinkU τ ≠ 0 ∨ deriv kinkW τ ≠ 0 := by
  by_cases h : deriv kinkU τ = 0
  · refine .inr ?_
    rcases eq_zero_or_stopped h with rfl | hP
    · simp [deriv_kinkW_zero]
    · exact (deriv_kinkW_neg_of_abs (by linarith [pi_lt_abs_of_three_le hP, pi_pos])).ne
  · exact .inl h

lemma eq_zero_or_pi_of_kinkW {τ : ℝ} (h : kinkW τ = 0) : τ = 0 ∨ τ = π ∨ τ = -π := by
  have key : ∀ a, 0 < a → kinkW a = 0 → a = π := fun a ha e => by
    by_contra hp
    rcases lt_or_gt_of_ne hp with h | h
    · exact (kinkW_pos ha h).ne' e
    · exact (kinkW_neg_of_pi_lt h).ne e
  rcases lt_trichotomy τ 0 with hτ | hτ | hτ
  · exact .inr (.inr (by linarith [key (-τ) (by linarith) (by simp [kinkW_neg, h])]))
  · exact .inl hτ
  · exact .inr (.inl (key τ hτ h))

/-- An odd coordinate that is monotone where `u` has stopped separates the stopped points of two
sides. -/
lemma eq_of_stopped {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (hf : StrictAntiOn f (Ici π))
    (h0 : f π ≤ 0) {a b : ℝ} (ha : π < |a|) (hb : π < |b|) (e : f a = f b) : a = b := by
  have neg : ∀ {x}, π < x → f x < 0 := fun hx =>
    (hf (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx).trans_le h0
  rcases le_or_gt 0 a with sa | sa <;> rcases le_or_gt 0 b with sb | sb
  · rw [abs_of_nonneg sa] at ha; rw [abs_of_nonneg sb] at hb
    exact hf.injOn (mem_Ici.2 ha.le) (mem_Ici.2 hb.le) e
  · rw [abs_of_nonneg sa] at ha; rw [abs_of_neg sb] at hb
    linarith [neg ha, neg hb, hodd b]
  · rw [abs_of_neg sa] at ha; rw [abs_of_nonneg sb] at hb
    linarith [neg ha, neg hb, hodd a]
  · rw [abs_of_neg sa] at ha; rw [abs_of_neg sb] at hb
    linarith [hf.injOn (mem_Ici.2 ha.le) (mem_Ici.2 hb.le)
      (show f (-a) = f (-b) by rw [hodd, hodd, e])]

lemma strictAntiOn_mixW {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (fun τ => (1 - s) * kinkW τ + s * -τ) (Ici π) := by
  intro a ha b hb hab
  have h := strictAntiOn_kinkW (mem_Ici.2 (by linarith [ha.out, pi_pos]))
    (mem_Ici.2 (by linarith [hb.out, pi_pos])) hab
  rcases hs.1.eq_or_lt with rfl | h0
  · simpa using h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hs.2))
      (mul_lt_mul_of_pos_left (by linarith) h0)

/-- Raising the kink to the slanted height passes through embedded curves. -/
lemma kink_raise_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {a b : ℝ} (hu : kinkU a = kinkU b)
    (hw : kinkW a = kinkW b) (hz : (1 - s) * kinkZ a + s * slant a = (1 - s) * kinkZ b +
        s * slant b) :
    a = b := by
  by_cases hlt : kinkU a < 3
  · rcases eq_or_eq_neg_of_kinkU_eq hu hlt with h | h
    · exact h.symm
    have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ((1 - s) * kinkZ (-π) + s * slant (-π)) -
        ((1 - s) * kinkZ π + s * slant π) := fun s hs => by
      have h1 : π ^ 2 ≤ 25 := by nlinarith [pi_pos, pi_lt_d2]
      rw [slant_of_sq_le h1, slant_of_sq_le (by simpa using h1)]
      simp only [kinkZ, kinkU_neg, kinkU_pi, neg_neg,
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ π by linarith [pi_gt_three]),
        smoothTransition.zero_of_nonpos (show -π ≤ 0 by linarith [pi_pos])]
      have := bend_pos (show (0 : ℝ) ^ 2 < 1 / 4 by norm_num)
      rcases hs.1.eq_or_lt with rfl | h0
      · ring_nf at this ⊢; linarith
      · have h2 := mul_nonneg (sub_nonneg.2 hs.2) this.le
        have h3 := mul_pos h0 pi_pos
        ring_nf at h2 h3 ⊢
        linarith
    have h0 : kinkW a = 0 := by rw [h, kinkW_neg] at hw; linarith
    rcases eq_zero_or_pi_of_kinkW h0 with rfl | rfl | rfl
    · simp [h]
    · subst h; linarith [hpos s hs]
    · rw [neg_neg] at h; subst h; linarith [hpos s hs]
  · exact eq_of_stopped kinkW_neg (strictAntiOn_kinkW.mono
      (Ici_subset_Ici.2 (by linarith [pi_pos])))
      kinkW_pi.le (pi_lt_abs_of_three_le (three_le_kinkP_of_kinkU hlt))
      (pi_lt_abs_of_three_le (three_le_kinkP_of_kinkU (hu ▸ hlt))) hw

/-- Straightening the coordinate `w` of the slanted kink passes through embedded curves. -/
lemma kink_straighten_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (hu : kinkU a = kinkU b) (hw : (1 - s) * kinkW a + s * -a = (1 - s) * kinkW b + s * -b)
    (hz : slant a = slant b) : a = b := by
  by_cases hlt : kinkU a < 3
  · have h25 : a ^ 2 ≤ 25 := by linarith [sq_lt_of_kinkU_lt hlt]
    rcases eq_or_eq_neg_of_kinkU_eq hu hlt with h | h
    · exact h.symm
    subst h
    rw [slant_of_sq_le h25, slant_of_sq_le (by simpa using h25)] at hz
    linarith
  · refine eq_of_stopped (f := fun τ => (1 - s) * kinkW τ + s * -τ)
      (fun x => by simp only [kinkW_neg]; ring) (strictAntiOn_mixW hs) ?_
      (pi_lt_abs_of_three_le (three_le_kinkP_of_kinkU hlt))
      (pi_lt_abs_of_three_le (three_le_kinkP_of_kinkU (hu ▸ hlt))) hw
    nlinarith [kinkW_pi, pi_pos, hs.1]

/-- On the slanted kink, and while it is straightened, either `w` or the height moves. -/
lemma deriv_mixW_ne_zero_or {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    (1 - s) * deriv kinkW τ + s * -1 < 0 ∨ deriv slant τ = -(1 / 16) := by
  rcases lt_or_ge (τ ^ 2) 25 with h | h
  · have e : slant =ᶠ[𝓝 τ] fun y => -y / 16 := by
      filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const h] with y hy
      exact slant_of_sq_le hy.le
    refine .inr ?_
    rw [e.deriv_eq, ((hasDerivAt_neg' τ).div_const 16).deriv]
    norm_num
  · refine .inl ?_
    have hd := deriv_kinkW_neg_of_abs (τ := τ) (by
      have : 5 ≤ |τ| := by nlinarith [sq_abs τ, abs_nonneg τ]
      linarith [pi_lt_d2])
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [sub_nonneg.2 hs.2]

/-- Bringing the smoothing towards a monotone curve passes through embedded curves. -/
lemma smoothed_straighten_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (hu : kinkU a = kinkU b) (hw : (1 - s) * smoothedW a + s * a = (1 - s) * smoothedW b + s * b) :
    a = b := by
  set f : ℝ → ℝ := fun τ => (1 - s) * smoothedW τ + s * τ
  have hodd : ∀ x, f (-x) = -f x := fun x => by simp only [f, smoothedW_neg]; ring
  have hpos : ∀ x, 0 < x → 0 < f x := fun x hx => by
    have := smoothedW_pos hx
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa [f]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) this.le) (mul_pos h0 hx)
  by_cases hlt : kinkU a < 3
  · rcases eq_or_eq_neg_of_kinkU_eq hu hlt with h | h
    · exact h.symm
    subst h
    have h0 : f a = 0 := by linarith [hodd a, show f a = f (-a) from hw]
    rcases lt_trichotomy a 0 with ha | ha | ha
    · linarith [hpos (-a) (by linarith), hodd a]
    · simp [ha]
    · linarith [hpos a ha]
  · have hP : ∀ x, π ≤ x → 3 ≤ kinkP x → 0 < deriv f x := fun x hx hP => by
      have h := deriv_smoothedW_pos (by linarith [pi_pos]) hP
      have hd : HasDerivAt f ((1 - s) * deriv smoothedW x + s * 1) x :=
        ((contDiff_smoothedW.differentiable (by simp) x).hasDerivAt.const_mul _).add
          ((hasDerivAt_id' x).const_mul _)
      rw [hd.deriv]
      rcases hs.1.eq_or_lt with rfl | h0
      · simpa
      · nlinarith [sub_nonneg.2 hs.2]
    have key : ∀ {x y}, 0 ≤ x → 0 ≤ y → 3 ≤ kinkP x → 3 ≤ kinkP y → f x = f y → x = y := by
      intro x y hx hy hPx hPy e
      have hm : StrictMonoOn f (Ici (min x y)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun z hz => ?_
        · exact ((continuous_const.mul contDiff_smoothedW.continuous).add
            (continuous_const.mul continuous_id)).continuousOn
        rw [interior_Ici, mem_Ioi] at hz
        have hz0 : min x y < z := hz
        have h3 : 3 ≤ kinkP (min x y) := by
          rcases min_choice x y with h | h <;> rw [h] <;> assumption
        exact hP z (by linarith [pi_lt_of_three_le_kinkP (le_min hx hy) h3])
          (h3.trans (strictMonoOn_kinkP.monotoneOn (le_min hx hy)
            (mem_Ici.2 ((le_min hx hy).trans hz0.le)) hz0.le))
      exact hm.injOn (mem_Ici.2 (min_le_left x y)) (mem_Ici.2 (min_le_right x y)) e
    have ha := three_le_kinkP_of_kinkU hlt
    have hb := three_le_kinkP_of_kinkU (hu ▸ hlt)
    have he : f a = f b := hw
    rcases le_or_gt 0 a with sa | sa <;> rcases le_or_gt 0 b with sb | sb
    · exact key sa sb ha hb he
    · linarith [hpos a (by linarith [pi_lt_of_three_le_kinkP sa ha, pi_pos]),
        hpos (-b) (by linarith), hodd b]
    · linarith [hpos b (by linarith [pi_lt_of_three_le_kinkP sb hb, pi_pos]),
        hpos (-a) (by linarith), hodd a]
    · linarith [key (x := -a) (y := -b) (by linarith) (by linarith) (by rwa [kinkP_neg])
        (by rwa [kinkP_neg]) (by rw [hodd, hodd, he])]

/-- The smoothing and its deformation have immersed shadow. -/
lemma deriv_smoothed_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    deriv kinkU τ ≠ 0 ∨ 0 < (1 - s) * deriv smoothedW τ + s * 1 := by
  by_cases h : deriv kinkU τ = 0
  · refine .inr ?_
    have hd : 0 < deriv smoothedW τ := by
      rcases eq_zero_or_stopped h with rfl | hP
      · have e : smoothedW =ᶠ[𝓝 0] kinkW := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
          exact smoothedW_of_abs_lt (by simpa [Real.dist_eq] using hy)
        rw [e.deriv_eq, deriv_kinkW_zero]; norm_num
      · rcases le_or_gt 0 τ with hτ | hτ
        · exact deriv_smoothedW_pos hτ hP
        · rw [← deriv_odd smoothedW_neg τ]
          exact deriv_smoothedW_pos (by linarith) (by rwa [kinkP_neg])
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa
    · nlinarith [sub_nonneg.2 hs.2]
  · exact .inl h

lemma abs_le_smoothingWidth (p : ℝ) : |p| ≤ smoothingWidth p :=
  abs_le_sqrt (le_add_of_nonneg_right (by linarith [bend_nonneg (p ^ 2)]))

lemma smoothingWidth_lt (p : ℝ) : smoothingWidth p < |p| + 1 := by
  rw [smoothingWidth, Real.sqrt_lt' (by positivity)]
  have h : bend (p ^ 2) ≤ 1 / 16 :=
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num)
  nlinarith [sq_abs p, abs_nonneg p]

lemma stop_smoothingWidth_pos (p : ℝ) : 0 < stop (smoothingWidth p) := by
  rcases lt_or_ge (smoothingWidth p) 3 with h | h
  · exact (stop_of_le (show (0 : ℝ) ≤ 2 by norm_num)).symm.trans_lt
      (strictMonoOn_stop (mem_Iic.2 (by norm_num)) h.le (smoothingWidth_pos p))
  · rw [stop_of_ge h]; norm_num

/-- The cut-off of the far half of the oval. -/
def ovalFar (θ : ℝ) : ℝ := smoothTransition (2 * cos θ + 1)

/-- The coordinate `u` of the oval; its coordinate `w` is `4 sin θ`. -/
def ovalU (θ : ℝ) : ℝ :=
  (1 - ovalFar θ) * -smoothingWidth (4 * sin θ) + ovalFar θ * (-10 - 2 * cos θ)

lemma contDiff_ovalU : ContDiff ℝ ∞ ovalU := by
  have := contDiff_smoothingWidth
  unfold ovalU ovalFar; fun_prop

lemma ovalFar_mem (θ : ℝ) : ovalFar θ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma ovalU_neg (θ : ℝ) : ovalU θ < 0 := by
  obtain ⟨h0, h1⟩ := ovalFar_mem θ
  have hr := smoothingWidth_pos (4 * sin θ)
  have hc := neg_one_le_cos θ
  rcases h0.eq_or_lt with e | e
  · simp [ovalU, ← e, hr]
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (by linarith))
      (mul_neg_of_pos_of_neg e (by linarith))

/-- Rounding the oval passes through embedded curves. -/
lemma oval_round_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {a b : ℝ} (hw : sin a = sin b)
    (hu : (1 - s) * ovalU a + s * (-8 - 4 * cos a) = (1 - s) * ovalU b + s * (-8 - 4 * cos b)) :
    cos a = cos b := by
  have key : ∀ a b, sin a = sin b → cos b = -cos a → 0 < cos a →
      (1 - s) * ovalU a + s * (-8 - 4 * cos a) < (1 - s) * ovalU b + s * (-8 - 4 * cos b) := by
    intro a b hw hc ha
    have h1 : ovalU a < ovalU b := by
      have ea : ovalU a = -10 - 2 * cos a := by
        simp [ovalU, ovalFar, smoothTransition.one_of_one_le (show 1 ≤ 2 * cos a + 1 by linarith)]
      obtain ⟨h0, h1⟩ := ovalFar_mem b
      have hr : smoothingWidth (4 * sin b) < 10 := by
        have : |4 * sin b| ≤ 4 := by
          rw [abs_mul]; norm_num; exact abs_sin_le_one b
        linarith [smoothingWidth_lt (4 * sin b)]
      rw [ea, ovalU]
      nlinarith
    rcases hs.2.eq_or_lt with rfl | h2
    · linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (sub_pos.2 h2))
        (mul_le_mul_of_nonneg_left (by linarith) hs.1)
  have e : cos b = cos a ∨ cos b = -cos a := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, cos_sq', cos_sq', hw]
  rcases e with e | e
  · exact e.symm
  rcases lt_trichotomy (cos a) 0 with h | h | h
  · linarith [key b a hw.symm (by linarith) (by linarith)]
  · linarith
  · linarith [key a b hw e h]

/-- The oval and its rounding are immersed. -/
lemma deriv_oval_round_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    cos θ ≠ 0 ∨ (1 - s) * deriv ovalU θ + s * (4 * sin θ) ≠ 0 := by
  by_cases hc : cos θ = 0
  · refine .inr ?_
    have hX : ovalFar θ = 1 := smoothTransition.one_of_one_le (by simp [hc])
    have hdX := hasDerivAt_step (((hasDerivAt_cos θ).const_mul 2).add_const 1)
    rw [deriv_smoothTransition_eq_zero (.inr (by simp [hc])), zero_mul] at hdX
    have hr : HasDerivAt (fun y => -smoothingWidth (4 * sin y))
        (-(deriv smoothingWidth (4 * sin θ) * (4 * cos θ))) θ :=
      ((contDiff_smoothingWidth.differentiable (by simp) _).hasDerivAt.comp θ
        ((hasDerivAt_sin θ).const_mul 4)).neg
    have hd : HasDerivAt ovalU _ θ := ((hdX.const_sub 1).mul hr).add
      (hdX.mul (((hasDerivAt_cos θ).const_mul 2).const_sub (-10)))
    have hd' : deriv ovalU θ = 2 * sin θ := by
      rw [hd.deriv]
      simp [show smoothTransition (2 * cos θ + 1) = 1 from hX]
    have hs0 : sin θ ≠ 0 := fun h => by simpa [h, hc] using sin_sq_add_cos_sq θ
    rw [hd', show (1 - s) * (2 * sin θ) + s * (4 * sin θ) = (2 + 2 * s) * sin θ by ring]
    exact mul_ne_zero (by linarith [hs.1]) hs0
  · exact .inl hc

end Canon.Skein.LineKink
