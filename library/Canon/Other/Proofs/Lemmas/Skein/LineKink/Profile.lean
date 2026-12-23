import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Skein.ModelBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The profile of a kink on a straight line

In coordinates `(u, w)` of a plane the kink is the curve `τ ↦ (kinkU τ, kinkW τ)`. It is the line
`u = 3`, `w = -τ` for `τ² ≥ 15`, crosses itself along `w = ±u` at the origin, for `τ = ±π`, and
closes a loop on the side `u < 0`. Its coordinate `u` is even and increases with `|τ|` until it is
`3`; its coordinate `w` is odd. The curve `τ ↦ (kinkU τ, smoothedW τ)` is its smoothing into one
line.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.LineKink

lemma hasDerivAt_step {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => smoothTransition (f y)) (deriv smoothTransition (f x) * f') x :=
  ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x hf

/-- A smooth odd version of the sign, equal to it off `(-1, 1)`. -/
def signum (τ : ℝ) : ℝ := smoothTransition τ - smoothTransition (-τ)

lemma signum_neg (τ : ℝ) : signum (-τ) = -signum τ := by simp [signum]

lemma signum_of_one_le {τ : ℝ} (h : 1 ≤ τ) : signum τ = 1 := by
  simp [signum, smoothTransition.one_of_one_le h,
    smoothTransition.zero_of_nonpos (show -τ ≤ 0 by linarith)]

lemma signum_pos {τ : ℝ} (h : 0 < τ) : 0 < signum τ := by
  simp [signum, smoothTransition.zero_of_nonpos (show -τ ≤ 0 by linarith),
    smoothTransition.pos_of_pos h]

lemma contDiff_signum : ContDiff ℝ ∞ signum :=
  smoothTransition.contDiff.sub (smoothTransition.contDiff.comp contDiff_neg)

/-- The step that leads into the straight tails. -/
def tail (τ : ℝ) : ℝ := smoothTransition ((τ ^ 2 - 12) / 3)

lemma tail_eq_zero {τ : ℝ} (h : τ ^ 2 ≤ 12) : tail τ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma tail_eq_one {τ : ℝ} (h : 15 ≤ τ ^ 2) : tail τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma contDiff_tail : ContDiff ℝ ∞ tail := by unfold tail; fun_prop

/-- The coordinate `w` of the kink. -/
def kinkW (τ : ℝ) : ℝ := (1 - tail τ) * (4 * sin τ) + tail τ * -τ

lemma kinkW_neg (τ : ℝ) : kinkW (-τ) = -kinkW τ := by simp [kinkW, tail]; ring

lemma kinkW_of_sq_le {τ : ℝ} (h : τ ^ 2 ≤ 12) : kinkW τ = 4 * sin τ := by
  simp [kinkW, tail_eq_zero h]

lemma kinkW_of_le_sq {τ : ℝ} (h : 15 ≤ τ ^ 2) : kinkW τ = -τ := by simp [kinkW, tail_eq_one h]

lemma contDiff_kinkW : ContDiff ℝ ∞ kinkW := by
  have := contDiff_tail
  unfold kinkW; fun_prop

lemma hasDerivAt_kinkW (τ : ℝ) : HasDerivAt kinkW
    ((1 - tail τ) * (4 * cos τ) - tail τ
      + deriv smoothTransition ((τ ^ 2 - 12) / 3) * (2 * τ / 3) * (-τ - 4 * sin τ)) τ := by
  have ht : HasDerivAt tail (deriv smoothTransition ((τ ^ 2 - 12) / 3) * (2 * τ / 3)) τ := by
    have h := ((hasDerivAt_pow 2 τ).sub_const 12).div_const 3
    have h' := hasDerivAt_step h
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h'
    exact h'
  have h := ((ht.const_sub 1).mul ((hasDerivAt_sin τ).const_mul 4)).add
    (ht.mul (hasDerivAt_id τ).neg)
  refine HasDerivAt.congr_deriv h ?_
  simp
  ring

/-- Past the top of the loop the coordinate `w` decreases. -/
lemma deriv_kinkW_neg {τ : ℝ} (h : π / 2 < τ) : deriv kinkW τ < 0 := by
  have h3 := pi_gt_three
  have h4 := pi_lt_d2
  rw [(hasDerivAt_kinkW τ).deriv]
  rcases le_or_gt 15 (τ ^ 2) with h15 | h15
  · rw [tail_eq_one h15, deriv_smoothTransition_eq_zero (.inr (by linarith))]
    norm_num
  · have hτ : τ < 3.9 := by nlinarith
    have hc : cos τ < 0 := cos_neg_of_pi_div_two_lt_of_lt h (by linarith)
    have ht : tail τ ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have h1 : (1 - tail τ) * (4 * cos τ) - tail τ < 0 := by
      rcases ht.2.eq_or_lt with e | e
      · simp [e]
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 e) hc, ht.1]
    refine lt_of_le_of_lt (add_le_of_nonpos_right ?_) h1
    rcases le_or_gt (τ ^ 2) 12 with h12 | h12
    · rw [deriv_smoothTransition_eq_zero (.inl (by linarith))]; simp
    · have hd : 0 ≤ deriv smoothTransition ((τ ^ 2 - 12) / 3) :=
        smoothTransition.monotone.deriv_nonneg
      have hπ : π < τ := by nlinarith
      have hs : -(τ - π) ≤ sin τ := by
        have := sin_le (show 0 ≤ τ - π by linarith)
        rw [sin_sub_pi] at this
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd (by linarith))
        (by nlinarith)

lemma strictAntiOn_kinkW : StrictAntiOn kinkW (Ici (π / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) contDiff_kinkW.continuous.continuousOn fun τ hτ =>
    deriv_kinkW_neg (by simpa using hτ)

lemma kinkW_pi : kinkW π = 0 := by
  rw [kinkW_of_sq_le (by nlinarith [pi_lt_d2, pi_pos]), sin_pi, mul_zero]

lemma kinkW_pos {τ : ℝ} (h0 : 0 < τ) (h : τ < π) : 0 < kinkW τ := by
  rw [kinkW_of_sq_le (by nlinarith [pi_lt_d2])]
  exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi h0 h)

lemma kinkW_neg_of_pi_lt {τ : ℝ} (h : π < τ) : kinkW τ < 0 :=
  kinkW_pi ▸ strictAntiOn_kinkW (mem_Ici.2 (by linarith [pi_pos]))
    (mem_Ici.2 (by linarith [pi_pos])) h

/-- The cut-off of the far half of the loop. -/
def farHalf (τ : ℝ) : ℝ := smoothTransition (2 * cos τ + 1) * (1 - tail τ)

/-- The coordinate `u` before it is stopped at `3`. -/
def kinkP (τ : ℝ) : ℝ :=
  (1 - farHalf τ) * (-(signum τ * kinkW τ)) + farHalf τ * (-10 - 2 * cos τ)

lemma kinkP_neg (τ : ℝ) : kinkP (-τ) = kinkP τ := by
  simp [kinkP, farHalf, tail, signum_neg, kinkW_neg]

lemma contDiff_farHalf : ContDiff ℝ ∞ farHalf := by
  have := contDiff_tail
  unfold farHalf; fun_prop

lemma contDiff_kinkP : ContDiff ℝ ∞ kinkP := by
  have := contDiff_farHalf
  have := contDiff_signum
  have := contDiff_kinkW
  unfold kinkP; fun_prop

lemma kinkP_of_cos_nonneg {τ : ℝ} (h : 0 ≤ cos τ) (h' : τ ^ 2 ≤ 12) :
    kinkP τ = -10 - 2 * cos τ := by
  simp [kinkP, farHalf, tail_eq_zero h', smoothTransition.one_of_one_le
    (show 1 ≤ 2 * cos τ + 1 by linarith)]

lemma farHalf_eq_zero {τ : ℝ} (h : 2 * π / 3 ≤ τ) : farHalf τ = 0 := by
  rcases le_or_gt 15 (τ ^ 2) with h15 | h15
  · simp [farHalf, tail_eq_one h15]
  · have hπ := pi_gt_three
    have hτ : τ < 3.9 := by nlinarith
    have hc : cos τ ≤ -(1 / 2) := by
      rcases le_or_gt τ π with e | e
      · have := cos_le_cos_of_nonneg_of_le_pi (by linarith) e h
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
        linarith
      · have := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ τ - π by linarith)
          (by linarith : π / 3 ≤ π) (by linarith [pi_gt_d2] : τ - π ≤ π / 3)
        rw [cos_sub_pi, cos_pi_div_three] at this
        linarith
    simp [farHalf, smoothTransition.zero_of_nonpos (show 2 * cos τ + 1 ≤ 0 by linarith)]

lemma kinkP_of_two_pi_div_three_le {τ : ℝ} (h : 2 * π / 3 ≤ τ) : kinkP τ = -kinkW τ := by
  simp [kinkP, farHalf_eq_zero h, signum_of_one_le (show 1 ≤ τ by linarith [pi_gt_three])]

lemma deriv_kinkP_pos {τ : ℝ} (h : 0 < τ) : 0 < deriv kinkP τ := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  rcases lt_or_ge τ (π / 2) with h1 | h1
  · have e : kinkP =ᶠ[𝓝 τ] fun y => -10 - 2 * cos y := by
      filter_upwards [Ioo_mem_nhds h h1] with y hy
      exact kinkP_of_cos_nonneg
        (cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], hy.2.le⟩) (by nlinarith [hy.1, hy.2])
    rw [e.deriv_eq, (((hasDerivAt_cos τ).const_mul 2).const_sub (-10)).deriv]
    linarith [sin_pos_of_pos_of_lt_pi h (by linarith)]
  rcases le_or_gt τ (2 * π / 3) with h2 | h2
  · have e : kinkP =ᶠ[𝓝 τ] fun y => (1 - smoothTransition (2 * cos y + 1)) * (-(4 * sin y)) +
        smoothTransition (2 * cos y + 1) * (-10 - 2 * cos y) := by
      filter_upwards [Ioo_mem_nhds (show 1 < τ by linarith) (show τ < 3 by linarith)] with y hy
      have h12 : y ^ 2 ≤ 12 := by nlinarith [hy.1, hy.2]
      simp [kinkP, farHalf, tail_eq_zero h12, kinkW_of_sq_le h12, signum_of_one_le hy.1.le]
    have hX := hasDerivAt_step (((hasDerivAt_cos τ).const_mul 2).add_const 1)
    have hd := ((hX.const_sub 1).mul ((hasDerivAt_sin τ).const_mul 4).neg).add
      (hX.mul (((hasDerivAt_cos τ).const_mul 2).const_sub (-10)))
    rw [e.deriv_eq]
    refine lt_of_lt_of_eq ?_ hd.deriv.symm
    have hs : 0 < sin τ := sin_pos_of_pos_of_lt_pi h (by linarith)
    have hc : cos τ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    have hT : 0 ≤ deriv smoothTransition (2 * cos τ + 1) := smoothTransition.monotone.deriv_nonneg
    set X := smoothTransition (2 * cos τ + 1)
    set T' := deriv smoothTransition (2 * cos τ + 1)
    have k1 : 0 ≤ T' * sin τ * (20 + 4 * cos τ - 8 * sin τ) :=
      mul_nonneg (mul_nonneg hT hs.le) (by linarith [neg_one_le_cos τ, sin_le_one τ])
    have k2 : 0 < (1 - X) * (-(4 * cos τ)) + X * (2 * sin τ) := by
      rcases (smoothTransition.le_one (2 * cos τ + 1)).eq_or_lt with e | e
      · simp [X, e, hs]
      · rcases hc.eq_or_lt with hc0 | hc0
        · exact absurd (smoothTransition.one_of_one_le (by linarith)) e.ne
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) (by linarith))
            (mul_nonneg (smoothTransition.nonneg _) (by linarith))
    simp only [Pi.neg_apply]
    nlinarith
  · have e : kinkP =ᶠ[𝓝 τ] fun y => -kinkW y := by
      filter_upwards [Ioi_mem_nhds h2] with y hy
      exact kinkP_of_two_pi_div_three_le (le_of_lt hy)
    rw [e.deriv_eq, deriv.fun_neg]
    linarith [deriv_kinkW_neg (show π / 2 < τ by linarith)]

lemma strictMonoOn_kinkP : StrictMonoOn kinkP (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_kinkP.continuous.continuousOn fun τ hτ =>
    deriv_kinkP_pos (by simpa using hτ)

lemma kinkP_pi : kinkP π = 0 := by
  rw [kinkP_of_two_pi_div_three_le (by linarith [pi_pos]), kinkW_pi, neg_zero]

/-- The identity up to `2`, stopped at `3`. -/
def stop (x : ℝ) : ℝ := (1 - smoothTransition (x - 2)) * x + smoothTransition (x - 2) * 3

lemma stop_of_le {x : ℝ} (h : x ≤ 2) : stop x = x := by
  simp [stop, smoothTransition.zero_of_nonpos (show x - 2 ≤ 0 by linarith)]

lemma stop_of_ge {x : ℝ} (h : 3 ≤ x) : stop x = 3 := by
  simp [stop, smoothTransition.one_of_one_le (show 1 ≤ x - 2 by linarith)]

lemma contDiff_stop : ContDiff ℝ ∞ stop := by unfold stop; fun_prop

lemma deriv_stop_pos {x : ℝ} (h : x < 3) : 0 < deriv stop x := by
  have hX := hasDerivAt_step ((hasDerivAt_id' x).sub_const 2)
  have hd : HasDerivAt stop _ x := ((hX.const_sub 1).mul (hasDerivAt_id' x)).add (hX.mul_const 3)
  rw [hd.deriv]
  have h1 := smoothTransition.lt_one_of_lt_one (show x - 2 < 1 by linarith)
  have h2 : 0 ≤ deriv smoothTransition (x - 2) := smoothTransition.monotone.deriv_nonneg
  nlinarith [mul_nonneg h2 (show 0 ≤ 3 - x by linarith)]

lemma strictMonoOn_stop : StrictMonoOn stop (Iic 3) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_stop.continuous.continuousOn fun _ hx =>
    deriv_stop_pos (by simpa using hx)

lemma stop_lt_three {x : ℝ} (h : x < 3) : stop x < 3 :=
  (strictMonoOn_stop h.le (mem_Iic.2 le_rfl) h).trans_le (stop_of_ge le_rfl).le

lemma stop_le_three (x : ℝ) : stop x ≤ 3 :=
  (lt_or_ge x 3).elim (fun h => (stop_lt_three h).le) fun h => (stop_of_ge h).le

/-- The coordinate `u` of the kink. -/
def kinkU (τ : ℝ) : ℝ := stop (kinkP τ)

lemma kinkU_neg (τ : ℝ) : kinkU (-τ) = kinkU τ := by simp [kinkU, kinkP_neg]

lemma contDiff_kinkU : ContDiff ℝ ∞ kinkU := contDiff_stop.comp contDiff_kinkP

lemma kinkU_pi : kinkU π = 0 := by rw [kinkU, kinkP_pi, stop_of_le (by norm_num)]

lemma kinkU_of_le_sq {τ : ℝ} (h : 15 ≤ τ ^ 2) : kinkU τ = 3 := by
  wlog hτ : 0 ≤ τ
  · exact kinkU_neg τ ▸ this (by simpa using h) (by linarith [not_le.1 hτ])
  have h3 : 3 ≤ τ := by nlinarith
  rw [kinkU, kinkP_of_two_pi_div_three_le (by linarith [pi_lt_d2]), kinkW_of_le_sq h,
    stop_of_ge (by linarith)]

/-- Below `3` the coordinate `u` determines `|τ|`. -/
lemma eq_or_eq_neg_of_kinkU_eq {τ τ' : ℝ} (h : kinkU τ = kinkU τ') (hlt : kinkU τ < 3) :
    τ' = τ ∨ τ' = -τ := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → kinkU a = kinkU b → kinkU a < 3 → a = b := by
    intro a b ha hb e hlt
    have hP : ∀ c, kinkU c < 3 → kinkP c < 3 := fun c hc => by
      by_contra h
      exact hc.ne (stop_of_ge (not_lt.1 h))
    exact strictMonoOn_kinkP.injOn ha hb
      (strictMonoOn_stop.injOn (hP a hlt).le (hP b (e ▸ hlt)).le e)
  have habs : ∀ c, kinkU |c| = kinkU c := fun c => by
    rcases abs_choice c with e | e <;> rw [e]
    exact kinkU_neg c
  exact abs_eq_abs.1 (key (abs_nonneg τ') (abs_nonneg τ) (by rw [habs, habs, h])
    (by rw [habs, ← h]; exact hlt))

/-- The coordinate `u` is critical only at the far point of the loop and on the tails. -/
lemma deriv_kinkU_pos {τ : ℝ} (h : 0 < τ) (hlt : kinkP τ < 3) : 0 < deriv kinkU τ := by
  rw [show kinkU = stop ∘ kinkP from rfl, deriv_comp τ (contDiff_stop.differentiable (by simp) _)
    (contDiff_kinkP.differentiable (by simp) _)]
  exact mul_pos (deriv_stop_pos hlt) (deriv_kinkP_pos h)

lemma pi_lt_of_three_le_kinkP {τ : ℝ} (h0 : 0 ≤ τ) (h : 3 ≤ kinkP τ) : π < τ := by
  by_contra hle
  have := strictMonoOn_kinkP.monotoneOn h0 (mem_Ici.2 pi_pos.le) (not_lt.1 hle)
  linarith [kinkP_pi]

/-- The step into the part of the smoothing that follows both branches. -/
def branches (τ : ℝ) : ℝ := smoothTransition (τ ^ 2 - 1)

/-- A term that keeps the radicand positive at the origin, where the step vanishes. -/
def origin (τ : ℝ) : ℝ := 1 - smoothTransition (2 * τ ^ 2)

lemma origin_nonneg (τ : ℝ) : 0 ≤ origin τ := sub_nonneg.2 (smoothTransition.le_one _)

lemma origin_eq_zero {τ : ℝ} (h : 1 / 2 ≤ τ ^ 2) : origin τ = 0 :=
  sub_eq_zero.2 (smoothTransition.one_of_one_le (by linarith)).symm

/-- The coordinate `w` of the smoothing into one line. -/
def smoothedW (τ : ℝ) : ℝ := (1 - branches τ) * kinkW τ +
  branches τ * (signum τ * √(kinkW τ ^ 2 + 4 * bend (kinkU τ ^ 2) + origin τ))

lemma smoothedW_neg (τ : ℝ) : smoothedW (-τ) = -smoothedW τ := by
  simp [smoothedW, branches, origin, kinkW_neg, signum_neg, kinkU_neg]; ring

lemma radicand_pos (τ : ℝ) :
    0 < kinkW τ ^ 2 + 4 * bend (kinkU τ ^ 2) + origin τ := by
  wlog h0 : 0 ≤ τ
  · have := this (-τ) (by linarith [not_le.1 h0])
    simpa [origin, kinkW_neg, kinkU_neg] using this
  have hb := bend_nonneg (kinkU τ ^ 2)
  have ho := origin_nonneg τ
  rcases eq_or_ne (kinkW τ) 0 with hw | hw
  · rcases h0.eq_or_lt with rfl | h0
    · have : origin 0 = 1 := by simp [origin, smoothTransition.zero_of_nonpos]
      nlinarith
    · obtain rfl : τ = π := by
        by_contra hp
        rcases lt_or_gt_of_ne hp with hlt | hlt
        · exact (kinkW_pos h0 hlt).ne' hw
        · exact (kinkW_neg_of_pi_lt hlt).ne hw
      have := bend_pos (show kinkU π ^ 2 < 1 / 4 by rw [kinkU_pi]; norm_num)
      nlinarith
  · nlinarith [sq_pos_of_ne_zero hw]

lemma contDiff_smoothedW : ContDiff ℝ ∞ smoothedW := by
  have h1 : ContDiff ℝ ∞ branches := by unfold branches; fun_prop
  have h2 := contDiff_kinkW
  have h3 := contDiff_signum
  have h4 : ContDiff ℝ ∞ origin := by unfold origin; fun_prop
  exact ((contDiff_const.sub h1).mul h2).add (h1.mul (h3.mul
    ((((h2.pow 2).add (contDiff_const.mul (contDiff_bend.comp (contDiff_kinkU.pow 2)))).add
      h4).sqrt fun τ => (radicand_pos τ).ne')))

lemma smoothedW_of_abs_lt {τ : ℝ} (h : |τ| < 1) : smoothedW τ = kinkW τ := by
  have : τ ^ 2 ≤ 1 := by nlinarith [abs_lt.1 h]
  simp [smoothedW, branches, smoothTransition.zero_of_nonpos (show τ ^ 2 - 1 ≤ 0 by linarith)]

lemma smoothedW_pos {τ : ℝ} (h : 0 < τ) : 0 < smoothedW τ := by
  have hr := mul_pos (signum_pos h) (Real.sqrt_pos.2 (radicand_pos τ))
  rcases (smoothTransition.le_one (τ ^ 2 - 1)).eq_or_lt with e | e
  · simpa [smoothedW, branches, e] using hr
  · have hπ : τ < π := by
      by_contra hle
      exact e.ne (smoothTransition.one_of_one_le (by nlinarith [pi_gt_three, not_lt.1 hle]))
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) (kinkW_pos h hπ))
      (mul_nonneg (smoothTransition.nonneg _) hr.le)

/-- Past the crossing the smoothing follows both branches. -/
lemma smoothedW_of_two_le_sq {τ : ℝ} (h : 2 ≤ τ ^ 2) :
    smoothedW τ = signum τ * √(kinkW τ ^ 2 + 4 * bend (kinkU τ ^ 2)) := by
  simp [smoothedW, branches, origin_eq_zero (show 1 / 2 ≤ τ ^ 2 by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ τ ^ 2 - 1 by linarith)]

lemma smoothedW_of_le_sq {τ : ℝ} (h : 15 ≤ τ ^ 2) : smoothedW τ = τ := by
  wlog hτ : 0 ≤ τ
  · linarith [smoothedW_neg τ, this (τ := -τ) (by simpa using h) (by linarith [not_le.1 hτ])]
  rw [smoothedW_of_two_le_sq (by linarith), kinkU_of_le_sq h, bend_eq_zero (by norm_num),
    kinkW_of_le_sq h, signum_of_one_le (by nlinarith)]
  simp [Real.sqrt_sq hτ]

/-- Where the coordinate `u` has stopped the smoothing increases. -/
lemma deriv_smoothedW_pos {τ : ℝ} (h : 0 ≤ τ) (hP : 3 ≤ kinkP τ) : 0 < deriv smoothedW τ := by
  have hπ := pi_lt_of_three_le_kinkP h hP
  have hπ' := pi_gt_three
  have e : smoothedW =ᶠ[𝓝 τ] fun y => -kinkW y := by
    filter_upwards [Ioi_mem_nhds hπ,
      contDiff_kinkP.continuous.continuousAt.eventually_const_lt (show 1 < kinkP τ by linarith)]
      with y hy hy'
    have hy1 : 1 ≤ y := by linarith [hy.out]
    have hU : 1 / 4 ≤ kinkU y ^ 2 := by
      have : 1 ≤ kinkU y := by
        rcases le_total (kinkP y) 3 with h3 | h3
        · exact (stop_of_le (show (1 : ℝ) ≤ 2 by norm_num)).ge.trans
            (strictMonoOn_stop.monotoneOn (mem_Iic.2 (by norm_num)) h3 hy'.le)
        · rw [kinkU, stop_of_ge h3]; norm_num
      nlinarith
    rw [smoothedW_of_two_le_sq (by nlinarith [hy.out]), bend_eq_zero hU, signum_of_one_le hy1,
      one_mul, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_neg (kinkW_neg_of_pi_lt hy)]
  rw [e.deriv_eq, deriv.fun_neg]
  linarith [deriv_kinkW_neg (show π / 2 < τ by linarith)]

end Canon.Skein.LineKink
