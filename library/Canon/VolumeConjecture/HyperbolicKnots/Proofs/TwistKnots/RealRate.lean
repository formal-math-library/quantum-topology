import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pairs of values of Lobachevsky's function

The sum `Λ (a + x) + Λ (a - x)` lies between two parabolas: below `2 Λ a - x² cot a` for `|x| ≤ a`,
and above `2 Λ a - x² / cos (2 x)` for `a = π / 4`.

## Main results

* `KashaevVolumeConjecture.TwistKnots.lobachevsky_pair_le`: the upper bound.
* `KashaevVolumeConjecture.TwistKnots.le_lobachevsky_pair`: the lower bound.
-/

noncomputable section

open Real Set Hyperbolic

namespace KashaevVolumeConjecture.TwistKnots

/-- A bound of the second derivative bounds a function by a parabola. -/
theorem le_parabola_of_deriv2_le {f f' f'' : ℝ → ℝ} {x K : ℝ} (hx : 0 ≤ x)
    (hc : ContinuousOn f (Icc 0 x)) (hf : ∀ t ∈ Ico 0 x, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ico 0 x, HasDerivAt f' (f'' t) t) (hK : ∀ t ∈ Ioo 0 x, f'' t ≤ K) :
    f x ≤ f 0 + f' 0 * x + K * x ^ 2 / 2 := by
  have h1 : ∀ t ∈ Ico 0 x, f' t ≤ f' 0 + K * t := fun t ht => by
    have hanti : AntitoneOn (fun s => f' s - K * s) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => ?_) (fun s hs => ?_)
        fun s hs => ?_
      · exact ((hf' s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousAt.sub
          (by fun_prop)).continuousWithinAt
      · rw [interior_Icc] at hs
        exact ((hf' s ⟨hs.1.le, hs.2.trans ht.2⟩).sub
          ((hasDerivAt_id s).const_mul K)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        have : HasDerivAt (fun s => f' s - K * s) (f'' s - K * 1) s :=
          (hf' s ⟨hs.1.le, hs.2.trans ht.2⟩).sub ((hasDerivAt_id s).const_mul K)
        rw [this.deriv]
        linarith [hK s ⟨hs.1, hs.2.trans ht.2⟩]
    have := hanti (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
    simp only [mul_zero, sub_zero] at this
    linarith
  have hanti : AntitoneOn (fun s => f s - f' 0 * s - K * s ^ 2 / 2) (Icc 0 x) := by
    have hd : ∀ s ∈ Ioo 0 x, HasDerivAt (fun s => f s - f' 0 * s - K * s ^ 2 / 2)
        (f' s - f' 0 - K * s) s := fun s hs =>
      (((hf s ⟨hs.1.le, hs.2⟩).sub ((hasDerivAt_id s).const_mul (f' 0))).sub
        (((hasDerivAt_pow 2 s).const_mul K).div_const 2)).congr_deriv (by simp; ring)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((hc.sub (by fun_prop)).sub (by fun_prop)) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      linarith [h1 s ⟨hs.1.le, hs.2⟩]
  have := hanti (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at this
  linarith

/-- The sum of two values symmetric about `a`, with its derivatives. -/
theorem hasDerivAt_lobachevsky_pair {a t : ℝ} (h₁ : sin (a + t) ≠ 0) (h₂ : sin (a - t) ≠ 0) :
    HasDerivAt (fun t => lobachevsky (a + t) + lobachevsky (a - t))
        (log (2 * sin (a - t)) - log (2 * sin (a + t))) t ∧
      HasDerivAt (fun t => log (2 * sin (a - t)) - log (2 * sin (a + t)))
        (-(sin (2 * a) / (sin (a + t) * sin (a - t)))) t := by
  have e₁ : a + t * 1 = a + t := by ring
  have e₂ : a + t * -1 = a - t := by ring
  have h3 := hasDerivAt_lobachevsky_line (p := a) (d := 1) (t := t) (by rwa [e₁])
  have h4 := hasDerivAt_lobachevsky_line (p := a) (d := -1) (t := t) (by rwa [e₂])
  have h5 := hasDerivAt_log_two_mul_sin_line (p := a) (d := 1) (t := t) (by rwa [e₁])
  have h6 := hasDerivAt_log_two_mul_sin_line (p := a) (d := -1) (t := t) (by rwa [e₂])
  simp only [mul_one, mul_neg, ← sub_eq_add_neg, one_mul, neg_mul, neg_neg] at h3 h4 h5 h6
  refine ⟨(h3.add h4).congr_deriv (by ring), (h6.sub h5).congr_deriv ?_⟩
  have e : sin (2 * a) = sin (a + t) * cos (a - t) + cos (a + t) * sin (a - t) := by
    rw [← sin_add]
    ring_nf
  rw [e]
  field_simp
  ring

/-- **The upper parabola.** -/
theorem lobachevsky_pair_le {a x : ℝ} (ha : 0 < a) (ha' : a ≤ π / 2) (hx : |x| ≤ a) :
    lobachevsky (a + x) + lobachevsky (a - x) ≤ 2 * lobachevsky a - x ^ 2 * (cos a / sin a) := by
  wlog h0 : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rw [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg] at this
    linarith
  rw [abs_of_nonneg h0] at hx
  have hπ := pi_pos
  have hs : ∀ t ∈ Ico 0 x, 0 < sin (a + t) ∧ 0 < sin (a - t) := fun t ht =>
    ⟨sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]),
      sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])⟩
  have hsa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hca : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith, ha'⟩
  have h := le_parabola_of_deriv2_le (f := fun t => lobachevsky (a + t) + lobachevsky (a - t))
    (K := -(2 * (cos a / sin a))) h0
    ((lobachevsky_continuous.comp (by fun_prop)).add
      (lobachevsky_continuous.comp (by fun_prop))).continuousOn
    (fun t ht => (hasDerivAt_lobachevsky_pair (hs t ht).1.ne' (hs t ht).2.ne').1)
    (fun t ht => (hasDerivAt_lobachevsky_pair (hs t ht).1.ne' (hs t ht).2.ne').2) fun t ht => ?_
  · simp only [add_zero, sub_zero, sub_self, zero_mul] at h
    linarith
  · obtain ⟨h1, h2⟩ := hs t ⟨ht.1.le, ht.2⟩
    have h3 : sin (a + t) * sin (a - t) ≤ sin a ^ 2 := by
      rw [sin_add, sin_sub]
      nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq t, sq_nonneg (sin t), sq_nonneg (cos a)]
    rw [neg_le_neg_iff, sin_two_mul, show 2 * (cos a / sin a) = 2 * sin a * cos a / sin a ^ 2 by
      field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos h1 h2) h3

/-- **The lower parabola** at `π / 4`. -/
theorem le_lobachevsky_pair {x : ℝ} (h0 : 0 ≤ x) (hx : x < π / 4) :
    2 * lobachevsky (π / 4) - x ^ 2 / cos (2 * x) ≤
      lobachevsky (π / 4 + x) + lobachevsky (π / 4 - x) := by
  have hπ := pi_pos
  have hs : ∀ t ∈ Ico 0 x, 0 < sin (π / 4 + t) ∧ 0 < sin (π / 4 - t) := fun t ht =>
    ⟨sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]),
      sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])⟩
  have h := le_parabola_of_deriv2_le
    (f := fun t => -(lobachevsky (π / 4 + t) + lobachevsky (π / 4 - t)))
    (K := 2 / cos (2 * x)) h0
    ((lobachevsky_continuous.comp (by fun_prop)).add
      (lobachevsky_continuous.comp (by fun_prop))).neg.continuousOn
    (fun t ht => (hasDerivAt_lobachevsky_pair (hs t ht).1.ne' (hs t ht).2.ne').1.neg)
    (fun t ht => (hasDerivAt_lobachevsky_pair (hs t ht).1.ne' (hs t ht).2.ne').2.neg) fun t ht => ?_
  · simp only [add_zero, sub_zero, sub_self, neg_zero, zero_mul] at h
    rw [show 2 / cos (2 * x) * x ^ 2 / 2 = x ^ 2 / cos (2 * x) by ring] at h
    linarith
  · have hc : cos (2 * x) ≤ cos (2 * t) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
    have hcx : 0 < cos (2 * x) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h3 : sin (π / 4 + t) * sin (π / 4 - t) = cos (2 * t) / 2 := by
      have := two_mul_sin_mul_sin (π / 4 + t) (π / 4 - t)
      rw [show π / 4 + t - (π / 4 - t) = 2 * t by ring,
        show π / 4 + t + (π / 4 - t) = π / 2 by ring, cos_pi_div_two] at this
      linarith
    rw [neg_neg, h3, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, one_div_div]
    exact div_le_div_of_nonneg_left zero_le_two hcx hc

end KashaevVolumeConjecture.TwistKnots
