import Canon.Other.Proofs.Lemmas.Analysis.StableEmbedding
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Entire periodic functions near a periodic curve

A continuously differentiable map of period one is, together with its derivative, uniformly close
to the restriction of an entire function to the real axis: a trigonometric polynomial close to the
derivative has a small mean, and its primitive without that mean is such a function.
-/

noncomputable section

open Complex Set Function Finset
open scoped Real

namespace Canon

/-- A periodic curve is close, with its derivative, to an entire periodic function. -/
theorem exists_entire_periodic_near {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Periodic f 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c : ℂ → ℂ, Differentiable ℂ c ∧ (∀ t : ℝ, c (t + 1) = c t) ∧
      ∀ t : ℝ, ‖c t - f t‖ ≤ ε ∧ ‖deriv c t - deriv f t‖ ≤ ε := by
  have hp' : Periodic (deriv f) 1 :=
    deriv_periodic_of_period (w := 0) fun t => by rw [hp t, add_zero]
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hp'.lift, continuous_quot_lift _ (hf.continuous_deriv le_rfl)⟩
  have hG : G ∈ closure
      (Submodule.span ℂ (range (fourier (T := 1))) : Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  obtain ⟨P, hP, hPG⟩ := Metric.mem_closure_iff.1 hG (ε / 3) (by positivity)
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hP
  set k : ℤ → ℂ := fun n => 2 * π * I * n
  set p : ℝ → ℂ := fun t => ∑ n ∈ a.support, a n * exp (k n * t)
  have hpP : ∀ t : ℝ, ‖p t - deriv f t‖ ≤ ε / 3 := fun t => by
    have h := ((a.sum fun n x => x • fourier (T := (1 : ℝ)) n) - G).norm_coe_le_norm
      (t : AddCircle (1 : ℝ))
    refine le_of_eq_of_le ?_ (h.trans (by rw [← dist_eq_norm, dist_comm]; exact hPG.le))
    simp [p, k, G, Finsupp.sum, ContinuousMap.sum_apply]
    rfl
  set q : ℂ → ℂ := fun z => ∑ n ∈ a.support, a n / k n * exp (k n * z)
  have hq : ∀ z, HasDerivAt q (∑ n ∈ a.support, a n / k n * (k n * exp (k n * z))) z := fun z =>
    HasDerivAt.fun_sum fun n _ => by
      simpa [mul_comm (exp _)] using
        (((hasDerivAt_id z).const_mul (k n)).cexp).const_mul (a n / k n)
  have hqp : ∀ t : ℝ, deriv q t = p t - a 0 := fun t => by
    have h : ∑ n ∈ a.support, (a n * exp (k n * t) - a n / k n * (k n * exp (k n * t))) = a 0 := by
      rw [sum_eq_single (0 : ℤ)]
      · simp [k]
      · intro n _ hn
        have : k n ≠ 0 := by simp [k, hn, Real.pi_ne_zero, I_ne_zero]
        rw [← mul_assoc, div_mul_cancel₀ _ this, sub_self]
      · intro h0
        simp [Finsupp.notMem_support_iff.1 h0]
    rw [sum_sub_distrib] at h
    rw [(hq t).deriv, ← h]
    simp only [p, sub_sub_cancel]
  set c : ℂ → ℂ := fun z => f 0 - q 0 + q z
  have hcd : Differentiable ℂ c := fun z => (hq z).differentiableAt.const_add _
  have hcp : ∀ t : ℝ, c (t + 1) = c t := fun t => by
    refine congrArg (f 0 - q 0 + ·) (sum_congr rfl fun n _ => congrArg (a n / k n * ·) ?_)
    rw [mul_add, exp_add, mul_one, show k n = n * (2 * π * I) by simp only [k]; ring,
      exp_int_mul_two_pi_mul_I, mul_one]
  have hcd' : ∀ t : ℝ, deriv c t = p t - a 0 := fun t => by
    rw [deriv_const_add, hqp]
  set h : ℝ → ℂ := fun t => c t - f t + t * a 0
  have hh : ∀ t, HasDerivAt h (p t - deriv f t) t := fun t => by
    have h1 := ((hcd t).hasDerivAt.comp_ofReal.sub
      ((hf.differentiable one_ne_zero) t).hasDerivAt).add
        ((hasDerivAt_id t).ofReal_comp.mul_const (a 0))
    refine h1.congr_deriv ?_
    rw [hcd' t]
    push_cast
    ring
  have hh' : ∀ s t : ℝ, ‖h t - h s‖ ≤ ε / 3 * |t - s| := fun s t => by
    simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hh u).hasDerivWithinAt) (fun u _ => hpP u) (mem_univ s) (mem_univ t)
  have ha : ‖a 0‖ ≤ ε / 3 := by
    have e : h 1 - h 0 = a 0 := by
      have h1 := hcp 0
      have h2 := hp 0
      simp only [zero_add] at h2
      simp only [ofReal_zero, zero_add] at h1
      simp [h, h1, h2]
    simpa [e] using hh' 0 1
  refine ⟨c, hcd, hcp, fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ico (0 : ℝ) 1, c t - f t = c s - f s :=
      Periodic.exists_mem_Ico₀ (f := fun t : ℝ => c t - f t)
        (fun t => by push_cast; rw [hcp, hp]) one_pos t
    have e : c s - f s = h s - h 0 - s * a 0 := by simp [h, c]
    rw [hs', e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hh' 0 s
    rw [sub_zero, abs_of_nonneg hs.1] at h1
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, norm_nonneg (a 0)]
  · rw [hcd' t, sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith [hpP t])

end Canon
