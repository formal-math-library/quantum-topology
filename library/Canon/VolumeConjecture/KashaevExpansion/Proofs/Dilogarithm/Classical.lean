import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.ExtendedBloch.Reflection
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Integral
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint
import Mathlib.Analysis.Complex.Convex

/-!
# The classical limit of the quantum dilogarithm as a dilogarithm

On the strip `0 < Re t < 1` the classical limit `QuantumDilog.dilog` of Faddeev's quantum
dilogarithm is `Li₂ (exp (2πi t)) / (2πi)`: its value at `1/2` is `πi/24`, and `Li₂ (-1)` is
`-π²/12` by the duplication formula.

## Main results

* `VolumeConjecture.Expansion.dilog_neg_one`
* `VolumeConjecture.Expansion.two_pi_I_mul_dilog`
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real

namespace VolumeConjecture.Expansion

/-- The difference of `Li₂ (x²)` and twice the sum of `Li₂ x` and `Li₂ (-x)` is constant on the
unit interval. -/
theorem hasDerivAt_dilog_duplication {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => dilog ((s : ℂ) ^ 2) - 2 * (dilog s + dilog (-s))) 0 x := by
  obtain ⟨h0, h1⟩ := hx
  have hne : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  have hs : ∀ y : ℝ, y < 1 → 1 - (y : ℂ) ∈ slitPlane := fun y hy => by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 (sub_pos.2 hy)
  have hl : log (1 - (x : ℂ) ^ 2) = log (1 - x) + log (1 - -(x : ℂ)) := by
    rw [← ofReal_one, ← ofReal_pow, ← ofReal_neg, ← ofReal_sub, ← ofReal_sub, ← ofReal_sub,
      ← ofReal_log (by nlinarith), ← ofReal_log (by linarith), ← ofReal_log (by linarith),
      ← ofReal_add, ← Real.log_mul (by linarith) (by linarith)]
    congr 2
    ring
  have hpow : HasDerivAt (fun z : ℂ => z ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 (x : ℂ)
  have hsq : HasDerivAt (fun z : ℂ => dilog (z ^ 2))
      (-log (1 - (x : ℂ) ^ 2) / (x : ℂ) ^ 2 * (2 * x)) x :=
    (hasDerivAt_dilog_of_one_sub_mem_slitPlane (pow_ne_zero 2 hne)
      (by rw [← ofReal_pow]; exact hs _ (by nlinarith))).comp (h := fun z : ℂ => z ^ 2) (x : ℂ) hpow
  have hneg : HasDerivAt (fun z : ℂ => dilog (-z)) (-log (1 - -(x : ℂ)) / -(x : ℂ) * -1) x :=
    (hasDerivAt_dilog_of_one_sub_mem_slitPlane (neg_ne_zero.2 hne)
      (by rw [← ofReal_neg]; exact hs _ (by linarith))).comp (h := fun z : ℂ => -z) (x : ℂ)
      (hasDerivAt_neg (x : ℂ))
  refine (hsq.sub (((hasDerivAt_dilog_of_one_sub_mem_slitPlane hne (hs x h1)).add hneg).const_mul
    (2 : ℂ))).comp_ofReal.congr_deriv ?_
  rw [hl]
  field_simp
  ring

/-- The value of the dilogarithm at `-1`. -/
theorem dilog_neg_one : dilog (-1) = -((π : ℂ) ^ 2 / 12) := by
  set f : ℝ → ℂ := fun s => dilog ((s : ℂ) ^ 2) - 2 * (dilog s + dilog (-s)) with hf
  have hc : ∀ z : ℂ, 1 - z ∈ slitPlane → ContinuousAt dilog z :=
    fun z hz => (differentiableAt_dilog hz).continuousAt
  have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, f s = f (1 / 2) := fun s hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hasDerivAt_dilog_duplication hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hasDerivAt_dilog_duplication hy).deriv) hs ⟨by norm_num, by norm_num⟩
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have hc0 := hc 0 (by simp)
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    exact ((hc0.comp_of_eq (by fun_prop) (by simp)).sub (continuousAt_const.mul
      ((hc0.comp_of_eq (by fun_prop) (by simp)).add (hc0.comp_of_eq (by fun_prop) (by simp)))))
  have h1 : Tendsto f (𝓝[<] 1)
      (𝓝 ((π : ℂ) ^ 2 / 6 - 2 * ((π : ℂ) ^ 2 / 6 + dilog (-1)))) := by
    have hone : Tendsto (fun s : ℝ => dilog ((s : ℂ) ^ 2)) (𝓝[<] 1) (𝓝 ((π : ℂ) ^ 2 / 6)) := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
          exact pow_lt_one₀ hs.1.le hs.2 two_ne_zero
      simpa [Function.comp_def] using RogersSheets.tendsto_dilog_one.comp hsq
    have hm : Tendsto (fun s : ℝ => dilog (-(s : ℂ))) (𝓝[<] 1) (𝓝 (dilog (-1))) :=
      (hc (-1) (by norm_num [mem_slitPlane_iff])).tendsto.comp
        (((by fun_prop : Continuous fun s : ℝ => -(s : ℂ)).tendsto' 1 (-1) (by simp)).mono_left
          nhdsWithin_le_nhds)
    exact hone.sub ((RogersSheets.tendsto_dilog_one.add hm).const_mul 2)
  have e0 : f (1 / 2) = f 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using (hconst s hs).symm)) h0
  have e1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs using (hconst s hs).symm)) h1
  have hz : f 0 = 0 := by simp [hf, dilog]
  linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * (e0.trans hz)

open Canon.FiveTwo (strip isOpen_strip logTerm hasDerivAt_dilog)

/-- On the strip the classical limit of the quantum dilogarithm is `Li₂ (exp (2πi t)) / (2πi)`. -/
theorem two_pi_I_mul_dilog {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    2 * π * I * Canon.QuantumDilog.dilog t = Complex.dilog (exp (2 * π * I * t)) := by
  set f : ℂ → ℂ := fun z => 2 * π * I * Canon.QuantumDilog.dilog z -
    Complex.dilog (exp (2 * π * I * z))
  have hd : ∀ z ∈ strip, HasDerivAt f 0 z := fun z hz => by
    have hs := Canon.QuantumDilog.one_sub_exp_mem_slitPlane z hz.1 hz.2
    have he : HasDerivAt (fun w => exp (2 * π * I * w))
        (exp (2 * π * I * z) * (2 * π * I)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * (π : ℂ) * I)).cexp
    have hc := (Complex.hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) hs).comp z he
    refine (((hasDerivAt_dilog hz.1 hz.2).const_mul (2 * (π : ℂ) * I)).sub hc).congr_deriv ?_
    have := exp_ne_zero (2 * π * I * z)
    rw [logTerm]
    field_simp
    ring
  have hconv : Convex ℝ strip :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  have hhalf : f (1 / 2) = 0 := by
    simp only [f, dilog_half, show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, exp_pi_mul_I,
      dilog_neg_one]
    linear_combination ((π : ℂ) ^ 2 / 12) * I_sq
  have := isOpen_strip.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
    (show t ∈ strip from ⟨ht, ht'⟩) (show (1 / 2 : ℂ) ∈ strip from ⟨by norm_num, by norm_num⟩)
  exact sub_eq_zero.1 (this.trans hhalf)

end VolumeConjecture.Expansion
