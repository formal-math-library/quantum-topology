import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joining two increasing functions

Two smooth functions with positive derivative, the first below the second, given near the two ends
of an interval, are the restrictions of one smooth function with positive derivative.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Canon.Skein.Plumbing

/-- An antiderivative of a smooth function is smooth and has it as derivative. -/
lemma hasDerivAt_primitive {h : ℝ → ℝ} (hh : Continuous h) (a x : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, h t) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt

/-- A function between zero and one, at most `f'` where it does not vanish, cuts the increase of
`f` down to that over the support. -/
lemma integral_mul_le_sub {f χ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (hχ : Continuous χ) (hχ1 : ∀ x, χ x ≤ 1) :
    ∫ x in c..d, deriv f x * χ x ≤ f d - f c := by
  have hd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  rw [← intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hf.differentiable (by simp)) x) (hd.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on hcd ((hd.mul hχ).intervalIntegrable _ _)
    (hd.intervalIntegrable _ _) fun x _ => mul_le_of_le_one_right (hf' x).le (hχ1 x)

/-- Two smooth functions with positive derivative, the first below the second, near the ends of an
interval, extend to one smooth function with positive derivative. -/
theorem exists_increasing_interpolation {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf' : ∀ x, 0 < deriv f x)
    (hg' : ∀ x, 0 < deriv g x) (hfg : f a < g b) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ x, 0 < deriv τ x) ∧
      ∃ e > 0, (∀ x, |x - a| ≤ e → τ x = f x) ∧ ∀ x, |x - b| ≤ e → τ x = g x := by
  obtain ⟨e, he, he4, hsum⟩ : ∃ e : ℝ, 0 < e ∧ 4 * e < b - a ∧
      f (a + 2 * e) - f a + (g b - g (b - 2 * e)) < g b - f a := by
    have hlim : Tendsto (fun e => f (a + 2 * e) - f a + (g b - g (b - 2 * e))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun e => f (a + 2 * e) - f a + (g b - g (b - 2 * e)) := by
        have := hf.continuous
        have := hg.continuous
        fun_prop
      simpa using hc.tendsto 0
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      (hlim.eventually (eventually_lt_nhds (sub_pos.2 hfg)))
    refine ⟨min (δ / 2) ((b - a) / 8), lt_min (by linarith) (by linarith), ?_, hδ' ?_⟩
    · linarith [min_le_right (δ / 2) ((b - a) / 8)]
    · rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by linarith))]
      linarith [min_le_left (δ / 2) ((b - a) / 8)]
  let χa : ContDiffBump a := ⟨e, 2 * e, he, by linarith⟩
  let χb : ContDiffBump b := ⟨e, 2 * e, he, by linarith⟩
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hdis : ∀ x, χa x = 0 ∨ χb x = 0 := fun x => by
    rcases le_or_gt (a + 2 * e) x with h | h
    · exact .inl (χa.zero_of_le_dist (by
        show 2 * e ≤ dist x a
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith))
    · exact .inr (χb.zero_of_le_dist (by
        show 2 * e ≤ dist x b
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith))
  have hrest : ∀ x, 0 ≤ 1 - χa x - χb x := fun x => by
    rcases hdis x with h | h <;> rw [h] <;>
      linarith [χa.le_one (x := x), χb.le_one (x := x)]
  set k := fun x => deriv f x * χa x + deriv g x * χb x with hk
  set q := fun x => 1 - χa x - χb x with hq
  have hkc : Continuous k := (hdf.mul χa.continuous).add (hdg.mul χb.continuous)
  have hqc : Continuous q := (continuous_const.sub χa.continuous).sub χb.continuous
  have hIa : ∀ c d, IntervalIntegrable (fun x => deriv f x * χa x) volume c d := fun c d =>
    (hdf.mul χa.continuous).intervalIntegrable c d
  have hIb : ∀ c d, IntervalIntegrable (fun x => deriv g x * χb x) volume c d := fun c d =>
    (hdg.mul χb.continuous).intervalIntegrable c d
  have hP : ∫ x in a..b, k x < g b - f a := by
    have hA : ∫ x in a..b, deriv f x * χa x ≤ f (a + 2 * e) - f a := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + 2 * e) (hIa _ _) (hIa _ _)]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := a + 2 * e) (b := b)]
      · simpa using integral_mul_le_sub (by linarith) hf hf' χa.continuous fun _ => χa.le_one
      · intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        show deriv f x * χa x = 0
        rw [χa.zero_of_le_dist (by
          show 2 * e ≤ dist x a
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]), mul_zero]
    have hB : ∫ x in a..b, deriv g x * χb x ≤ g b - g (b - 2 * e) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := b - 2 * e) (hIb _ _) (hIb _ _)]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := a) (b := b - 2 * e)]
      · simpa using integral_mul_le_sub (by linarith) hg hg' χb.continuous fun _ => χb.le_one
      · intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        show deriv g x * χb x = 0
        rw [χb.zero_of_le_dist (by
          show 2 * e ≤ dist x b
          rw [Real.dist_eq, abs_of_neg (by linarith [hx.2])]; linarith [hx.2]), mul_zero]
    rw [hk, intervalIntegral.integral_add (f := fun x => deriv f x * χa x)
      (g := fun x => deriv g x * χb x) (hIa _ _) (hIb _ _)]
    linarith
  have hQ : 0 < ∫ x in a..b, q x := by
    refine intervalIntegral.integral_pos hab hqc.continuousOn (fun x _ => hrest x)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    show (0 : ℝ) < 1 - _ - _
    rw [χa.zero_of_le_dist, χb.zero_of_le_dist]
    · norm_num
    · show 2 * e ≤ dist _ b
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    · show 2 * e ≤ dist _ a
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  set m := (g b - f a - ∫ x in a..b, k x) / ∫ x in a..b, q x with hm
  have hm0 : 0 < m := div_pos (sub_pos.2 hP) hQ
  set h := fun x => k x + m * q x with hh
  have hhc : Continuous h := hkc.add (continuous_const.mul hqc)
  have hhs : ContDiff ℝ ∞ h := by
    have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    have h2 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
    exact ((h1.mul χa.contDiff).add (h2.mul χb.contDiff)).add
      (contDiff_const.mul ((contDiff_const.sub χa.contDiff).sub χb.contDiff))
  set τ := fun x => f a + ∫ t in a..x, h t with hτ
  have hτd : ∀ x, HasDerivAt τ (h x) x := fun x => (hasDerivAt_primitive hhc a x).const_add _
  have hτb : τ b = g b := by
    rw [hτ]
    show f a + ∫ t in a..b, h t = g b
    rw [hh, intervalIntegral.integral_add (f := k) (g := fun x => m * q x)
      (hkc.intervalIntegrable _ _) ((continuous_const.mul hqc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hm, div_mul_cancel₀ _ hQ.ne']
    ring
  refine ⟨τ, contDiff_infty_iff_deriv.2 ⟨fun x => (hτd x).differentiableAt, ?_⟩, fun x => ?_,
    e, he, fun x hx => ?_, fun x hx => ?_⟩
  · rwa [funext fun x => (hτd x).deriv]
  · rw [(hτd x).deriv]
    show 0 < deriv f x * χa x + deriv g x * χb x + m * q x
    rcases hdis x with h0 | h0
    · rcases eq_or_lt_of_le (χb.nonneg (x := x)) with h1 | h1
      · simp [q, h0, ← h1, hm0]
      · have := mul_nonneg hm0.le (hrest x)
        rw [h0, mul_zero, zero_add]
        show 0 < deriv g x * χb x + m * (1 - χa x - χb x)
        nlinarith [mul_pos (hg' x) h1]
    · rcases eq_or_lt_of_le (χa.nonneg (x := x)) with h1 | h1
      · simp [q, h0, ← h1, hm0]
      · have := mul_nonneg hm0.le (hrest x)
        rw [h0, mul_zero, add_zero]
        show 0 < deriv f x * χa x + m * (1 - χa x - χb x)
        nlinarith [mul_pos (hf' x) h1]
  · have hsub : ∀ y ∈ uIcc a x, h y = deriv f y := fun y hy => by
      have hy' : |y - a| ≤ e := (abs_sub_left_of_mem_uIcc hy).trans hx
      have h1 : χa y = 1 := χa.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]; exact hy')
      have h2 : χb y = 0 := (hdis y).resolve_left (by rw [h1]; norm_num)
      simp [h, k, q, h1, h2]
    show f a + ∫ t in a..x, h t = f x
    rw [intervalIntegral.integral_congr hsub, intervalIntegral.integral_deriv_eq_sub
      (fun y _ => (hf.differentiable (by simp)) y) (hdf.intervalIntegrable _ _)]
    ring
  · have hsub : ∀ y ∈ uIcc b x, h y = deriv g y := fun y hy => by
      have hy' : |y - b| ≤ e := (abs_sub_left_of_mem_uIcc hy).trans hx
      have h1 : χb y = 1 := χb.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]; exact hy')
      have h2 : χa y = 0 := (hdis y).resolve_right (by rw [h1]; norm_num)
      simp [h, k, q, h1, h2]
    show f a + ∫ t in a..x, h t = g x
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b) (hhc.intervalIntegrable _ _)
      (hhc.intervalIntegrable _ _), intervalIntegral.integral_congr hsub,
      intervalIntegral.integral_deriv_eq_sub (fun y _ => (hg.differentiable (by simp)) y)
        (hdg.intervalIntegrable _ _), ← add_assoc]
    have : f a + ∫ t in a..b, h t = g b := hτb
    rw [this]
    ring

end Canon.Skein.Plumbing

end
