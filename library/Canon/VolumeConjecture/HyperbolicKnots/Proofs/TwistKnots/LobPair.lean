import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.RealRate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.ExponentExpansion
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle

/-!
# Second differences of the rate

The second difference `lob (β + x) + lob (β - x) - 2 lob β` is about `-2 x ^ 2 cot β`.  Its real
part is at most `-c x ^ 2` for real `x` as long as `β ± x` lie over `(0, π / 2)`.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_re_lobPair_le`: the upper bound.
* `KashaevVolumeConjecture.TwistKnots.tendsto_mul_lobPair`: the limit.
-/

noncomputable section

open Complex Set Filter Topology Metric
open WRT.FigureEightAsymptotics (lob lobDeriv hasDerivAt_lob hasDerivAt_lobDeriv re_cot_pos)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

/-- The second difference of `lob`. -/
def lobPair (β x : ℂ) : ℂ := lob (β + x) + lob (β - x) - 2 * lob β

/-- The real part of the second difference is below a parabola. -/
theorem re_lobPair_le {β : ℂ} {c x : ℝ}
    (h : ∀ t : ℝ, |t| ≤ |x| → 0 < (β + t).re ∧ (β + t).re < π ∧ c ≤ (Complex.cot (β + t)).re) :
    (lobPair β x).re ≤ -(2 * c * x ^ 2) := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (x := -x) (by simpa using h) (by linarith)
    rw [ofReal_neg, neg_sq, lobPair, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (lob _)] at this
    exact this
  rw [abs_of_nonneg hx] at h
  have hp : ∀ t ∈ Icc 0 x, 0 < (β + t).re ∧ (β + t).re < π ∧ c ≤ (Complex.cot (β + t)).re :=
    fun t ht => h t (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hm : ∀ t ∈ Icc 0 x, 0 < (β - t).re ∧ (β - t).re < π ∧ c ≤ (Complex.cot (β - t)).re :=
    fun t ht => by
      have := h (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)
      rwa [ofReal_neg, ← sub_eq_add_neg] at this
  have hadd : ∀ t : ℝ, HasDerivAt (fun z : ℂ => β + z) 1 t := fun t => (hasDerivAt_id _).const_add β
  have hsub : ∀ t : ℝ, HasDerivAt (fun z : ℂ => β - z) (-1) t := fun t =>
    (hasDerivAt_id _).const_sub β
  have h1 : ∀ t ∈ Icc 0 x, HasDerivAt (fun t : ℝ => (lob (β + t) + lob (β - t)).re)
      (lobDeriv (β + t) - lobDeriv (β - t)).re t := fun t ht =>
    (((hasDerivAt_lob (hp t ht).1 (hp t ht).2.1).comp (t : ℂ) (hadd t)).add
      ((hasDerivAt_lob (hm t ht).1 (hm t ht).2.1).comp (t : ℂ) (hsub t))
      ).real_of_complex.congr_deriv (by simp; ring)
  have h2 : ∀ t ∈ Icc 0 x, HasDerivAt (fun t : ℝ => (lobDeriv (β + t) - lobDeriv (β - t)).re)
      (-2 * ((Complex.cot (β + t)).re + (Complex.cot (β - t)).re)) t := fun t ht =>
    (((hasDerivAt_lobDeriv (hp t ht).1 (hp t ht).2.1).comp (t : ℂ) (hadd t)).sub
      ((hasDerivAt_lobDeriv (hm t ht).1 (hm t ht).2.1).comp (t : ℂ) (hsub t))
      ).real_of_complex.congr_deriv (by simp; ring)
  have := le_parabola_of_deriv2_le (K := -(4 * c)) hx
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => h1 t ⟨ht.1, ht.2.le⟩) (fun t ht => h2 t ⟨ht.1, ht.2.le⟩)
    fun t ht => by linarith [(hp t ⟨ht.1.le, ht.2.le⟩).2.2, (hm t ⟨ht.1.le, ht.2.le⟩).2.2]
  simp only [ofReal_zero, add_zero, sub_zero, sub_self, zero_re, zero_mul, add_re] at this
  rw [lobPair]
  simp
  linarith

/-- **The upper bound of the second difference**, near a point. -/
theorem exists_re_lobPair_le {β₀ : ℂ} {h : ℝ} (h₀ : h < β₀.re) (h₁ : β₀.re + h < π / 2) :
    ∃ c > 0, ∀ᶠ β in 𝓝 β₀, ∀ x ∈ Icc (-h) h, (lobPair β x).re ≤ -(c * x ^ 2) := by
  have hπ := Real.pi_pos
  obtain ⟨δ, hδ, hδ₁⟩ := exists_between
    (lt_min (sub_pos.2 h₀) (sub_pos.2 h₁))
  rw [lt_min_iff] at hδ₁
  set Z : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (closedBall β₀ δ ×ˢ Icc (-h) h) with hZ
  have hZc : IsCompact Z :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  have hZs : ∀ z ∈ Z, 0 < z.re ∧ z.re < π / 2 := by
    rintro _ ⟨⟨β, t⟩, ⟨hβ, ht⟩, rfl⟩
    have h1 := (abs_re_le_norm (β - β₀)).trans (mem_closedBall_iff_norm.1 hβ)
    rw [sub_re] at h1
    have h2 := abs_le.1 h1
    simp only [add_re, ofReal_re]
    exact ⟨by linarith [ht.1, h2.1], by linarith [ht.2, h2.2]⟩
  have hcot : ContinuousOn (fun z => (Complex.cot z).re) Z := fun z hz => by
    have hs := WRT.FigureEightAsymptotics.re_sin_pos (hZs z hz).1 (by linarith [(hZs z hz).2])
    have hne : Complex.sin z ≠ 0 := fun h => by simp [h] at hs
    have : ContinuousAt Complex.cot z := by
      rw [funext Complex.cot_eq_cos_div_sin]
      exact Complex.continuous_cos.continuousAt.div Complex.continuous_sin.continuousAt hne
    exact (continuous_re.continuousAt.comp this).continuousWithinAt
  obtain ⟨c, hc, hcZ⟩ : ∃ c > 0, ∀ z ∈ Z, c ≤ (Complex.cot z).re := by
    rcases Z.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun z hz => by simp [h0] at hz⟩
    · obtain ⟨z, hz, hmin⟩ := hZc.exists_isMinOn hne hcot
      exact ⟨_, re_cot_pos (hZs z hz).1 (hZs z hz).2, fun w hw => hmin hw⟩
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [closedBall_mem_nhds β₀ hδ] with β hβ x hx
  refine re_lobPair_le fun t ht => ?_
  have hmem : β + t ∈ Z := ⟨(β, t), ⟨hβ, abs_le.1 (ht.trans (abs_le.2 hx))⟩, rfl⟩
  exact ⟨(hZs _ hmem).1, by linarith [(hZs _ hmem).2], hcZ _ hmem⟩

/-- The derivatives of `lob` over the strip. -/
theorem deriv_lob {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < π) :
    iteratedDeriv 1 lob z = lobDeriv z ∧ iteratedDeriv 2 lob z = -2 * Complex.cot z := by
  have ho : IsOpen {z : ℂ | 0 < z.re ∧ z.re < π} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  refine ⟨by rw [iteratedDeriv_one]; exact (hasDerivAt_lob h₀ h₁).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ((hasDerivAt_lobDeriv h₀ h₁).congr_of_eventuallyEq ?_).deriv
  filter_upwards [ho.mem_nhds ⟨h₀, h₁⟩] with w hw using (hasDerivAt_lob hw.1 hw.2).deriv

/-- The cotangent is continuous over the strip. -/
theorem continuousAt_cot {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < π) :
    ContinuousAt Complex.cot z := by
  have hs := WRT.FigureEightAsymptotics.re_sin_pos h₀ h₁
  rw [funext Complex.cot_eq_cos_div_sin]
  exact Complex.continuous_cos.continuousAt.div Complex.continuous_sin.continuousAt
    fun h => by simp [h] at hs

variable {β₀ : ℂ} {β : ℕ → ℂ}

/-- Taylor's formula for `lob` near a point. -/
theorem exists_taylor_lob (h₀ : 0 < β₀.re) (h₁ : β₀.re < π) (M : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ᶠ w in 𝓝 β₀, ∀ t : ℂ, ‖t‖ ≤ R →
      ‖lob (w + t) - ∑ k ∈ Finset.range M, iteratedDeriv k lob w / k.factorial * t ^ k‖ ≤
        C * ‖t‖ ^ M := by
  have ho : IsOpen {z : ℂ | 0 < z.re ∧ z.re < π} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds ⟨h₀, h₁⟩)
  obtain ⟨C, R, hR, h⟩ := VolumeConjecture.Expansion.exists_norm_sub_taylor_le_of_isCompact ho
    (fun z hz => (hasDerivAt_lob hz.1 hz.2).differentiableAt.differentiableWithinAt)
    (isCompact_closedBall β₀ r) hball M
  exact ⟨C, R, hR, by filter_upwards [closedBall_mem_nhds β₀ hr] with w hw using h w hw⟩

/-- **The limit of the second difference** at a moving point. -/
theorem tendsto_mul_lobPair (h₀ : 0 < β₀.re) (h₁ : β₀.re < π) (hβ : Tendsto β atTop (𝓝 β₀))
    (x : ℝ) : Tendsto (fun N : ℕ => N * lobPair (β N) ((x / √N : ℝ) : ℂ)) atTop
      (𝓝 (-2 * Complex.cot β₀ * x ^ 2)) := by
  obtain ⟨C, R, hR, hT⟩ := exists_taylor_lob h₀ h₁ 3
  have ho : IsOpen {z : ℂ | 0 < z.re ∧ z.re < π} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hsqrt : Tendsto (fun N : ℕ => |x| / √N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine Tendsto.congr_dist (f₁ := fun N => -2 * Complex.cot (β N) * x ^ 2)
    ((((continuousAt_cot h₀ h₁).tendsto.comp hβ).const_mul (-2)).mul_const _) ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa using hsqrt.const_mul (2 * C * x ^ 2))
  filter_upwards [hβ.eventually hT, hβ.eventually (ho.mem_nhds ⟨h₀, h₁⟩), eventually_gt_atTop 0,
    hsqrt.eventually_le_const hR] with N hN hmem hN0 hle
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN1
  have hss : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN1.le
  set t : ℂ := ((x / √N : ℝ) : ℂ) with ht
  have hnt : ‖t‖ = |x| / √N := by
    rw [ht, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs]
  have ht2 : (N : ℂ) * t ^ 2 = x ^ 2 := by
    rw [ht, ← ofReal_natCast, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, div_pow, hss]
    congr 1
    field_simp
  have e1 := hN t (by rw [hnt]; exact hle)
  have e2 := hN (-t) (by rw [norm_neg, hnt]; exact hle)
  rw [norm_neg] at e2
  obtain ⟨-, hd2⟩ := deriv_lob hmem.1 hmem.2
  have key : (N : ℂ) * lobPair (β N) t - -2 * Complex.cot (β N) * x ^ 2 =
      N * ((lob (β N + t) - ∑ k ∈ Finset.range 3, iteratedDeriv k lob (β N) / k.factorial * t ^ k) +
        (lob (β N + -t) -
          ∑ k ∈ Finset.range 3, iteratedDeriv k lob (β N) / k.factorial * (-t) ^ k)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd2, iteratedDeriv_zero, lobPair,
      ← ht2, ← sub_eq_add_neg]
    simp [Nat.factorial]
    ring
  rw [dist_comm, dist_eq_norm, key, norm_mul, norm_natCast]
  have h3 : ‖t‖ ^ 3 = x ^ 2 / N * (|x| / √N) := by
    rw [hnt, pow_succ, div_pow, hss, sq_abs]
  calc (N : ℝ) * ‖_‖ ≤ N * (C * ‖t‖ ^ 3 + C * ‖t‖ ^ 3) :=
        mul_le_mul_of_nonneg_left (norm_add_le_of_le e1 e2) hN1.le
    _ = 2 * C * x ^ 2 * (|x| / √N) := by rw [h3]; field_simp; ring

/-- The limit of the first difference at a moving point. -/
theorem tendsto_mul_lob_sub (h₀ : 0 < β₀.re) (h₁ : β₀.re < π) (hβ : Tendsto β atTop (𝓝 β₀))
    (c : ℂ) : Tendsto (fun N : ℕ => N * (lob (β N + c / N) - lob (β N))) atTop
      (𝓝 (c * lobDeriv β₀)) := by
  have hd : HasStrictDerivAt lob (lobDeriv β₀) β₀ := by
    have ho : IsOpen {z : ℂ | 0 < z.re ∧ z.re < π} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have : AnalyticAt ℂ lob β₀ := DifferentiableOn.analyticAt
      (fun z hz => (hasDerivAt_lob hz.1 hz.2).differentiableAt.differentiableWithinAt)
      (ho.mem_nhds ⟨h₀, h₁⟩)
    simpa [(hasDerivAt_lob h₀ h₁).deriv] using this.hasStrictDerivAt
  have hc : Tendsto (fun N : ℕ => c / (N : ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have hpair : Tendsto (fun N => (β N + c / N, β N)) atTop (𝓝 (β₀, β₀)) :=
    (by simpa using hβ.add hc : Tendsto (fun N => β N + c / N) atTop (𝓝 β₀)).prodMk_nhds hβ
  have h1 := (Asymptotics.isBigO_refl (fun N : ℕ => (N : ℂ)) atTop).mul_isLittleO
    (hd.isLittleO.comp_tendsto hpair)
  have h2 : (fun N : ℕ => (N : ℂ) * (β N + c / N - β N)) =O[atTop] fun _ => (1 : ℝ) := by
    refine .of_bound ‖c‖ ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [add_sub_cancel_left, mul_div_cancel₀ _ this]
    simp
  have h3 := (Asymptotics.isLittleO_one_iff ℝ).1 (h1.trans_isBigO h2)
  have h4 := h3.add_const (c * lobDeriv β₀)
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    add_sub_cancel_left]
  field_simp
  ring

end KashaevVolumeConjecture.TwistKnots
