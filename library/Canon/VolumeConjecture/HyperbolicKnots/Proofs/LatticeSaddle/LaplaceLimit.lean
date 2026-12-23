import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Convexity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The leading order of the saddle point method

An integral of `G N z * exp (N ψ z)` over a compact set of points `x + i y` with fixed `y`, on
which the real part of `ψ` has a maximum of quadratic order at a critical point.  The factors
`G N` only converge locally uniformly.

## Main results

* `KashaevVolumeConjecture.LatticeSaddle.tendsto_pow_mul_setIntegral`: the limit.
* `KashaevVolumeConjecture.LatticeSaddle.tendsto_of_norm_sub_setIntegral_le`: the same for integrals
  that differ from such an integral by a smaller exponential.
-/

open Set MeasureTheory Filter Topology Complex
open VolumeConjecture.Expansion

namespace KashaevVolumeConjecture.LatticeSaddle

variable {n : ℕ} {U : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → ℂ} {x₀ y : Fin n → ℝ}

/-- Near a critical point the exponent converges to the saddle form. -/
theorem tendsto_mul_sub (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    (hx₀ : complexPoint x₀ y ∈ U) (hcrit : fderiv ℂ ψ (complexPoint x₀ y) = 0) (u : Fin n → ℝ) :
    Tendsto (fun N : ℕ => (N : ℂ) *
      (ψ (complexPoint (x₀ + (√N)⁻¹ • u) y) - ψ (complexPoint x₀ y))) atTop
      (𝓝 (saddleForm ψ (complexPoint x₀ y) (realVec u))) := by
  set V := {s : ℂ | complexPoint x₀ y + s • realVec u ∈ U}
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have h0 : (0 : ℂ) ∈ V := by simpa [V] using hx₀
  have hφ : DifferentiableOn ℂ (fun s : ℂ => ψ (complexPoint x₀ y + s • realVec u)) V :=
    hψ.comp (f := fun s : ℂ => complexPoint x₀ y + s • realVec u) (by fun_prop) fun s hs => hs
  have h := ((differentiableOn_dslope_dslope (hV.mem_nhds h0) hφ).continuousOn.continuousAt
    (hV.mem_nhds h0)).tendsto
  rw [dslope_dslope_self hV h0 hφ] at h
  have ht : Tendsto (fun N : ℕ => (((√N)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : (√(N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hN0).ne'
  rw [Function.comp_apply, rescaled_line_of_ne hU hx₀ hψ hcrit _ (ofReal_ne_zero.2 hs),
    complexPoint_add_real, ← ofReal_pow, inv_pow, Real.sq_sqrt hN0.le, ofReal_inv, div_inv_eq_mul,
    ofReal_natCast, mul_comm]

/-- On a compact set a locally uniform limit bounds the functions. -/
theorem exists_norm_le {G : ℕ → (Fin n → ℂ) → ℂ} {A : (Fin n → ℂ) → ℂ} (hU : IsOpen U)
    (hG : ∀ᶠ N in atTop, ContinuousOn (G N) U) (hlim : TendstoLocallyUniformlyOn G A atTop U)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ N in atTop, ∀ z ∈ K, ‖G N z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hlim.continuousOn hG.frequently).mono hKU)
  refine ⟨max (M + 1) 0, le_max_right _ _, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim K hKU hK) 1 one_pos] with N hN z hz
  have h1 := hN z hz
  rw [dist_eq_norm_sub'] at h1
  have h2 := norm_le_norm_add_norm_sub' (G N z) (A z)
  exact le_max_of_le_left (by linarith [hM z hz])

/-- **The leading order of the saddle point method.** -/
theorem tendsto_pow_mul_setIntegral (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    {W : Set (Fin n → ℝ)} (hW : IsCompact W) (hx₀ : W ∈ 𝓝 x₀)
    (hmem : ∀ x ∈ W, complexPoint x y ∈ U) (hcrit : fderiv ℂ ψ (complexPoint x₀ y) = 0) {c : ℝ}
    (hc : 0 < c) (hmax : ∀ x ∈ W,
      (ψ (complexPoint x y)).re ≤ (ψ (complexPoint x₀ y)).re - c * ‖x - x₀‖ ^ 2)
    {G : ℕ → (Fin n → ℂ) → ℂ} {A : (Fin n → ℂ) → ℂ}
    (hG : ∀ᶠ N in atTop, ContinuousOn (G N) U) (hlim : TendstoLocallyUniformlyOn G A atTop U) :
    Tendsto (fun N : ℕ => ((√N ^ n : ℝ) : ℂ) * ∫ x in W, G N (complexPoint x y) *
        cexp (N * (ψ (complexPoint x y) - ψ (complexPoint x₀ y)))) atTop
      (𝓝 (A (complexPoint x₀ y) *
        ∫ u : Fin n → ℝ, cexp (saddleForm ψ (complexPoint x₀ y) (realVec u)))) := by
  have hbd : ∃ M, 0 ≤ M ∧ ∀ᶠ N in atTop, ∀ x ∈ W, ‖G N (complexPoint x y)‖ ≤ M := by
    have hc := continuous_complexPoint continuous_id (continuous_const (y := y))
    obtain ⟨M, hM0, hM⟩ := exists_norm_le hU hG hlim (hW.image hc) (image_subset_iff.2 hmem)
    exact ⟨M, hM0, hM.mono fun N hN x hx => hN _ (mem_image_of_mem _ hx)⟩
  obtain ⟨M, hM0, hM⟩ := hbd
  have hx₀W := mem_of_mem_nhds hx₀
  set p := complexPoint x₀ y
  set F : ℕ → (Fin n → ℝ) → ℂ := fun N x => G N (complexPoint x y) *
    cexp (N * (ψ (complexPoint x y) - ψ p)) with hF
  have ht : Tendsto (fun N : ℕ => (√N)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have htu : ∀ u : Fin n → ℝ, Tendsto (fun N : ℕ => x₀ + (√N)⁻¹ • u) atTop (𝓝 x₀) := fun u => by
    simpa using (ht.smul_const u).const_add x₀
  have hsub : ∀ᶠ N : ℕ in atTop, ((√N ^ n : ℝ) : ℂ) * ∫ x in W, F N x =
      ∫ u, W.indicator (F N) (x₀ + (√N)⁻¹ • u) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    rw [Measure.integral_comp_smul volume (fun u => W.indicator (F N) (x₀ + u)),
      integral_add_left_eq_self, integral_indicator hW.measurableSet, Module.finrank_fin_fun,
      inv_pow, inv_inv, abs_of_pos (by positivity), real_smul]
  refine Tendsto.congr' (hsub.mono fun N hN => hN.symm) ?_
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => M * (Real.exp (-(c * ‖u‖ ^ 2)) * (1 + ‖u‖) ^ 0)) ?_ ?_
    ((integrable_gaussian_mul_pow hc 0).const_mul M) ?_
  · filter_upwards [hG] with N hGN
    have hg : Continuous fun u : Fin n → ℝ => x₀ + (√N)⁻¹ • u := by fun_prop
    have hs := hW.measurableSet.preimage hg.measurable
    refine (aestronglyMeasurable_indicator_iff (f := fun u => F N (x₀ + (√N)⁻¹ • u)) hs).2 ?_
    have hc : ContinuousOn (F N) W := by
      have hp : ContinuousOn (fun x => complexPoint x y) W :=
        (continuous_complexPoint continuous_id continuous_const).continuousOn
      exact (hGN.comp hp hmem).mul (continuousOn_const.mul
        ((hψ.continuousOn.comp hp hmem).sub continuousOn_const)).cexp
    exact (hc.comp hg.continuousOn fun u hu => hu).aestronglyMeasurable hs
  · filter_upwards [hM, eventually_gt_atTop 0] with N hMN hN
    refine .of_forall fun u => ?_
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    by_cases hu : x₀ + (√N)⁻¹ • u ∈ W
    · rw [indicator_of_mem hu, norm_mul, pow_zero, mul_one]
      refine mul_le_mul (hMN _ hu) ?_ (norm_nonneg _) hM0
      rw [norm_exp, ← ofReal_natCast, re_ofReal_mul, Real.exp_le_exp, sub_re]
      have h := hmax _ hu
      rw [add_sub_cancel_left, norm_smul, mul_pow, norm_inv, inv_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hN0.le] at h
      calc (N : ℝ) * ((ψ (complexPoint (x₀ + (√N)⁻¹ • u) y)).re - (ψ p).re)
          ≤ N * -(c * ((N : ℝ)⁻¹ * ‖u‖ ^ 2)) := by gcongr; linarith
        _ = -(c * ‖u‖ ^ 2) := by field_simp
    · rw [indicator_of_notMem hu, norm_zero]
      positivity
  · refine .of_forall fun u => ?_
    have hA : Tendsto (fun N : ℕ => G N (complexPoint (x₀ + (√N)⁻¹ • u) y)) atTop (𝓝 (A p)) := by
      refine hlim.tendsto_comp (hlim.continuousOn hG.frequently _ (hmem _ hx₀W)) (hmem _ hx₀W) ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_complexPoint continuous_id continuous_const).tendsto x₀).comp (htu u)
      · filter_upwards [(htu u).eventually hx₀] with N hN using hmem _ hN
    refine (hA.mul (tendsto_mul_sub hU hψ (hmem _ hx₀W) hcrit u).cexp).congr' ?_
    filter_upwards [(htu u).eventually hx₀] with N hN
    rw [indicator_of_mem hN]

/-- A smaller exponential does not change the growth. -/
theorem tendsto_pow_mul_div_exp {J : ℕ → ℂ} {C v : ℝ} {q : ℂ} (hv : v < q.re)
    (hJ : ∀ᶠ N : ℕ in atTop, ‖J N‖ ≤ C * Real.exp (N * v)) (n : ℕ) :
    Tendsto (fun N : ℕ => ((√N ^ n : ℝ) : ℂ) * J N / cexp (N * q)) atTop (𝓝 0) := by
  have hexp := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 / 2 : ℝ) * n) _
    (sub_pos.2 hv)).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hexp
  refine squeeze_zero_norm' (hJ.mono fun N hN => ?_) hexp
  rw [norm_div, norm_mul, norm_exp, ← ofReal_natCast N, re_ofReal_mul, norm_real,
    Real.norm_of_nonneg (by positivity), Function.comp_apply, Real.rpow_mul_natCast
    (Nat.cast_nonneg N), ← Real.sqrt_eq_rpow]
  calc _ ≤ √N ^ n * (C * Real.exp (N * v)) / Real.exp (N * q.re) := by gcongr
    _ = C * (√N ^ n * (Real.exp (N * v) * (Real.exp (N * q.re))⁻¹)) := by ring
    _ = _ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 3
      ring_nf

/-- An integral that differs from the integral over a neighbourhood of the saddle by a smaller
exponential has the growth of the saddle. -/
theorem tendsto_of_norm_sub_setIntegral_le (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    {W : Set (Fin n → ℝ)} (hW : IsCompact W) (hx₀ : W ∈ 𝓝 x₀)
    (hmem : ∀ x ∈ W, complexPoint x y ∈ U) (hcrit : fderiv ℂ ψ (complexPoint x₀ y) = 0) {c : ℝ}
    (hc : 0 < c) (hmax : ∀ x ∈ W,
      (ψ (complexPoint x y)).re ≤ (ψ (complexPoint x₀ y)).re - c * ‖x - x₀‖ ^ 2)
    {F : ℕ → (Fin n → ℂ) → ℂ} {A : (Fin n → ℂ) → ℂ} (hF : ∀ᶠ N in atTop, ContinuousOn (F N) U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * ψ z))) A atTop U)
    {J : ℕ → ℂ} {C v : ℝ} (hv : v < (ψ (complexPoint x₀ y)).re)
    (hJ : ∀ᶠ N : ℕ in atTop, ‖J N - ∫ x in W, F N (complexPoint x y)‖ ≤ C * Real.exp (N * v)) :
    Tendsto (fun N : ℕ => ((√N ^ n : ℝ) : ℂ) * J N / cexp (N * ψ (complexPoint x₀ y))) atTop
      (𝓝 (A (complexPoint x₀ y) *
        ∫ u : Fin n → ℝ, cexp (saddleForm ψ (complexPoint x₀ y) (realVec u)))) := by
  have hmain := tendsto_pow_mul_setIntegral (G := fun N z => F N z * cexp (-(N * ψ z)))
    hU hψ hW hx₀ hmem hcrit hc hmax
    (hF.mono fun N hN => hN.mul (continuousOn_const.mul hψ.continuousOn).neg.cexp) hlim
  set p := complexPoint x₀ y
  have herr := tendsto_pow_mul_div_exp hv hJ n
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr fun N => ?_
  have hW' : ∫ x in W, F N (complexPoint x y) * cexp (-(N * ψ (complexPoint x y))) *
      cexp (N * (ψ (complexPoint x y) - ψ p)) =
      (∫ x in W, F N (complexPoint x y)) / cexp (N * ψ p) := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [mul_assoc, ← Complex.exp_add, div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    ring
  rw [hW']
  ring

end KashaevVolumeConjecture.LatticeSaddle
