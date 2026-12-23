import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Gaussian
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Saddle
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The Gaussian integral at a saddle

If the gradient of `f` near the critical point `z₀` has the derivative `H` there, the saddle form
is half the quadratic form of `H`.  A maximum of quadratic order of `Re f` on the real chart makes
its real part negative definite, so the Gaussian integral in the leading coefficient of the
saddle point expansion is not zero.

## Main results

* `VolumeConjecture.Expansion.saddleForm_eq_quadratic`: the saddle form from a gradient.
* `VolumeConjecture.Expansion.fderiv_eq_zero_of_gradient`: criticality from a gradient.
* `VolumeConjecture.Expansion.re_saddleForm_le`: negativity from the maximum on the chart.
* `VolumeConjecture.Expansion.integral_exp_saddleForm_ne_zero`: the Gaussian integral is not zero;
  `integral_exp_saddleForm_mulVec_ne_zero` is the same on a chart of complex directions.
-/

noncomputable section

open Filter Topology Complex MeasureTheory
open scoped Matrix

namespace VolumeConjecture.Expansion

variable {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ} {z₀ : ι → ℂ}
  {g : (ι → ℂ) → ι → ℂ} {H : Matrix ι ι ℂ}

/-- The saddle form of a function whose gradient `g` has the derivative `H` at the critical
point is half the quadratic form of `H`. -/
theorem saddleForm_eq_quadratic
    (hfg : ∀ᶠ z in 𝓝 z₀, ∀ v, HasDerivAt (fun t : ℂ => f (z + t • v)) (∑ i, g z i * v i) 0)
    (hgH : ∀ v i, HasDerivAt (fun t : ℂ => g (z₀ + t • v) i) (∑ j, H i j * v j) 0)
    (v : ι → ℂ) : saddleForm f z₀ v = (∑ i, ∑ j, H i j * v i * v j) / 2 := by
  have hl : Tendsto (fun t : ℂ => z₀ + t • v) (𝓝 0) (𝓝 z₀) :=
    (by fun_prop : Continuous fun t : ℂ => z₀ + t • v).tendsto' 0 z₀ (by simp)
  have h1 : deriv (fun t : ℂ => f (z₀ + t • v)) =ᶠ[𝓝 0]
      fun t => ∑ i, g (z₀ + t • v) i * v i := by
    filter_upwards [hl.eventually hfg] with t ht
    have h := (ht v).scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
    simp only [Function.comp_def, one_smul, sub_smul, add_assoc, add_sub_cancel] at h
    exact h.deriv
  have h2 : HasDerivAt (fun t : ℂ => ∑ i, g (z₀ + t • v) i * v i)
      (∑ i, (∑ j, H i j * v j) * v i) 0 :=
    HasDerivAt.fun_sum fun i _ => (hgH v i).mul_const (v i)
  rw [saddleForm, show iteratedDeriv 2 (fun t : ℂ => f (z₀ + t • v)) =
    deriv (deriv fun t : ℂ => f (z₀ + t • v)) by rw [iteratedDeriv_succ, iteratedDeriv_one],
    h1.deriv_eq, h2.deriv]
  congr 1
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {U : Set (ι → ℂ)} {S : Set (ι → ℝ)} {c : ℝ}

/-- A point at which the gradient vanishes is critical. -/
theorem fderiv_eq_zero_of_gradient (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hfg : ∀ v, HasDerivAt (fun t : ℂ => f (z₀ + t • v)) (∑ i, g z₀ i * v i) 0)
    (hg : g z₀ = 0) : fderiv ℂ f z₀ = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [((hf.differentiableAt (hU.mem_nhds hz₀)).hasFDerivAt.hasLineDerivAt v).unique (hfg v)]
  simp [hg]

/-- A maximum of quadratic order on the real chart makes the saddle form negative definite. -/
theorem re_saddleForm_le (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hcrit : fderiv ℂ f z₀ = 0) (hS0 : S ∈ 𝓝 0)
    (hmax : ∀ x ∈ S, (f (z₀ + realVec x)).re ≤ (f z₀).re - c * ‖x‖ ^ 2) (u : ι → ℝ) :
    (saddleForm f z₀ (realVec u)).re ≤ -(c * ‖u‖ ^ 2) := by
  set φ := fun s : ℂ => f (z₀ + s • realVec u)
  have hV : IsOpen {s : ℂ | z₀ + s • realVec u ∈ U} := hU.preimage (by fun_prop)
  have h0 : (0 : ℂ) ∈ {s : ℂ | z₀ + s • realVec u ∈ U} := by simpa using hz₀
  have hφ : DifferentiableOn ℂ φ {s : ℂ | z₀ + s • realVec u ∈ U} :=
    hf.comp (f := fun s : ℂ => z₀ + s • realVec u) (by fun_prop) fun s hs => hs
  have hq : Tendsto (fun t : ℝ => (dslope (dslope φ 0) 0 (t : ℂ)).re) (𝓝[≠] 0)
      (𝓝 (saddleForm f z₀ (realVec u)).re) := by
    have h := ((differentiableOn_dslope_dslope (hV.mem_nhds h0) hφ).continuousOn.continuousAt
      (hV.mem_nhds h0)).tendsto
    rw [dslope_dslope_self hV h0 hφ] at h
    exact (continuous_re.tendsto _).comp (h.comp
      ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds))
  refine le_of_tendsto hq ?_
  have hline : ∀ᶠ t : ℝ in 𝓝[≠] 0, t • u ∈ S :=
    (((by fun_prop : Continuous fun t : ℝ => t • u).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually hS0
  filter_upwards [hline, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
  rw [rescaled_line_of_ne hU hz₀ hf hcrit (realVec u) (ofReal_ne_zero.2 ht0), ← ofReal_pow,
    div_ofReal_re, sub_re, div_le_iff₀ (by positivity)]
  have h := hmax _ ht
  rw [realVec_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  nlinarith

/-- The Gaussian integral in the leading coefficient of the saddle point expansion is not
zero. -/
theorem integral_exp_saddleForm_ne_zero (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hf : DifferentiableOn ℂ f U) (hcrit : fderiv ℂ f z₀ = 0) (hS0 : S ∈ 𝓝 0) (hc : 0 < c)
    (hmax : ∀ x ∈ S, (f (z₀ + realVec x)).re ≤ (f z₀).re - c * ‖x‖ ^ 2)
    (hfg : ∀ᶠ z in 𝓝 z₀, ∀ v, HasDerivAt (fun t : ℂ => f (z + t • v)) (∑ i, g z i * v i) 0)
    (hgH : ∀ v i, HasDerivAt (fun t : ℂ => g (z₀ + t • v) i) (∑ j, H i j * v j) 0) :
    ∫ u : ι → ℝ, Complex.exp (saddleForm f z₀ (realVec u)) ≠ 0 := by
  have key : ∀ u : ι → ℝ, saddleForm f z₀ (realVec u) =
      -∑ i, ∑ j, ((-1 / 4 : ℂ) • (H + Hᵀ)) i j * u i * u j := fun u => by
    rw [saddleForm_eq_quadratic hfg hgH]
    have hswap : ∑ i, ∑ j, H j i * (u i : ℂ) * u j = ∑ i, ∑ j, H i j * (u i : ℂ) * u j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, mul_add,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, realVec]
    simp only [mul_assoc] at hswap
    rw [hswap]
    ring
  simp_rw [key]
  refine integral_exp_neg_quadratic_ne_zero ((Matrix.isSymm_add_transpose_self H).smul _)
    fun x hx => ?_
  have h := re_saddleForm_le hU hz₀ hf hcrit hS0 hmax x
  rw [key, neg_re] at h
  have : 0 < c * ‖x‖ ^ 2 := by positivity
  linarith

/-- The same on a chart `u ↦ z₀ + M u` of complex directions. -/
theorem integral_exp_saddleForm_mulVec_ne_zero [DecidableEq ι] (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hf : DifferentiableOn ℂ f U) (hcrit : fderiv ℂ f z₀ = 0) (hS0 : S ∈ 𝓝 0) (hc : 0 < c)
    (M : Matrix ι ι ℂ)
    (hmax : ∀ x ∈ S, (f (z₀ + M *ᵥ realVec x)).re ≤ (f z₀).re - c * ‖x‖ ^ 2)
    (hfg : ∀ᶠ z in 𝓝 z₀, ∀ v, HasDerivAt (fun t : ℂ => f (z + t • v)) (∑ i, g z i * v i) 0)
    (hgH : ∀ v i, HasDerivAt (fun t : ℂ => g (z₀ + t • v) i) (∑ j, H i j * v j) 0) :
    ∫ u : ι → ℝ, Complex.exp (saddleForm f z₀ (M *ᵥ realVec u)) ≠ 0 := by
  set ψ : (ι → ℂ) → ι → ℂ := fun w => z₀ + M *ᵥ (w - z₀) with hψ
  set Λ := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  have hψd : ∀ w, HasFDerivAt ψ Λ w := fun w => by
    have := (Λ.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z₀)).const_add z₀
    simpa [hψ, Λ, Function.comp_def] using this
  have hψdiff : Differentiable ℂ ψ := fun w => (hψd w).differentiableAt
  have hψ0 : ψ z₀ = z₀ := by simp [hψ]
  have hψline : ∀ w v : ι → ℂ, ∀ t : ℂ, ψ (w + t • v) = ψ w + t • (M *ᵥ v) := fun w v t => by
    simp only [hψ, add_sub_right_comm, Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc]
  have h := integral_exp_saddleForm_ne_zero (f := f ∘ ψ) (g := fun w => g (ψ w) ᵥ* M)
    (H := Mᵀ * H * M) (hU.preimage hψdiff.continuous)
    (show ψ z₀ ∈ U from hψ0.symm ▸ hz₀) (hf.comp hψdiff.differentiableOn fun w hw => hw) ?_ hS0 hc
    (fun x hx => by simpa [hψ, hψ0] using hmax x hx) ?_ ?_
  · simpa [saddleForm, Function.comp_def, hψline, hψ0] using h
  · rw [fderiv_comp z₀ (hψ0.symm ▸ hf.differentiableAt (hU.mem_nhds hz₀)) (hψdiff z₀), hψ0, hcrit,
      ContinuousLinearMap.zero_comp]
  · filter_upwards [(hψdiff.continuous.tendsto' z₀ z₀ hψ0).eventually hfg] with w hw v
    refine ((hw (M *ᵥ v)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun t => congrArg f (hψline w v t)
    · exact Matrix.dotProduct_mulVec (g (ψ w)) M v
  · intro v j
    have hd := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hgH (M *ᵥ v) i).mul_const (M i j)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [Matrix.vecMul, dotProduct, hψline, hψ0]
    · change ((H *ᵥ (M *ᵥ v)) ᵥ* M) j = ((Mᵀ * H * M) *ᵥ v) j
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end VolumeConjecture.Expansion

end
