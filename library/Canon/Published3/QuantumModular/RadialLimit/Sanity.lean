import Canon.Published3.QuantumModular.RadialLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the radial limits at rational numbers

* Property: the value is the limit along the vertical line, whenever there is one.
* Values: a function that is continuous on the plane has its own value as limit, such as
  `exp (2πiτ)`, and `exp (-2πi / τ)`, which has no continuous extension to `0`, has the radial limit
  `0` there.
* Without a limit: the function `1 / τ` is unbounded near `0`, and its value there is the same as
  that of any other function without a limit.
-/

noncomputable section

namespace Published3.RadialLimitSanity

open Complex Filter
open scoped Real Topology UpperHalfPlane

/-- Property. A limit along the vertical line at `x` is the radial limit. -/
theorem radialLimit_eq {f : ℍ → ℂ} {x : ℚ} {v : ℂ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ τ : ℍ, τ.re = x → τ.im < δ → ‖f τ - v‖ < ε) : radialLimit f x = v := by
  refine Tendsto.limUnder_eq (Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := h ε hε
  refine ⟨δ, hδ, fun {t} ht htδ => ?_⟩
  have him : 0 < ((x : ℂ) + t * I).im := by
    rw [← ofReal_ratCast]
    simpa using ht
  rw [dist_eq_norm, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  refine h _ ?_ ?_
  · change ((x : ℂ) + t * I).re = x
    rw [← ofReal_ratCast]
    simp
  · change ((x : ℂ) + t * I).im < δ
    rw [← ofReal_ratCast]
    rw [Real.dist_eq, sub_zero, abs_of_pos ht] at htδ
    simpa using htδ

/-- Value. A continuous function on the plane has its own value at `x` as radial limit. -/
theorem radialLimit_of_continuous {g : ℂ → ℂ} (hg : Continuous g) (x : ℚ) :
    radialLimit (fun τ => g τ) x = g x := by
  refine radialLimit_eq fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hg x ε hε
  refine ⟨δ, hδ, fun τ hre him => ?_⟩
  rw [← dist_eq_norm]
  refine h _ ?_
  have e : (τ : ℂ) - x = τ.im * I := by
    apply Complex.ext
    · rw [← ofReal_ratCast]
      simp [hre]
    · rw [← ofReal_ratCast]
      simp
  rw [dist_eq_norm, e, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg τ.im_pos.le]
  exact him

/-- Value. The function `exp (2πiτ)` has the radial limit `exp (2πix)` at `x`. -/
theorem radialLimit_exp (x : ℚ) :
    radialLimit (fun τ => exp (2 * π * I * τ)) x = exp (2 * π * I * x) :=
  radialLimit_of_continuous (g := fun z => exp (2 * π * I * z)) (by fun_prop) x

/-- Value. The function `exp (-2πi / τ)` has the radial limit `0` at `0`, although it has no limit
on the upper half-plane there. -/
theorem radialLimit_exp_inv : radialLimit (fun τ => exp (-(2 * π * I / τ))) 0 = 0 := by
  refine radialLimit_eq fun ε hε => ⟨ε, hε, fun τ hre him => ?_⟩
  have hy := τ.im_pos
  have e : (τ : ℂ) = τ.im * I := by
    apply Complex.ext
    · simpa using hre
    · simp
  have e' : -(2 * π * I / τ) = ((-(2 * π / τ.im) : ℝ) : ℂ) := by
    have h0 : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    rw [e]
    push_cast
    field_simp
  rw [sub_zero, e', norm_exp_ofReal, Real.exp_neg]
  have h1 : 2 * π / τ.im < Real.exp (2 * π / τ.im) := by
    linarith [Real.add_one_le_exp (2 * π / τ.im)]
  have h2 : 0 < 2 * π / τ.im := by positivity
  calc (Real.exp (2 * π / τ.im))⁻¹ < (2 * π / τ.im)⁻¹ := inv_strictAnti₀ h2 h1
    _ = τ.im / (2 * π) := inv_div _ _
    _ ≤ τ.im := div_le_self hy.le (by linarith [Real.two_le_pi])
    _ < ε := him

/-- Convention. Where two functions have no limit, their values say nothing about them: they are
equal. -/
theorem radialLimit_eq_of_forall_not {f g : ℍ → ℂ} {x y : ℚ}
    (hf : ∀ v, ¬ Tendsto (fun t : ℝ => f (UpperHalfPlane.ofComplex (x + t * I))) (𝓝[>] 0) (𝓝 v))
    (hg : ∀ v, ¬ Tendsto (fun t : ℝ => g (UpperHalfPlane.ofComplex (y + t * I))) (𝓝[>] 0) (𝓝 v)) :
    radialLimit f x = radialLimit g y := by
  have h : (fun v => map (fun t : ℝ => f (UpperHalfPlane.ofComplex (x + t * I))) (𝓝[>] 0) ≤ 𝓝 v) =
      fun v => map (fun t : ℝ => g (UpperHalfPlane.ofComplex (y + t * I))) (𝓝[>] 0) ≤ 𝓝 v :=
    funext fun v => propext ⟨fun h => (hf v h).elim, fun h => (hg v h).elim⟩
  exact congrArg Classical.epsilon h

/-- Convention. The function `1 / τ` has no limit along the vertical line at `0`. -/
theorem not_tendsto_inv (v : ℂ) :
    ¬ Tendsto (fun t : ℝ => (UpperHalfPlane.ofComplex ((0 : ℚ) + t * I) : ℂ)⁻¹) (𝓝[>] 0) (𝓝 v) := by
  intro h
  refine not_tendsto_nhds_of_tendsto_atTop (f := fun t : ℝ => t⁻¹) tendsto_inv_nhdsGT_zero ‖v‖ ?_
  refine h.norm.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  have him : 0 < (((0 : ℚ) : ℂ) + t * I).im := by simpa using ht'
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  change ‖(((0 : ℚ) : ℂ) + t * I)⁻¹‖ = t⁻¹
  rw [Rat.cast_zero, zero_add, norm_inv, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_of_nonneg ht'.le]

end Published3.RadialLimitSanity

end
