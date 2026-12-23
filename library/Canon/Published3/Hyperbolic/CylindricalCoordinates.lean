/-
Cylindrical coordinates of hyperbolic 3-space about a geodesic.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cylindrical coordinates about a geodesic

A point of hyperbolic 3-space is described by its distance `r` from a geodesic, the angle `θ` of
rotation about it and the height `ζ` along it.  These cylindrical coordinates are also called Fermi
coordinates.  The pair `(r, θ)` is written here as the complex number `r e^{iθ}`.

## Main definition

* `Published3.cylindricalCoordinates`: the coordinates about the geodesic from `0` to `∞` of the
  upper half-space model, as a homeomorphism from `ℂ × ℝ`.
-/

noncomputable section

open Hyperbolic Real

namespace Published3

/-- Changing the modulus `r` of a complex number to `f r` is continuous if `f` is and `f 0 = 0`. -/
private theorem continuous_rescale {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    Continuous fun w : ℂ => ((f ‖w‖ / ‖w‖ : ℝ) : ℂ) * w := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h : Filter.Tendsto (fun w : ℂ => |f ‖w‖|) (nhds 0) (nhds 0) := by
      have := (hf.comp continuous_norm).abs.tendsto (0 : ℂ)
      simpa [h0] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) h
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_div, abs_norm]
    rcases eq_or_ne ‖w‖ 0 with h | h
    · rw [h, mul_zero]
      exact abs_nonneg _
    · rw [div_mul_cancel₀ _ h]
  · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((hf.comp continuous_norm).continuousAt.div continuous_norm.continuousAt hw')).mul
        continuousAt_id

/-- The number in the direction of `w` with the modulus `f ‖w‖` has this modulus. -/
private theorem norm_rescale {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ r, 0 ≤ r → 0 ≤ f r) (w : ℂ) :
    ‖((f ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ = f ‖w‖ := by
  rw [norm_mul, Complex.norm_real,
    norm_of_nonneg (div_nonneg (hf _ (norm_nonneg w)) (norm_nonneg w))]
  rcases eq_or_ne ‖w‖ 0 with h | h
  · rw [h, mul_zero, h0]
  · rw [div_mul_cancel₀ _ h]

/-- Changing the modulus by `f` and then by an inverse function `g` of `f` changes nothing. -/
private theorem rescale_rescale {f g : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hg : ∀ r, g (f r) = r) (w : ℂ) :
    ((g ‖((f ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ / ‖((f ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ : ℝ) : ℂ) *
      (((f ‖w‖ / ‖w‖ : ℝ) : ℂ) * w) = w := by
  rw [norm_rescale h0 hf, hg]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have hs : f ‖w‖ ≠ 0 := fun h =>
      hr (((hg ‖w‖).symm.trans (congrArg g (h.trans h0.symm))).trans (hg 0))
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ hs, div_self hr,
      Complex.ofReal_one, one_mul]

/-- The cylindrical coordinates, or Fermi coordinates, of hyperbolic 3-space about the geodesic from
`0` to `∞` of the upper half-space: the pair `(w, ζ)`, `w = r e^{iθ}`, is sent to the point at
distance `r` from the geodesic, turned about it by the angle `θ`, at the height `ζ` along it.  This
is the point `(τ sinh r e^{iθ}, τ)` with `τ = e^ζ / cosh r`.  The points with a given `ζ` form the
hemisphere with centre `0` and radius `e^ζ`, which the geodesic meets at a right angle.  In the
coordinates the metric is `dr² + sinh² r dθ² + cosh² r dζ²`.

See more: purcell-hyperbolic-knot-theory p.120
Convention: `r` and `θ` are the modulus and the argument of `w`, so a point of the geodesic, where `r = 0`, has one pair of coordinates; `ζ = 0` is at the point `(0, 1)` and `θ = 0` is the direction of the positive real numbers. -/
def cylindricalCoordinates : ℂ × ℝ ≃ₜ UpperHalfSpace where
  toFun p := UpperHalfSpace.mk ((exp p.2 / cosh ‖p.1‖ : ℝ) * ((sinh ‖p.1‖ / ‖p.1‖ : ℝ) * p.1))
    (exp p.2 / cosh ‖p.1‖) (div_pos (exp_pos _) (cosh_pos _))
  invFun q := ((arsinh ‖q.z / q.t‖ / ‖q.z / q.t‖ : ℝ) * (q.z / q.t), log √(‖q.z‖ ^ 2 + q.t ^ 2))
  left_inv p := by
    obtain ⟨w, ζ⟩ := p
    have hc := cosh_pos ‖w‖
    have ht : 0 < exp ζ / cosh ‖w‖ := div_pos (exp_pos ζ) hc
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (rescale_rescale sinh_zero (fun _ => sinh_nonneg_iff.2) arsinh_sinh w)
      exact congrArg (fun u : ℂ => ((arsinh ‖u‖ / ‖u‖ : ℝ) : ℂ) * u)
        (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht.ne'))
    · change log √(‖((exp ζ / cosh ‖w‖ : ℝ) : ℂ) * ((sinh ‖w‖ / ‖w‖ : ℝ) * w)‖ ^ 2 +
        (exp ζ / cosh ‖w‖) ^ 2) = ζ
      have h : (exp ζ / cosh ‖w‖ * sinh ‖w‖) ^ 2 + (exp ζ / cosh ‖w‖) ^ 2 = exp ζ ^ 2 := by
        field_simp
        rw [cosh_sq]
      rw [norm_mul, norm_rescale sinh_zero fun _ => sinh_nonneg_iff.2, Complex.norm_real,
        norm_of_nonneg ht.le, h, sqrt_sq (exp_pos ζ).le, log_exp]
  right_inv q := by
    have ht := q.t_pos
    have hz : q.t * (q.z / q.t) = q.z := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne')
    have he : exp (log √(‖q.z‖ ^ 2 + q.t ^ 2)) / cosh (arsinh ‖q.z / q.t‖) = q.t := by
      have h : ‖q.z‖ ^ 2 + q.t ^ 2 = q.t ^ 2 * (1 + ‖q.z / q.t‖ ^ 2) := by
        rw [norm_div, Complex.norm_real, norm_of_nonneg ht.le]
        field_simp
        ring
      rw [exp_log (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ht 2))), h,
        sqrt_mul (sq_nonneg _), sqrt_sq ht.le, cosh_arsinh, mul_div_cancel_right₀]
      positivity
    have hr := norm_rescale arsinh_zero (fun _ => arsinh_nonneg_iff.2) (q.z / q.t)
    have hs := rescale_rescale arsinh_zero (fun _ => arsinh_nonneg_iff.2) sinh_arsinh (q.z / q.t)
    refine UpperHalfSpace.ext ?_ ?_
    · refine Eq.trans ?_ hz
      exact congrArg₂ (fun (a : ℝ) (b : ℂ) => a * b) ((congrArg _ (congrArg cosh hr)).trans he) hs
    · exact (congrArg _ (congrArg cosh hr)).trans he
  continuous_toFun := by
    have ht : Continuous fun p : ℂ × ℝ => exp p.2 / cosh ‖p.1‖ :=
      (continuous_exp.comp continuous_snd).div
        (continuous_cosh.comp (continuous_norm.comp continuous_fst)) fun p => (cosh_pos _).ne'
    exact Continuous.subtype_mk (((Complex.continuous_ofReal.comp ht).mul
      ((continuous_rescale continuous_sinh sinh_zero).comp continuous_fst)).prodMk ht) _
  continuous_invFun := by
    have hz : Continuous fun q : UpperHalfSpace => q.z := continuous_fst.comp continuous_subtype_val
    have ht : Continuous fun q : UpperHalfSpace => q.t := continuous_snd.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_rescale continuous_arsinh arsinh_zero).comp
        (hz.div (Complex.continuous_ofReal.comp ht) fun q =>
          Complex.ofReal_ne_zero.2 q.t_pos.ne')
    · exact ((hz.norm.pow 2).add (ht.pow 2)).sqrt.log fun q =>
        (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos q.t_pos 2))).ne'

end Published3

end
