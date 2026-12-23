import Canon.Topology.Knot.VolumeConjecture.DehnFilling
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace FigureEightKnot

open Complex Filter Topology

/-- The integrand `log(1 - y)/y` of `Li₂` tends to `-1` as `y → 0` with `y ≠ 0`: it is the slope
at `0` of `y ↦ log(1 - y)`, whose derivative there is `-1`. So the integrand read as `-1` at
`y = 0` is its continuous extension there.
Catalogue: qt-def-the-potential-function-h. -/
theorem tendsto_log_one_sub_div_self :
    Tendsto (fun y : ℂ ↦ log (1 - y) / y) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hd : HasDerivAt (fun y : ℂ ↦ log (1 - y)) (-1 / (1 - 0)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_sub 1).clog (by rw [id, sub_zero]; exact one_mem_slitPlane)
  rw [sub_zero, div_one] at hd
  refine hd.tendsto_slope_zero.congr fun y ↦ ?_
  simp only [zero_add, sub_zero, log_one, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- For `w ≠ 0`, `Li₂(w)` (`Complex.dilog w = -∫₀¹ log(1 - t w)/t dt`) is minus the integral of
`f(y) = log(1 - y)/y`, read as `-1` at `y = 0`, along the straight segment `t ↦ t w`,
`0 ≤ t ≤ 1`: `Li₂(w) = -∫₀¹ f(t w) · w dt`, with the principal `log`. For `0 < t ≤ 1` the two
integrands agree, since `t w ≠ 0`.
Catalogue: qt-def-the-potential-function-h. -/
theorem dilog_eq_neg_segmentIntegral {w : ℂ} (hw : w ≠ 0) :
    dilog w = -∫ t in (0 : ℝ)..1,
      (if (t : ℂ) * w = 0 then -1 else log (1 - t * w) / (t * w)) * w := by
  rw [dilog]
  congr 1
  refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
  rw [if_neg (mul_ne_zero ht0 hw)]
  field_simp

/-- Murakami's potential function with `Li₂` written as its integral: for nonzero complex `ζ`, `η`
with neither `1/(ζη)` nor `ζ/η` in the real ray `[1, ∞)`,
`H(ζ, η) = -∫₀^{1/(ζη)} log(1 - y)/y dy + ∫₀^{ζ/η} log(1 - y)/y dy + log ζ · log η`.
Each integral is taken along the straight segment from `0` to its end point `w`, as
`∫₀¹ f(t w) · w dt`, with the principal `log`, and the integrand `f(y) = log(1 - y)/y` is read as
its limit `-1` at `y = 0` (`FigureEightKnot.tendsto_log_one_sub_div_self`). The two conditions
off `[1, ∞)` say that each segment misses the cut of the principal `log`; the proof does not use
them, and the identity holds for all nonzero `ζ`, `η`
(`FigureEightKnot.dilog_eq_neg_segmentIntegral`).
See more: murakami-intro-volume-conjecture, §5.2.2, equation (5.2).
See more: murakami-intro-volume-conjecture, p. 24, unnumbered.
Catalogue: qt-def-the-potential-function-h. -/
theorem potentialFunction_eq_segmentIntegral {ζ η : ℂ} (hζ : ζ ≠ 0) (hη : η ≠ 0)
    (_h₁ : 1 / (ζ * η) ∉ ofReal '' Set.Ici 1) (_h₂ : ζ / η ∉ ofReal '' Set.Ici 1) :
    potentialFunction ζ η =
      -(∫ t in (0 : ℝ)..1,
          (if (t : ℂ) * (1 / (ζ * η)) = 0 then -1
            else log (1 - t * (1 / (ζ * η))) / (t * (1 / (ζ * η)))) * (1 / (ζ * η))) +
        (∫ t in (0 : ℝ)..1,
          (if (t : ℂ) * (ζ / η) = 0 then -1 else log (1 - t * (ζ / η)) / (t * (ζ / η))) *
            (ζ / η)) +
        log ζ * log η := by
  rw [potentialFunction, dilog_eq_neg_segmentIntegral (one_div_ne_zero (mul_ne_zero hζ hη)),
    dilog_eq_neg_segmentIntegral (div_ne_zero hζ hη)]
  ring

end FigureEightKnot
