/-
Perelman's entropy as a functional of the square root of the density.
-/
import Canon.Published3.Riemannian.LaplaceBeltrami
import Canon.Riemannian.VolumeMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Perelman's entropy in the square root of the density

Perelman's entropy of a Riemannian metric `g` on an `n`-manifold at the scale `τ` is the integral of
`(τ (|∇f|² + R) + f - n) u` for the density `u = (4πτ)^(-n/2) e^(-f)`. In terms of `w = √u` it has
no quotient, and it is the functional of a logarithmic Sobolev inequality.

* `Published3.Riemannian.sqrtEntropyDensity g w τ x`: the integrand at the point `x`.
* `Published3.Riemannian.sqrtEntropy g w τ`: its integral by the volume measure of `g`.
-/

open scoped Manifold ContDiff
open Bundle MeasureTheory

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The integrand of Perelman's entropy at the scale `τ`, written in the square root `w` of the
density: `τ (4 |∇w|² + R w²) - w² log w² - (n/2 log (4πτ) + n) w²` at the point `x`.

Original citation: Chow et al., The Ricci Flow.
See more: standard notion (Perelman's W-entropy written in the square root w of the density; Cao and Zhu,
Hamilton-Perelman's Proof of the Poincaré Conjecture and the Geometrization Conjecture,
arXiv:math/0612069, §1.5 (after Corollary 1.5.5))
Convention: `R` is positive on round spheres; `w` is any real function, and where it is `0` the term `w² log w²` is `0`. -/
noncomputable def sqrtEntropyDensity
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (w : M → ℝ) (τ : ℝ) (x : M) : ℝ :=
  τ * (4 * gradientNormSqAt g w x + scalarCurvatureAt g x * w x ^ 2) -
    w x ^ 2 * Real.log (w x ^ 2) - (n / 2 * Real.log (4 * Real.pi * τ) + n) * w x ^ 2

/-- **Perelman's entropy** `W` of the metric `g` at the scale `τ`, as a functional of the square
root `w` of the density: the integral over the manifold of
`τ (4 |∇w|² + R w²) - w² log w² - (n/2 log (4πτ) + n) w²` by the volume measure of `g`.

Original citation: Chow et al., The Ricci Flow.
See more: standard notion (Perelman's W-entropy written in the square root w of the density; Cao and Zhu,
Hamilton-Perelman's Proof of the Poincaré Conjecture, arXiv:math/0612069, §1.5 (after Corollary
1.5.5))
Convention: `w` is any real function, normalised to `∫ w² = 1` in the usual definition; if the integrand is not integrable the value is `0`. -/
noncomputable def sqrtEntropy [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (w : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, sqrtEntropyDensity g w τ x ∂_root_.Riemannian.volumeMeasure g

end Published3.Riemannian
