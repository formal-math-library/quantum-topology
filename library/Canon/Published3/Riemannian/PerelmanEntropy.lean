/-
Perelman's entropy functional on a Riemannian manifold.
-/
import Canon.Published3.Riemannian.LaplaceBeltrami
import Canon.Riemannian.VolumeMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Perelman's entropy

Let `g` be a Riemannian metric on a manifold `M` of dimension `n` and `τ > 0` a scale. A positive
function `u` on `M` is written as `u = (4πτ)^(-n/2) e^(-f)` with the potential `f`.

* `Published3.Riemannian.entropyDensity g u τ x`: the integrand `(τ (|∇f|² + R) + f - n) u`.
* `Published3.Riemannian.entropy g u τ`: the entropy `W(g, f, τ)`, its integral over `M`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*}

/-- The potential `f` of a positive density `u` at the scale `τ` on a manifold of dimension `n`,
with `u = (4πτ)^(-n/2) e^(-f)`. -/
noncomputable def densityPotential (n : ℕ) (u : M → ℝ) (τ : ℝ) (x : M) : ℝ :=
  -Real.log ((4 * Real.pi * τ) ^ ((n : ℝ) / 2) * u x)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The **integrand of Perelman's entropy** at the point `x`, for the metric `g` on the `n`-manifold
`M`, the positive density `u` and the scale `τ`: the number `(τ (|∇f|² + R) + f - n) u`, where the
potential `f` is defined by `u = (4πτ)^(-n/2) e^(-f)` and `R` is the scalar curvature.

See more: G. Perelman, The entropy formula for the Ricci flow and its geometric applications, (3.1)
Convention: the functional is written in the density u in place of the potential f, which it determines; u and τ are positive in the source, and other values of them give a number without meaning. -/
noncomputable def entropyDensity
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (u : M → ℝ) (τ : ℝ) (x : M) : ℝ :=
  (τ * (gradientNormSqAt g (densityPotential n u τ) x + scalarCurvatureAt g x) +
    densityPotential n u τ x - n) * u x

/-- **Perelman's entropy** `W(g, f, τ) = ∫ (τ (|∇f|² + R) + f - n) (4πτ)^(-n/2) e^(-f) dV` of the
Riemannian metric `g` on the manifold `M` at the scale `τ`, for the density
`u = (4πτ)^(-n/2) e^(-f)`: the integral of `entropyDensity` for the volume measure of `g`.

See more: G. Perelman, The entropy formula for the Ricci flow and its geometric applications, (3.1)
Convention: the functional is written in the density u in place of the potential f; in the source M is closed, u and τ are positive and u has integral 1, none of which is asked; the value is 0 where the integral does not converge absolutely. -/
noncomputable def entropy [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (u : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, entropyDensity g u τ x ∂_root_.Riemannian.volumeMeasure g

end Published3.Riemannian
