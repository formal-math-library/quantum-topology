/-
Perelman's μ-functional.
-/
import Canon.Published3.Riemannian.PerelmanEntropy
import Mathlib.Data.EReal.Basic

/-!
# Perelman's μ-functional

The entropy `W(g, f, τ)` of a Riemannian metric depends on a density of total mass one.  Its infimum
over these densities depends on the metric and the scale only.  Along the Ricci flow it does not
decrease when the scale is the time that remains, and this gives the noncollapsing theorem.

## Main definition

* `Published3.Riemannian.muFunctional g τ`: the infimum of the entropy.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Published3.Riemannian

/-- **Perelman's functional** `μ(g, τ)` of the Riemannian metric `g` on the manifold `M` at the
scale `τ`: the infimum of the entropy `W(g, f, τ)` over the smooth positive densities
`u = (4πτ)^(-n/2) e^(-f)` with integral one.

See more: G. Perelman, The entropy formula for the Ricci flow and its geometric applications, Section 3.1
Convention: an extended real number; in the source M is closed and τ positive, and then the infimum is finite. -/
noncomputable def muFunctional {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (τ : ℝ) : EReal :=
  ⨅ (u : M → ℝ) (_ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (_ : ∀ x, 0 < u x)
    (_ : ∫ x, u x ∂_root_.Riemannian.volumeMeasure g = 1), (entropy g u τ : EReal)

end Published3.Riemannian
