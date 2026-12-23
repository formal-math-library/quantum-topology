import Canon.Published2.KleinModel
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Conformal barycentres

A mass distribution on the sphere at infinity of hyperbolic space pulls each point of the space
towards the points at infinity. Where the pull is balanced lies the conformal barycentre.

## Main definition

* `Published2.IsConformalBarycentre μ x`: the point `x` is a conformal barycentre of `μ`.
-/

noncomputable section

open MeasureTheory

namespace Published2

/-- A point `x` of hyperbolic `n`-space is a **conformal barycentre** of a finite measure `μ` on the
sphere at infinity if the unit tangent vectors at `x` that point to the points of the sphere have
the mean value zero for `μ`.

In the hyperboloid model the unit tangent vector at `x` that points to the null vector `ξ` is
`ξ / ⟨x, ξ⟩ - x`.

See more: standard textbooks
Convention: `x` lies on the sheet `x₀ > 0` of the hyperboloid `⟨x, x⟩ = 1`; the total mass of `μ` need not be one, and for the measure zero every point is a barycentre. -/
def IsConformalBarycentre {n : ℕ} (μ : FiniteMeasure (KleinModel.idealSphere n))
    (x : Fin (n + 1) → ℝ) : Prop :=
  MinkowskiSpace.form (n + 1) x x = 1 ∧ 0 < x 0 ∧
    ∫ ξ : KleinModel.idealSphere n, ((MinkowskiSpace.form (n + 1) x ξ)⁻¹ • ξ.1 - x) ∂μ = 0

end Published2

end
