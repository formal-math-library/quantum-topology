import Canon.TangleGeneral.Generation.Proofs.CurveFamily

/-!
# Paths in the plane of the last space coordinate and the time

A smooth family of paths in that plane, with the velocity of each path.

## Main definitions

* `TangleGeneral.Values.PlanePath`, `PlanePath.velocity`: the paths and their velocities.
-/

open Set HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {l : ℕ}

/-- A smooth family of paths in the plane. -/
structure PlanePath (l : ℕ) where
  /-- The points. -/
  point : ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ
  /-- The paths are smooth. -/
  smooth : ContDiff ℝ ∞ point

namespace PlanePath

variable (P : PlanePath l)

/-- The velocity of the paths. -/
def velocity (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ × ℝ :=
  fderiv ℝ P.point q (1, 0)

/-- The velocity from the derivative of one path. -/
theorem velocity_eq {τ : ℝ} {s : Fin (l + 1) → ℝ} {v : ℝ × ℝ}
    (h : HasDerivAt (fun x ↦ P.point (x, s)) v τ) : P.velocity (τ, s) = v :=
  ((P.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s))).unique h

end PlanePath

end TangleGeneral.Values

end
