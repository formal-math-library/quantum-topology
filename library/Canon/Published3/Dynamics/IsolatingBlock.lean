/-
Isolating blocks of a vector field.
-/
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Isolating blocks

An isolating block of a flow is a compact region with smooth boundary that no trajectory touches
from inside.  Its boundary is divided into the part where the flow enters and the part where it
leaves; on the hypersurface between them the trajectories touch the region from outside.  So a
trajectory that never leaves the region stays away from its boundary.

## Main definitions

* `Published3.Dynamics.IsIsolatingBlock v h s`: the region `h ≥ 0` is an isolating block of the
  field `v`, which enters it where `s < 0` and leaves it where `s > 0`.
-/

open Filter
open scoped Manifold Topology ContDiff

namespace Published3.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The compact region `B = {h ≥ 0}` of the manifold `M`, with the smooth boundary `∂B = {h = 0}`,
is an **isolating block** of the smooth vector field `v`, with the entrance set `{h = 0, s ≤ 0}`,
the exit set `{h = 0, s ≥ 0}` and the set of tangency `τ = {h = s = 0}`:

* where `s < 0`, the field points into `B` at the boundary, and where `s > 0` it points out of `B`;
* at the points of `τ` the field is tangent to the boundary, and the trajectory through such a point
  lies outside `B` just before and just after;
* `τ` is a smooth hypersurface of the boundary.

See more: standard notion (Conley and Easton, Isolated invariant sets and isolating blocks)
Convention: the region, its boundary and the set of tangency are given by functions `h` and `s` with regular zeros; the differential of `h` is positive on the vectors that point into `B`. -/
structure IsIsolatingBlock (v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (h s : M → ℝ) : Prop where
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)
  /-- The function that defines the region is smooth. -/
  contMDiff_region : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h
  /-- The function that divides the boundary is smooth. -/
  contMDiff_division : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s
  /-- The region is compact. -/
  isCompact : IsCompact {x | 0 ≤ h x}
  /-- The boundary is a smooth hypersurface. -/
  regular_boundary : ∀ x, h x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x ≠ 0
  /-- The field enters the region where `s` is negative. -/
  enters : ∀ x, h x = 0 → s x < 0 → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x (v x)
  /-- The field leaves the region where `s` is positive. -/
  leaves : ∀ x, h x = 0 → 0 < s x → (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x (v x)) < 0
  /-- The field is tangent to the boundary where `s` vanishes. -/
  tangent : ∀ x, h x = 0 → s x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x (v x) = (0 : ℝ)
  /-- There the trajectories touch the region from outside. -/
  external : ∀ γ : ℝ → M, IsMIntegralCurveAt γ v 0 → h (γ 0) = 0 → s (γ 0) = 0 →
    ∀ᶠ t in 𝓝[≠] 0, h (γ t) < 0
  /-- The set of tangency is a smooth hypersurface of the boundary. -/
  regular_tangency : ∀ x, h x = 0 → s x = 0 → ∃ w : TangentSpace 𝓘(ℝ, E) x,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x w = (0 : ℝ) ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) s x w ≠ (0 : ℝ)

end Published3.Dynamics
