/-
Stable and unstable manifolds of the zeros of a vector field.
-/
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Stable and unstable manifolds

The trajectories of a vector field `X` on a manifold that tend to a point `p` as time goes to `+∞`
fill the stable manifold of `p`, those that tend to `p` as time goes to `-∞` its unstable manifold.

## Main definitions

* `Published2.Morse.stableManifold X p`: the stable manifold `W^s(p)`;
* `Published2.Morse.unstableManifold X p`: the unstable manifold `W^u(p)`.
-/

open Filter Set
open scoped Manifold Topology

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **stable manifold** `W^s(p)` of a zero `p` of the vector field `X`: the set of the points
`x` whose trajectory, the integral curve of `X` that starts at `x`, runs for all positive times and
tends to `p` as time goes to `+∞`.

See more: jtz-naturality-mapping-class p.30 ; jtz-naturality-mapping-class p.29
Convention: `X` is meant to be `C¹` on a Hausdorff manifold, so that every point has one trajectory; for other fields one of the trajectories of `x` has to tend to `p`. `p` may be any point. The names are those of p.29; p.30 exchanges `W^s` and `W^u`. -/
def stableManifold (X : ∀ x : M, TangentSpace I x) (p : M) : Set M :=
  {x | ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ici 0) ∧ Tendsto γ atTop (𝓝 p)}

/-- The **unstable manifold** `W^u(p)` of a zero `p` of the vector field `X`: the set of the points
`x` whose trajectory, the integral curve of `X` through `x`, runs for all negative times and tends
to `p` as time goes to `-∞`.

See more: jtz-naturality-mapping-class p.30 ; jtz-naturality-mapping-class p.29
Convention: `X` is meant to be `C¹` on a Hausdorff manifold, so that every point has one trajectory; for other fields one of the trajectories of `x` has to tend to `p`. `p` may be any point. The names are those of p.29; p.30 exchanges `W^s` and `W^u`. -/
def unstableManifold (X : ∀ x : M, TangentSpace I x) (p : M) : Set M :=
  {x | ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Iic 0) ∧ Tendsto γ atBot (𝓝 p)}

end Published2.Morse
