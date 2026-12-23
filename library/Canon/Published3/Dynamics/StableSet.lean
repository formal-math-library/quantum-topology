/-
Stable and unstable sets of a vector field, connecting trajectories and multi-trajectories.
-/
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Stable and unstable sets of a vector field

The stable set of a zero `p` of a vector field consists of the points whose trajectory tends to `p`
in the future, the unstable set of those whose trajectory comes from `p`.  Both are taken here in a
region `U` of the manifold, which the trajectory has to stay in.  Where the unstable set of one
zero meets the stable set of another, the trajectories run from the first to the second.

## Main definitions

* `Published3.Dynamics.stableSet v U p`, `Published3.Dynamics.unstableSet v U p`: the stable and the
  unstable set of `p` in the region `U`.
* `Published3.Dynamics.connectingSet v U p q`: the points on the trajectories from `p` to `q`.
* `Published3.Dynamics.IsMultiTrajectory v U p q X`: trajectories that join the points of one family
  to those of another, each point being used once.
-/

open Filter Set
open scoped Manifold Topology

namespace Published3.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **stable set** (the *stable manifold*, if `p` is hyperbolic) of the point `p` for the vector
field `v` in the region `U` of the manifold `M`: the points whose trajectory under `v` exists and
stays in `U` at all times `t ≥ 0` and tends to `p` as `t → ∞`.  For `U = univ` it is the stable set
in `M`.

See more: nadler-zaslow-constructible-fukaya p.19
Convention: `v` is any vector field and `p` any point of the manifold; the source has the gradient of a Morse function on an open set `U` and a critical point `p` in `U`. -/
def stableSet (v : ∀ x : M, TangentSpace I x) (U : Set M) (p : M) : Set M :=
  {x | ∃ γ : ℝ → M, IsMIntegralCurveOn γ v (Ici 0) ∧ γ 0 = x ∧ (∀ t ≥ 0, γ t ∈ U) ∧
    Tendsto γ atTop (𝓝 p)}

/-- The **unstable set** (the *unstable manifold*, if `p` is hyperbolic) of the point `p` for the
vector field `v` in the region `U` of the manifold `M`: the points whose trajectory under `v` exists
and stays in `U` at all times `t ≤ 0` and tends to `p` as `t → -∞`.  For `U = univ` it is the
unstable set in `M`.

See more: nadler-zaslow-constructible-fukaya p.19
Convention: `v` is any vector field and `p` any point of the manifold; the source has the gradient of a Morse function on an open set `U` and a critical point `p` in `U`. -/
def unstableSet (v : ∀ x : M, TangentSpace I x) (U : Set M) (p : M) : Set M :=
  {x | ∃ γ : ℝ → M, IsMIntegralCurveOn γ v (Iic 0) ∧ γ 0 = x ∧ (∀ t ≤ 0, γ t ∈ U) ∧
    Tendsto γ atBot (𝓝 p)}

/-- The set `W(p, q)` of the points on the trajectories of the vector field `v` that run from `p` to
`q` in the region `U`: the intersection of the unstable set of `p` and the stable set of `q`.

See more: jtz-naturality-mapping-class p.38 -/
def connectingSet (v : ∀ x : M, TangentSpace I x) (U : Set M) (p q : M) : Set M :=
  unstableSet v U p ∩ stableSet v U q

/-- The set `X` is a **multi-trajectory** of the vector field `v` in the region `U` from the points
`p i` to the points `q j`: it is the union of trajectories in `U`, one for each `i`, that run from
`p i` to `q (σ i)`, where `σ` is a bijection of the two index sets.  For the gradient of a Morse
function compatible with a Heegaard diagram, with the critical points `p i` of index one and `q j`
of index two, these correspond to the generators of the Floer complex.

See more: juhasz-holomorphic-discs-sutured p.15 ; ozsvath-szabo-holomorphic-disks p.16
Convention: a multi-trajectory is given by the set of its points; the families `p` and `q` list the critical points of index one and of index two, on which nothing is asked here. -/
def IsMultiTrajectory {ι κ : Type*} (v : ∀ x : M, TangentSpace I x) (U : Set M) (p : ι → M)
    (q : κ → M) (X : Set M) : Prop :=
  ∃ (σ : ι ≃ κ) (c : ι → ℝ → M), X = ⋃ i, range (c i) ∧ ∀ i, IsMIntegralCurve (c i) v ∧
    (∀ t, c i t ∈ U) ∧ Tendsto (c i) atBot (𝓝 (p i)) ∧ Tendsto (c i) atTop (𝓝 (q (σ i)))

end Published3.Dynamics
