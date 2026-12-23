/-
The standard solution of the Ricci flow.
-/
import Canon.Published3.RicciFlow.Neck
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.RicciFlow

/-!
# The standard solution

A surgery on a Ricci flow replaces one half of a neck by a cap. After it the flow near the new cap
looks like a Ricci flow on `ℝ³` that starts from a capped half-cylinder.

* `Published3.RicciFlow.shrinkingCylinder t`: the shrinking round cylinder at the time `t`.
* `Published3.RicciFlow.IsStandardInitialMetric g`: the Riemannian metric `g` on `ℝⁿ` is a capped
  half-cylinder.
* `Published3.RicciFlow.HasBoundedCurvature g I`: the curvature of a family of metrics is bounded on
  compact intervals of time.
* `Published3.RicciFlow.IsStandardSolution g T`: the family `g` of metrics on `ℝⁿ` is a standard
  solution up to the time `T`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian (IsRicciFlowOn curvatureNorm sectionalCurvature)

/-- The metric at the time `t` of the **shrinking round cylinder**: the Ricci flow
`ds² + 2 (1 - t) g_{S²}` on `ℝ × S²`, with `g_{S²}` the metric of the unit sphere, in the
coordinates of `Published3.RicciFlow.roundCylinder`, in which `ds² = 2 |y|⁻⁴ ⟨y, dy⟩²`. It starts
from the round cylinder and ends at the time `1`.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 1)
Convention: the time is normalised so that the scalar curvature is 1/(1 − t); the formula gives a metric for t < 1 and away from the origin. -/
noncomputable def shrinkingCylinder (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (1 - t) • roundCylinder y + t • (2 / ‖y‖ ^ 4) • (innerSL ℝ y).smulRight (innerSL ℝ y)

variable {n : ℕ}

/-- The Riemannian metric `g` on `ℝⁿ` is a **standard initial metric**, or capped half-cylinder: it
is invariant under the linear isometries of `ℝⁿ`, its sectional curvature is nowhere negative, and
far from the origin it is the round cylinder.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 2)
Convention: the end is the round cylinder in the given coordinates of ℝⁿ, and not only up to an isometry. The shape of the tip is free, as in the source; Morgan and Tian also ask for constant sectional curvature 1/4 near it. -/
structure IsStandardInitialMetric
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)) : Prop where
  /-- The metric is invariant under the linear isometries. -/
  inner_map (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : g.inner (A x) (A u) (A v) = g.inner x u v
  /-- The sectional curvature is nowhere negative. -/
  sectionalCurvature_nonneg (x u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sectionalCurvature g.inner x u v
  /-- Far from the origin the metric is the round cylinder. -/
  exists_inner_eq : ∃ ρ : ℝ, ∀ x, ρ ≤ ‖x‖ → g.inner x = roundCylinder x

/-- The family `g` of Riemannian metrics on the manifold `M` has **bounded curvature on compact
intervals of time**: for every compact set `J` of times in `I` the norms of the curvature tensors of
the metrics `g t` with `t ∈ J` have a common bound on `M`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 12)
Convention: the bound may depend on J, so the curvature can become infinite at an end of I that does not belong to it. -/
def HasBoundedCurvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (I : Set ℝ) : Prop :=
  ∀ J ⊆ I, IsCompact J → ∃ C : ℝ, ∀ t ∈ J, ∀ x, curvatureNorm (g t) x ≤ C

/-- The family `g` of Riemannian metrics on `ℝⁿ` is a **standard solution** up to the time `T`: a
Ricci flow at the times `0 ≤ t < T` that starts from a standard initial metric, with bounded
curvature on compact intervals of time.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 2)
Convention: T need not be maximal, and the initial metric is any standard one, while the source chooses one of them. -/
structure IsStandardSolution
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)) (T : ℝ) : Prop where
  /-- The metrics are a Ricci flow. -/
  isRicciFlowOn : IsRicciFlowOn g (Set.Ico 0 T)
  /-- The flow starts from a capped half-cylinder. -/
  isStandardInitialMetric : IsStandardInitialMetric (g 0)
  /-- The curvature is bounded on compact intervals of time. -/
  hasBoundedCurvature : HasBoundedCurvature g (Set.Ico 0 T)

end Published3.RicciFlow
