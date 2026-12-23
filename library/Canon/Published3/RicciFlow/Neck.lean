/-
Necks of Riemannian three-manifolds.
-/
import Canon.Published3.Riemannian.PullbackMetric
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Necks

The round cylinder is the product of a line and a round two-sphere of scalar curvature one, that
is of radius `√2`. Logarithmic polar coordinates identify it with `ℝ³` without the origin, where
its metric is `2 |y|⁻² |dy|²` and its translations are the homotheties. An `ε`-neck is a piece of a
Riemannian three-manifold that is, up to scale, `ε`-close to a long piece of the round cylinder.

* `Published3.RicciFlow.roundCylinder`: the metric of the round cylinder.
* `Published3.RicciFlow.standardNeck ε`: the piece of the round cylinder of length `2/ε`.
* `Published3.RicciFlow.IsNeck g ε Q φ`: the map `φ` parametrises an `ε`-neck of the metric `g`, at
  the curvature scale `Q`.
* `Published3.RicciFlow.IsNeckCentre g ε x`: the point `x` is the centre of an `ε`-neck.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

/-- The metric of the **round cylinder** `ℝ × S`, in the coordinates in which it is the Euclidean
space `E` without the origin: at the point `y` it is `2 |y|⁻²` times the inner product. Here `S` is
the sphere of radius `√2`, and `(s, θ)`, with `θ` in the unit sphere, has the coordinate
`e^{s/√2} θ`. For `E = ℝ³` the factor `S` is a two-sphere and the scalar curvature is one.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 1)
Convention: the radius of the sphere is √2, so that in dimension three the scalar curvature is 1; the value at the origin, which is no point of the cylinder, is 0. -/
noncomputable def roundCylinder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (2 / ‖y‖ ^ 2) • innerSL ℝ

/-- The **standard `ε`-neck**: the piece `(-1/ε, 1/ε) × S²` of the round cylinder `ℝ × S²`. In the
coordinates of `Published3.RicciFlow.roundCylinder` it consists of the points `e^{s/√2} θ` with
`|s| < 1/ε`, where `θ` lies in the unit sphere.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 1)
Convention: for ε ≤ 0 the set is empty. -/
def standardNeck (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y ≠ 0 ∧ √2 * |Real.log ‖y‖| < 1 / ε}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `φ` parametrises an **`ε`-neck** of the Riemannian metric `g` on the three-manifold
`M`, at the curvature scale `Q`: it embeds the standard `ε`-neck smoothly in `M`, and there the
metric `Q φ^*g` is `ε`-close to the round cylinder `g₀` together with its derivatives of order
`k ≤ 1/ε`, which means `|y|^{k+2} ‖Dᵏ(Q φ^*g - g₀)(y)‖ ≤ ε`. For `ε < 2` this makes `φ` an
immersion, so a diffeomorphism onto an open set.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Definition 2.16)
See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 1)
Convention: orders up to 1/ε as in Morgan and Tian, where Perelman takes one more; the scale is free, theirs is the scalar curvature at the centre; sources leave the norm open, here the operator norm in the coordinates of the cylinder, times a power of |y| that makes it invariant under translations. -/
structure IsNeck
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (ε Q : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The quality of the neck is positive. -/
  quality_pos : 0 < ε
  /-- The curvature scale is positive. -/
  scale_pos : 0 < Q
  /-- The parametrisation is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (standardNeck ε)
  /-- The parametrisation is injective. -/
  injOn : Set.InjOn φ (standardNeck ε)
  /-- The rescaled metric is close to the round cylinder. -/
  close : ∀ y ∈ standardNeck ε, ∀ k : ℕ, k ≤ 1 / ε →
    ‖y‖ ^ (k + 2) *
      ‖iteratedFDeriv ℝ k (fun z => Q • Riemannian.pullbackMetric g φ z - roundCylinder z) y‖ ≤ ε

/-- The point `x` is the **centre of an `ε`-neck** of the metric `g`: it lies on the middle sphere
`|y| = 1` of an `ε`-neck of `g`, at some curvature scale.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 1)
Convention: the curvature scale is free; on a neck of good quality the scalar curvature is close to it, so requiring it to be the scalar curvature at x changes ε slightly. -/
def IsNeckCentre
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (ε : ℝ) (x : M) : Prop :=
  ∃ (Q : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M), IsNeck g ε Q φ ∧ ∃ y, ‖y‖ = 1 ∧ φ y = x

end Published3.RicciFlow
