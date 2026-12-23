/-
The angular form of a manifold embedded into a Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Manifold.HodgeStar

/-!
# The angular form of an embedded manifold

The angular form of an oriented manifold embedded into a Euclidean space is a form on pairs of
points with the singularity of the solid angle on the diagonal: the singularity of a propagator.

## Main definitions

* `StatementNotions.angularForm e`: the angular form of an embedded manifold.
* `StatementNotions.symmetricAngularForm e`: its mean with its transpose, up to sign.
* `StatementNotions.pairPullback f g θ`: the pull-back of a form on pairs of points by two maps.
-/

open scoped Manifold ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

open BVBFV

variable {n N : ℕ} {P : PolarisedManifold n}

/-- The differential at `x` of a map to `ℝᴺ`. -/
def differentialAt (e : P.M → EuclideanSpace ℝ (Fin N)) (x : P.M) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x

/-- The tangent plane at `y` of the manifold immersed by `e`. -/
def tangentPlane (e : P.M → EuclideanSpace ℝ (Fin N)) (y : P.M) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.range (differentialAt e y).toLinearMap

/-- The volume form of the oriented tangent plane at `y`, on the tangential parts of vectors. -/
def tangentVolume (e : P.M → EuclideanSpace ℝ (Fin N)) (y : P.M) :
    EuclideanSpace ℝ (Fin N) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let A := differentialAt e y
  (chartSign P y / √(LinearMap.det (A.adjoint ∘L A).toLinearMap)) •
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.volumeFormL
      rfl).compContinuousLinearMap A.adjoint

/-- The **angular form** of a manifold embedded by `e`, a form of degree `d - 1` on pairs of
points: the solid angle form of `ℝᴺ` at `e x - e y + c`, evaluated on the normal directions at `y`
and integrated over the normal vectors `c` at `y`. -/
def angularForm (e : P.M → EuclideanSpace ℝ (Fin N)) : P.PairForm n := fun q =>
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let V := EuclideanSpace ℝ (Fin N)
  let u : V := e q.1 - e q.2
  let D : E →L[ℝ] V →L[ℝ] V :=
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V →L[ℝ] V) (fun y => (tangentPlane e y).starProjection) q.2
  (N * volume.real (Metric.ball (0 : V) 1))⁻¹ • ∫ c : (tangentPlane e q.2)ᗮ,
    (‖u + c‖ ^ N)⁻¹ • ((tangentVolume e q.2).curryLeft u).compContinuousLinearMap
      (differentialAt e q.1 ∘L ContinuousLinearMap.fst ℝ E E -
        (differentialAt e q.2 + D.flip c) ∘L ContinuousLinearMap.snd ℝ E E)

/-- The pull-back of a form on pairs of points by maps of the two points. -/
def pairPullback {Q : PolarisedManifold n} (f g : Q.M → P.M) (θ : P.PairForm n) : Q.PairForm n :=
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map f g) θ

/-- The mean of the angular form and `(-1) ^ d` times its transpose. -/
def symmetricAngularForm (e : P.M → EuclideanSpace ℝ (Fin N)) : P.PairForm n :=
  (2⁻¹ : ℝ) • (angularForm e + (-1 : ℝ) ^ (n + 1) • Manifold.pullback
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Prod.swap (angularForm e))

end StatementNotions
