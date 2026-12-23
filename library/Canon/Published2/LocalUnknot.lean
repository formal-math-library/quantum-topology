/-
The unknot in a ball of a three-manifold.
-/
import Canon.Knot.Standard
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The unknot in a ball of a three-manifold

A link in a three-manifold can be enlarged by an unknot in a ball that misses it. This file gives
that unknot: the image of the round circle under a parametrisation of the ball.

## Main definitions

* `Published2.LocalUnknot.unknotInBall φ hφ hi`: the unknot in the ball parametrised by `φ`.
-/

open scoped Manifold ContDiff

namespace Published2.LocalUnknot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The **unknot in a ball** of the three-manifold `M`. The ball is parametrised by an injective
local diffeomorphism `φ` of `ℝ³` into `M`, and the knot is the image of the unit circle of the plane
`z = 0`.

See more: kronheimer-mrowka-unknot-detector p.55 -/
noncomputable def unknotInBall [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (φ : EuclideanSpace ℝ (Fin 3) → M) (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hi : Function.Injective φ) : Knot.Link (𝓡 3) M 1 :=
  Knot.unknot.map φ hφ.contMDiff hi fun x =>
    hφ.mfderivToContinuousLinearEquiv_coe (by simp) x ▸
      (hφ.mfderivToContinuousLinearEquiv (by simp) x).injective

end Published2.LocalUnknot
