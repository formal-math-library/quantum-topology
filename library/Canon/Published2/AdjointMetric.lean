/-
The metric of the adjoint bundle over hyperbolic 3-space.
-/
import Canon.Published2.HermitianModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The metric of the adjoint bundle over hyperbolic 3-space

## Main definitions

* `Published2.AdjointMetric.adjointMetric`: the inner product on `sl(2, ℂ)` for every point of
  hyperbolic 3-space that is invariant under the action of `SL(2, ℂ)` on both.
-/

noncomputable section

namespace Published2.AdjointMetric

open HermitianModel Hyperbolic Matrix

/-- The metric of Matsushima and Murakami on the trivial bundle over hyperbolic 3-space with fibre
`sl(2, ℂ)`. At the point `(0, 1)` of the upper half-space the inner product of `v` and `w` is the
real part of `tr (v wᴴ)`, and `SL(2, ℂ)`, which acts on hyperbolic 3-space by isometries and on
`sl(2, ℂ)` by conjugation, preserves the metric.

See more: standard textbooks
Convention: written with the Hermitian matrix `g gᴴ` of the point `g (0, 1)`; the inner product is defined on all complex matrices of size two, the traceless ones among them. -/
def adjointMetric (p : UpperHalfSpace) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => ((toHermitian p)⁻¹ * v * toHermitian p * wᴴ).trace.re)
    (fun u v w => by simp [mul_add, add_mul]) (fun c v w => by simp)
    (fun u v w => by simp [mul_add]) (fun c v w => by simp)

end Published2.AdjointMetric

end
