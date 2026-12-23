import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The factor of automorphy from the lower half-plane

The Eichler integral of a theta series of half-integral weight continues from the upper half-plane
across the rational numbers to a function on the lower half-plane. It is nearly modular, with a
factor `(cz + d) ^ (-w)` whose weight `w` is no integer, so that a branch of the power is needed. It
is the principal one on the lower half-plane, continued to the real numbers.

## Main definition

* `Published3.lowerAutomorphyFactor w γ z`: the power `(cz + d) ^ (-w)`, for `γ = (a b; c d)`.
-/

noncomputable section

namespace Published3

open Complex
open scoped Real MatrixGroups

/-- The **factor of automorphy** `(cz + d) ^ (-w)` of weight `w` of a matrix `γ = (a b; c d)` at a
point `z` of the closed lower half-plane: on the open lower half-plane it is the principal power,
and at a real number `z` with `cz + d ≠ 0` it is the limit of the principal power from below.

The formula for `c ≠ 0` turns `cz + d` by a quarter so that the branch cut becomes the vertical ray
above the pole `-d / c`, and the power is holomorphic off that ray.

Convention: any real weight, where the sources have `1 / 2` and `3 / 2`; for `c = 0` the constant `d ^ (-w)` is the principal power.

See more: hikami-kirillov-torus-knot-minimal p.4 -/
def lowerAutomorphyFactor (w : ℝ) (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  exp ((γ 1 0).sign * π * I * w / 2) *
    (if γ 1 0 = 0 then (γ 1 1 : ℂ) else (γ 1 0).sign * I * (γ 1 0 * z + γ 1 1)) ^ (-w : ℂ)

end Published3
