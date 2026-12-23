/-
The modified classical Yang–Baxter equation for an operator on a Lie algebra.
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The modified classical Yang–Baxter equation

A linear operator `R` on a Lie algebra solves the modified classical Yang–Baxter equation when
`[R x, R y] - R ([R x, y] + [x, R y]) = -α [x, y]` for a constant `α`. Together with skew-symmetry
for an invariant form this is the condition under which the Sklyanin bracket of `R` makes the Lie
group a Poisson–Lie group.

* `Published.Lie.IsModifiedYangBaxter B α R`: the operator `R` is skew-symmetric for `B` and solves
  the equation with constant `α`.

For `α = 1` and `R = 2 f - 1` the two conditions say that `f + f* = 1` and
`[f x, f y] = f ([f x, y] + [x, f y] - [x, y])`, where `f*` is the adjoint of `f` for `B`.
-/

namespace Published.Lie

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- A linear operator `R` on a Lie algebra is a skew-symmetric solution, for the bilinear form `B`,
of the modified classical Yang–Baxter equation with constant `α`.

See more: gsv-cluster-algebras-poisson p.19 -/
structure IsModifiedYangBaxter (B : LinearMap.BilinForm K L) (α : K) (R : L →ₗ[K] L) : Prop where
  /-- The operator is skew-symmetric for the form. -/
  skew : B.IsSkewAdjoint R
  /-- The modified classical Yang–Baxter equation. -/
  yangBaxter : ∀ x y : L, ⁅R x, R y⁆ - R (⁅R x, y⁆ + ⁅x, R y⁆) = -(α • ⁅x, y⁆)

end Published.Lie
