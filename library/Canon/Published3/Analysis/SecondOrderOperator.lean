/-
Linear differential operators of second order.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Second-order differential operators

A linear differential operator of second order on a real vector space `E` sends a function `u` to
`∑ aᵢⱼ Xᵢ (Xⱼ u) + ∑ bᵢ Xᵢ u + c u`, for vector fields `Xᵢ` such as the coordinate fields `∂ᵢ` of
`ℝⁿ` and coefficients `aᵢⱼ`, `bᵢ` and `c`, which are functions on `E`.

## Main definitions

* `Published3.secondOrderOperator X a b c`: this operator.
-/

namespace Published3

/-- The linear second-order differential operator with the coefficients `a`, `b` and `c` along the
vector fields `Xᵢ` of a real vector space `E`. Its value on the function `u` at the point `x` is
`∑ aᵢⱼ(x) (Xᵢ Xⱼ u)(x) + ∑ bᵢ(x) (Xᵢ u)(x) + c(x) u(x)`, where `Xᵢ u` is the derivative of `u` along
`Xᵢ`. For the coordinate fields of `ℝⁿ` it is `∑ aᵢⱼ ∂ᵢ ∂ⱼ u + ∑ bᵢ ∂ᵢ u + c u`.

Original citation: Gilbarg, Trudinger, Elliptic Partial Differential Equations of Second Order.
See more: standard notion (Schnell, Complex Manifolds)
Convention: the coefficients are arbitrary functions, and the matrix `a` need not be symmetric; the values are meant for functions `u` of class `C²` and differentiable vector fields, and derivatives that do not exist count as 0. -/
noncomputable def secondOrderOperator {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] (X : ι → E → E) (a : E → Matrix ι ι ℝ)
    (b : E → ι → ℝ) (c : E → ℝ) (u : E → F) (x : E) : F :=
  ∑ i, ∑ j, a x i j • fderiv ℝ (fun y => fderiv ℝ u y (X j y)) x (X i x) +
    ∑ i, b x i • fderiv ℝ u x (X i x) + c x • u x

end Published3
