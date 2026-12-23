import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic

/-!
# Stabilisation of a function

A function of some variables becomes a function of more variables when a non-degenerate quadratic
form in the new variables is added to it. This does not change the type of its singularities: the
new function is as degenerate at a critical point as the old one. Functions that agree after such an
addition and a change of coordinates are called stably equivalent.

## Main definitions

* `Published2.Stabilisation.stabilise ε g`: the function `g x + ∑ ± y i ^ 2`.
-/

namespace Published2.Stabilisation

/-- The **stabilisation** of a real function `g` on a set `E` by a non-degenerate quadratic form in
diagonal form: the function `g x + ∑ ε i * y i ^ 2` of a point `x` of `E` and of new variables
`y i`, with signs `ε i`.

Original citation: Arnold, Gusein-Zade, Varchenko, Singularities of Differentiable Maps I.
See more: Pushkar, Chekanov-type theorem for spherized cotangent bundles, arXiv:1602.08743, §1.5 -/
def stabilise {E ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (g : E → ℝ) (x : E × (ι → ℝ)) : ℝ :=
  g x.1 + ∑ i, (ε i : ℤ) * x.2 i ^ 2

end Published2.Stabilisation
