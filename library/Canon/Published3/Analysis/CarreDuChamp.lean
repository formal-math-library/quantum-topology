/-
The carré du champ of an operator on functions.
-/
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Real.Basic

/-!
# The carré du champ

Let `L` be a linear operator on functions, such as a differential operator of second order. Its
carré du champ is a bilinear expression in two functions that vanishes if `L` is of first order.

## Main definitions

* `Published3.carreDuChamp L f g`: the carré du champ `Γ(f, g)` of the operator `L`.
-/

namespace Published3

/-- The carré du champ of the operator `L` on the functions `f` and `g`,
`Γ(f, g) = ½ (L (f g) - f L g - g L f + f g L 1)`. The operators for which it is usually defined
kill the constant functions, and then the last term is zero; with this term the value does not
change when the multiplication by a function is added to `L`. For a second-order operator with the
symmetric leading coefficients `aᵢⱼ` it is `∑ aᵢⱼ ∂ᵢf ∂ⱼg`.

See more: standard notion (D. Bakry, I. Gentil and M. Ledoux, Analysis and Geometry of Markov Diffusion Operators, Section 1.4)
Convention: the operator acts on all functions, and linearity is not asked; it need not kill the constants. -/
noncomputable def carreDuChamp {X : Type*} (L : (X → ℝ) → X → ℝ) (f g : X → ℝ) (x : X) : ℝ :=
  (L (f * g) x - f x * L g x - g x * L f x + f x * g x * L 1 x) / 2

end Published3
