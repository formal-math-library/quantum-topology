/-
The covering formed by the values of an algebraic function.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card

/-!
# The covering of an algebraic function

A family of complex polynomials `p b` of degree `n`, with a parameter `b`, defines an `n`-valued
function `w` of `b` by the equation `p b (w) = 0`.  Away from the singular set, where there are
fewer than `n` solutions, the pairs of a parameter and a solution form a covering with `n` sheets.

## Main definitions

* `Published3.AlgebraicFunction.singularSet p n`: the parameters without `n` distinct solutions.
* `Published3.AlgebraicFunction.rootCovering p n`: the projection to the other parameters of the
  set of pairs of a parameter and a solution.

That the projection is a covering map when the coefficients depend continuously on the parameter
is proved in `Canon/Lemmas/Links3/Covering/PolynomialRoots.lean`.
-/

open Polynomial

namespace Published3
namespace AlgebraicFunction

variable {B : Type*}

/-- The **singular set** of the `n`-valued algebraic function `w` of `b` that is given by the
equation `p b (w) = 0`: the parameters `b` for which there are not `n` distinct solutions.

See more: rudolph-algebraic-functions-closed p.2
Convention: the parameter runs over any set `B`, in the source over the complex numbers, and the polynomials are any family; poles, where the degree falls below `n`, belong to the singular set. -/
def singularSet (p : B → ℂ[X]) (n : ℕ) : Set B :=
  {b | {w : ℂ | (p b).eval w = 0}.encard ≠ n}

/-- The pairs `(b, w)` of a parameter `b` outside the singular set and a solution `w` of the
equation `p b (w) = 0`. -/
def rootSpace (p : B → ℂ[X]) (n : ℕ) : Set (B × ℂ) :=
  {x | x.1 ∉ singularSet p n ∧ (p x.1).eval x.2 = 0}

/-- The **root covering** of the `n`-valued algebraic function `w` of `b` that is given by the
equation `p b (w) = 0`: the projection `(b, w) ↦ b` of the set of the pairs with `p b (w) = 0` and
`b` outside the singular set onto the complement of the singular set.

See more: rudolph-algebraic-functions-closed p.2
Convention: the source projects the part over a simple closed curve that avoids the singular set; here it is the part over the whole complement of the singular set, and the parameter runs over any set `B`. -/
def rootCovering (p : B → ℂ[X]) (n : ℕ) (x : rootSpace p n) : ↥(singularSet p n)ᶜ :=
  ⟨x.1.1, x.2.1⟩

end AlgebraicFunction
end Published3
