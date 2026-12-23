/-
The divided difference operators of permutations.
-/
import Canon.RingTheory.NilHecke.Polynomial

/-!
# The divided difference operators of permutations

The divided differences `∂_i f = (f - s_i f) / (x_i - x_{i+1})` of polynomials satisfy the relations
of the braid group, and `∂_i² = 0`. So every permutation `w` has an operator `∂_w`.

## Main definitions

* `Published3.permutationDividedDifference R w`: the operator `∂_w`.
-/

noncomputable section

open Equiv

namespace Published3

/-- The **divided difference operator `∂_w`** of a permutation `w` of `0, …, n`, on the polynomials
in `x_0, …, x_n`: the product `∂_{i_1} ⋯ ∂_{i_r}` along a reduced word `w = s_{i_1} ⋯ s_{i_r}` of
the operators `∂_i f = (f - s_i f) / (x_i - x_{i+1})`, where `s_i` exchanges `x_i` and `x_{i+1}`. It
does not depend on the reduced word. For the longest permutation of a block of neighbouring
variables, which reverses their order, its values are the polynomials that are symmetric in these
variables.

See more: khovanov-lauda-i p.11
See more: khovanov-lauda-i p.10
See more: khovanov-lauda-i p.11
Convention: variables are numbered from `0`; the coefficients are any commutative ring `R` without zero divisors, in the source `ℤ`. -/
def permutationDividedDifference (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    (w : Perm (Fin (n + 1))) : Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  MvPolynomial.divDiffOfPerm R w

end Published3

end
