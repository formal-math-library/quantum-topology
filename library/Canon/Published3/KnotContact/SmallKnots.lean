/-
The augmentation polynomials of the unknot, the trefoil and the figure-eight knot.
-/
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Augmentation polynomials of small knots

The polynomials that cut out the augmentation varieties of three knots, over any commutative ring.

## Main definitions

* `Published3.unknotAugmentation R`, `Published3.trefoilAugmentation R`: the polynomials of the
  unknot and of the right-handed trefoil in the homogeneous coordinates `λ`, `μ`, `U`, `V`.
* `Published3.figureEightAugmentation R`: the polynomial of the figure-eight knot at `U = 1`, in
  `λ`, `μ` and `V`.
-/

noncomputable section

namespace Published3

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- The augmentation polynomial `U - λ - μ + λ μ V` of the unknot. The variables `λ`, `μ`, `U`, `V`
have the numbers `0`, `1`, `2`, `3`.

See more: aenv-topological-strings-d p.14
See more: aenv-topological-strings-d p.29
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: in Ng's homogeneous coordinates `λ`, `μ`, `U`, `V` of weights `1`, `1`, `1`, `-1`; at `V = 1` it is the polynomial `Q - λ - μ + λ μ` of Aganagic, Ekholm, Ng and Vafa, with `U` for `Q`. -/
def unknotAugmentation : MvPolynomial (Fin 4) R :=
  X 2 - X 0 - X 1 + X 0 * X 1 * X 3

/-- The augmentation polynomial of the right-handed trefoil. The variables `λ`, `μ`, `U`, `V` have
the numbers `0`, `1`, `2`, `3`.

See more: aenv-topological-strings-d p.36
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: in Ng's homogeneous coordinates `λ`, `μ`, `U`, `V` of weights `1`, `1`, `1`, `-1`; at `V = 1` it is the polynomial of Aganagic, Ekholm, Ng and Vafa, with `U` for `Q` and with their sign. -/
def trefoilAugmentation : MvPolynomial (Fin 4) R :=
  let l := X 0
  let m := X 1
  let U := X 2
  let V := X 3
  U ^ 3 - U ^ 3 * V * l - U ^ 2 * m + U ^ 2 * V * l * m - 2 * U * V * l * m ^ 2 +
    2 * U ^ 2 * V ^ 2 * l * m ^ 2 + U * V ^ 2 * l * m ^ 3 - V ^ 2 * l ^ 2 * m ^ 3 -
    U * V ^ 3 * l * m ^ 4 + V ^ 3 * l ^ 2 * m ^ 4

/-- The augmentation polynomial of the figure-eight knot at `U = 1`. The variables `λ`, `μ`, `V`
have the numbers `0`, `1`, `2`.

See more: aganagic-vafa-large-n-duality p.14
See more: aganagic-vafa-large-n-duality p.15
See more: aenv-topological-strings-d p.29
Convention: `λ ^ 3 V ^ 2` times the polynomial `F(α, β, Q)` of Aganagic and Vafa at `α = 1 / (λ V)`, `β = μ` and `Q = V`: these are the coordinates of knot contact homology at `U = 1`. -/
def figureEightAugmentation : MvPolynomial (Fin 3) R :=
  let l := X 0
  let m := X 1
  let V := X 2
  V ^ 2 * (m ^ 2 - V * m ^ 3) * l ^ 3 +
    V * (-1 + 2 * m - 2 * V ^ 2 * m ^ 4 + V ^ 2 * m ^ 5) * l ^ 2 +
    (1 - 2 * V * m + 2 * V ^ 2 * m ^ 4 - V ^ 3 * m ^ 5) * l + V * (-m ^ 2 + m ^ 3)

end Published3
