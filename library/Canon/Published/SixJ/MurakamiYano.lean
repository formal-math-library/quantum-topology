import Canon.Geometry.Tetrahedron
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The saddle point equation of Murakami and Yano

The formula of Murakami and Yano gives the volume of a hyperbolic or spherical tetrahedron as a
value of a sum of eight dilogarithms at a saddle point. With `A₀, …, A₅` the exponentials
`exp (√-1 α)` of the dihedral angles, the saddle points are the solutions other than `0` of

`(1 - z) (1 - A₀A₁A₃A₄ z) (1 - A₀A₂A₃A₅ z) (1 - A₁A₂A₄A₅ z)
  = (1 + A₀A₁A₂ z) (1 + A₀A₄A₅ z) (1 + A₃A₁A₅ z) (1 + A₃A₄A₂ z)`.

Both sides have the same constant and the same leading term, so that a quadratic equation remains.

## Main definitions

* `Published.SixJ.murakamiYanoPolynomial A`: the quadratic polynomial.
* `Published.SixJ.murakamiYanoRoot ε α`: its two roots for the dihedral angles `α`.
-/

noncomputable section

namespace Published.SixJ

open Polynomial Tetrahedron

/-- The *quadratic polynomial of Murakami and Yano* in `z`, with coefficients in the six numbers
`A₀, …, A₅` on the edges of a tetrahedron: the difference
`(1 + A₀A₁A₂ z) (1 + A₀A₄A₅ z) (1 + A₃A₁A₅ z) (1 + A₃A₄A₂ z)
  - (1 - z) (1 - A₀A₁A₃A₄ z) (1 - A₀A₂A₃A₅ z) (1 - A₁A₂A₄A₅ z)` divided by `z`. Its roots are the
critical points of the function `U` in the formula for the volume of a tetrahedron with the dihedral
angles `α`, where `A = exp (√-1 α)`.

See more: costantino-6j-hyperbolic-volume p.5
See more: standard notion (J. Murakami and M. Yano, On the volume of a hyperbolic and spherical tetrahedron)
Convention: the edges `i` and `i + 3` are opposite and the edges `0`, `1`, `2` have a common vertex; the last product of three, printed `A₀A₄A₂` on the page, is `A₃A₄A₂`, as in the function `Δ(T)` there. -/
def murakamiYanoPolynomial {R : Type*} [CommRing R] (A : Fin 6 → R) : R[X] :=
  divX ((1 + C (A 0 * A 1 * A 2) * X) * (1 + C (A 0 * A 4 * A 5) * X) *
      (1 + C (A 3 * A 1 * A 5) * X) * (1 + C (A 3 * A 4 * A 2) * X) -
    (1 - X) * (1 - C (A 0 * A 1 * A 3 * A 4) * X) * (1 - C (A 0 * A 2 * A 3 * A 5) * X) *
      (1 - C (A 1 * A 2 * A 4 * A 5) * X))

/-- The *saddle points of Murakami and Yano* `z₊` (`ε = 1`) and `z₋` (`ε = -1`) of a tetrahedron
with the dihedral angles `α`:
`-2 (sin α₀ sin α₃ + sin α₁ sin α₄ + sin α₂ sin α₅ ± √(det G))` divided by
`A₀A₃ + A₁A₄ + A₂A₅ + A₀A₁A₅ + A₀A₂A₄ + A₁A₂A₃ + A₃A₄A₅ + A₀A₁A₂A₃A₄A₅`, where `A = exp (√-1 α)` and
`G` is the Gram matrix of the faces, with the entries `-cos α`.

See more: standard notion (J. Murakami and M. Yano, On the volume of a hyperbolic and spherical tetrahedron)
Convention: the edges `i` and `i + 3` are opposite, the edges `0`, `1`, `2` have a common vertex; for a hyperbolic tetrahedron, where `det G < 0`, the root `√(det G)` is `√-1` times a positive number. For six numbers that are no dihedral angles the formula is kept, with value `0` if the denominator vanishes. -/
def murakamiYanoRoot (ε : ℤˣ) (α : Fin 6 → ℝ) : ℂ :=
  let A := fun e => Complex.exp (α e * Complex.I)
  (-2) * (Real.sin (α 0) * Real.sin (α 3) + Real.sin (α 1) * Real.sin (α 4) +
      Real.sin (α 2) * Real.sin (α 5) +
      ε * ((edgeGram fun e => Real.pi - α e).det : ℂ) ^ (1 / 2 : ℂ)) /
    (A 0 * A 3 + A 1 * A 4 + A 2 * A 5 + A 0 * A 1 * A 5 + A 0 * A 2 * A 4 + A 1 * A 2 * A 3 +
      A 3 * A 4 * A 5 + ∏ e, A e)

end Published.SixJ
