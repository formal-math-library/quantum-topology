/-
The groups of the twist knots, their longitudes and their Riley polynomials.
-/
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Twist knots

A twist knot has two bridges, so its group has a presentation with two meridians `a` and `b` as
generators and one relation `wⁿ a = b wⁿ`, where `w = a b⁻¹ a⁻¹ b` and `n` is the number of full
twists: the unknot for `n = 0`, the figure-eight knot for `n = 1`, the trefoil for `n = -1`.

## Main definitions

* `Published3.TwistKnot.KnotGroup n`: the group.
* `Published3.TwistKnot.longitude n`: the longitude that commutes with the meridian `a`.
* `Published3.TwistKnot.rileyPolynomial n`: the polynomial of the non-abelian representations in
  `SL₂`.
-/

namespace Published3.TwistKnot

open FreeGroup

/-- The word `w = a b⁻¹ a⁻¹ b` in the letters `a = of 0` and `b = of 1`. -/
def word : FreeGroup (Fin 2) :=
  of 0 * (of 1)⁻¹ * (of 0)⁻¹ * of 1

/-- The word `b a⁻¹ b⁻¹ a`: the word `w` read from right to left. -/
def reversedWord : FreeGroup (Fin 2) :=
  of 1 * (of 0)⁻¹ * (of 1)⁻¹ * of 0

/-- The group of the **twist knot** with `n` full twists: it has two generators `a` and `b`, both
meridians of the knot, and the relation `wⁿ a = b wⁿ` with `w = a b⁻¹ a⁻¹ b`.

See more: standard notion (J. Hoste, P. D. Shanahan, A formula for the A-polynomial of twist knots)
Convention: `n = 1` is the figure-eight knot and `n = -1` the trefoil; the group does not see mirror images. -/
def KnotGroup (n : ℤ) : Type :=
  PresentedGroup {word ^ n * of 0 * (of 1 * word ^ n)⁻¹}

instance (n : ℤ) : Group (KnotGroup n) :=
  inferInstanceAs (Group (PresentedGroup _))

/-- The meridian `a`. -/
def a (n : ℤ) : KnotGroup n :=
  PresentedGroup.of 0

/-- The meridian `b`. -/
def b (n : ℤ) : KnotGroup n :=
  PresentedGroup.of 1

/-- The **longitude** of the twist knot with `n` full twists, `w̄ⁿ wⁿ` for the word
`w = a b⁻¹ a⁻¹ b` and the word `w̄ = b a⁻¹ b⁻¹ a`, which is `w` read from right to left. It commutes
with the meridian `a`.

See more: standard notion (J. Hoste, P. D. Shanahan, A formula for the A-polynomial of twist knots)
Convention: the longitude of the meridian `a`; its direction is not compared with that of the knot. -/
def longitude (n : ℤ) : KnotGroup n :=
  PresentedGroup.mk _ (reversedWord ^ n * word ^ n)

/-- The **Riley polynomial** of the twist knot with `n` full twists, at the elements `s` and `z` of
a commutative ring: `S_n(t) + (1 - s - z) S_{n-1}(t)` with `t = 2 + z (z + s - 2)` and the Chebyshev
polynomials `S_0 = 1`, `S_1 = X`, `S_{k+1} = X S_k - S_{k-1}`. It vanishes at `s = μ² + μ⁻²` and
`z = τ` exactly when the matrices with the rows `(μ, 1)`, `(0, μ⁻¹)` and `(μ, 0)`, `(τ, μ⁻¹)`
represent the meridians `a` and `b`. The polynomial itself is its value at the two variables.

Original citation: Riley, Nonabelian representations of 2-bridge knot groups.
See more: standard notion (Tran, Volumes of double twist knot cone-manifolds, arXiv:1512.08165, Theorem 2, case
m = 1 (after Riley, 1984); J. Hoste, P. D. Shanahan, A formula for the A-polynomial of twist
knots) -/
noncomputable def rileyPolynomial {R : Type*} [CommRing R] (n : ℤ) (s z : R) : R :=
  (Polynomial.Chebyshev.S R n).eval (2 + z * (z + s - 2)) +
    (1 - s - z) * (Polynomial.Chebyshev.S R (n - 1)).eval (2 + z * (z + s - 2))

end Published3.TwistKnot
