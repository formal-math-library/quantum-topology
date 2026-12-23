/-
The numbers that count irreducible characters of Dehn fillings of the figure-eight knot and of
the torus knots T(2,2n+1).
-/
import Canon.Skein.TorusKnotFilling
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card

/-!
# The numbers `d_K(p/q)`

For coprime integers `p`, `q` and `K` the figure-eight knot or a torus knot `T(2,2n+1)`, Detcherry,
Kalfagianni and Sikora write the dimension of the skein module of the filling `E_K(p/q)`, and its
number of characters, as `d_K(p/q) + 1 + ⌊|p|/2⌋`.

## Main definitions

* `Skein.figureEightFillingCount p q`: the number `d(p/q)` of the figure-eight knot.
* `Skein.torusKnotFillingCount n p q`: the number `d(p/q)` of the torus knot `T(2,2n+1)`, `n` any
  integer.
-/

namespace Skein

/-- The number `d(p/q) = (|4q + p| + |4q - p|)/2 - δ` of the figure-eight knot, where `δ` is `1`
for odd `p` and `0` for even `p`, as a rational number.

See more: detcherry-kalfagianni-sikora-small-manifolds p.4
Convention: the formula is kept for pairs `(p, q)` that are not coprime. -/
def figureEightFillingCount (p q : ℤ) : ℚ :=
  (|4 * (q : ℚ) + p| + |4 * (q : ℚ) - p|) / 2 - if Odd p then 1 else 0

/-- The number `d(p/q) = τ_{n,p,q} · |Zₙ|` of the torus knot `T(2,2n+1)`, for any integer `n`:
`Zₙ` is the set of the complex numbers `ζ ≠ -1` in the upper half plane with `ζ ^ (2n+1) = -1`.
The two factors count the traces of the meridian and the values `ζ` at the irreducible characters
of the filling.  The set has `n` elements for `n ≥ 0` and `-1 - n` for `n < 0`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.4 ; detcherry-kalfagianni-sikora-small-manifolds p.36 ; detcherry-kalfagianni-sikora-small-manifolds p.35
Convention: `|Zₙ|` is printed as `n`, its value for `n ≥ 0`; the set itself is taken for every integer `n`. -/
noncomputable def torusKnotFillingCount (n p q : ℤ) : ℚ :=
  torusKnotFillingTau n p q * ({ζ : ℂ | ζ ^ (2 * n + 1) = -1 ∧ ζ ≠ -1 ∧ 0 < ζ.im}.ncard : ℚ)

end Skein
