/-
The number `τ_{n,p,q}` counting characters of Dehn fillings of the torus knots `T(2,2n+1)`.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The number `τ_{n,p,q}` of Detcherry, Kalfagianni and Sikora

For the closed 3-manifold `M` obtained by Dehn filling of slope `p/q` on the exterior of the torus
knot `T(2,2n+1)`, Detcherry, Kalfagianni and Sikora express the number of `SL₂(ℂ)`-characters of
`M`, and the dimension of its Kauffman bracket skein module over `ℚ(A)`, as
`τ_{n,p,q} · n + 1 + ⌊|p|/2⌋`.  This file defines the number `τ_{n,p,q}`.

## Main definitions

* `Skein.torusKnotFillingTau n p q`: the rational number `τ_{n,p,q}`.
-/

namespace Skein

/-- The number `τ_{n,p,q} = |p/2 - (2n+1)q| - δ/2` attached to integers `n`, `p`, `q`, where
`δ = 1` if `p` is odd and `δ = 0` if `p` is even.  It is defined as a rational number; its value
is the natural number `⌊|p - (4n+2)q| / 2⌋`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.35 -/
def torusKnotFillingTau (n p q : ℤ) : ℚ :=
  |(p : ℚ) / 2 - (2 * n + 1) * q| - if Odd p then 1 / 2 else 0

end Skein
