/-
The element `(p, q)_T` of the skein algebra of the torus, case by case.
-/
import Canon.Skein.TorusThreaded

/-!
# The Chebyshev-threaded `(p, q)`-curve of the torus

* `Skein.torusThreadedCurve R A p q`: the element `(p, q)_T` of the Kauffman bracket skein algebra
  of the thickened torus, given by the three cases of its definition: a curve for a coprime pair,
  twice the unit for `(0, 0)`, and a Chebyshev polynomial of a curve for every other pair.

`Sanity.lean` proves that it is `Skein.torusThreaded R A (p, q)`, where one formula serves the
three cases.
-/

noncomputable section

namespace Skein

/-- The element `(p, q)_T` of the Kauffman bracket skein algebra of the thickened torus
`Circle × Circle × ℝ`, over the commutative ring `R` at the unit `A`, for integers `p`
and `q`, the coordinate of the first circle factor (the longitude) first.

1. If `p` and `q` are coprime, it is the class of the `(p, q)`-curve `Skein.torusCurve p q` of the
   torus, the curve that winds `p` times along the first factor and `q` times along the second,
   placed in a level torus with the vertical framing.
2. If `(p, q) = (0, 0)`, it is `2`, twice the class of the empty link, the unit of the algebra.
3. For every other pair, with `d` the greatest common divisor of `p` and `q`, it is the value
   `T_d(c)` at the class `c` of the `(p / d, q / d)`-curve of the polynomial `T_d`, where
   `T_0 = 2`, `T_1 = z` and `T_n = z T_{n - 1} - T_{n - 2}` (Mathlib's
   `Polynomial.Chebyshev.C`), computed with the product of the skein algebra.

See more: frohman-gelca-torus p.5
See more: frohman-gelca-torus p.4
See more: frohman-gelca-torus p.5
See more: frohman-gelca-torus p.4 -/
def torusThreadedCurve (R : Type*) [CommRing R] (A : Rˣ) (p q : ℤ) :
    SkeinModule (thickenedOrientation Surface.torusOrientation) R A :=
  if Int.gcd p q = 1 then
    curveClass Surface.torusOrientation R A (torusCurve p q)
  else if p = 0 ∧ q = 0 then
    2
  else
    Polynomial.aeval
      (curveClass Surface.torusOrientation R A
        (torusCurve (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ))))
      (Polynomial.Chebyshev.C R (Int.gcd p q : ℤ))

end Skein
