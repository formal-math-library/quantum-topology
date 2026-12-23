/-
The threaded curves of the torus: Chebyshev polynomials of the slope curves of the torus,
evaluated in its skein algebra.
-/
import Canon.Skein.CurveClass
import Canon.Skein.Torus
import Canon.Surface.Torus
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Threaded curves of the torus

Every pair of integers `(p, q)` gives an element `(p, q)_T` of the skein algebra of the torus
`Circle × Circle`.  For a coprime pair it is the class of the curve of slope `(p, q)`; for a pair
with greatest common divisor `g` it is the Chebyshev polynomial `T_g` of the curve of the reduced
slope `(p / g, q / g)`.  These elements multiply by the product-to-sum formula of Frohman and
Gelca.

## Main definitions

* `Skein.torusThreaded R A v`: the element `(p, q)_T` for `v = (p, q)`.
-/

noncomputable section

namespace Skein

/-- The element `(p, q)_T` of the skein algebra of the torus `Circle × Circle`, over the
commutative ring `R` at the unit `A`, attached to a pair of integers `v = (p, q)`.  Let `g` be
the greatest common divisor of `p` and `q`.  The element is obtained from the polynomial `T_g`,
where `T_0 = 2`, `T_1 = x` and `T_{n + 1} = x T_n - T_{n - 1}` (Mathlib's rescaled Chebyshev
polynomials `Polynomial.Chebyshev.C`), by substituting for the variable the class of the curve of
slope `(p / g, q / g)` of the torus.  For a coprime pair this is the class of the curve of slope
`(p, q)`, and for the pair `(0, 0)` it is twice the unit.

See more: frohman-gelca-torus p.5
See more: frohman-gelca-torus p.4
Convention: the greatest common divisor of 0 and 0 is 0, so the pair (0, 0) gives the constant T_0 = 2 and no curve enters; the torus carries the orientation Surface.torusOrientation; the curve is framed vertically, as in Skein.curveClass. -/
def torusThreaded (R : Type*) [CommRing R] (A : Rˣ) (v : ℤ × ℤ) :
    SkeinModule (thickenedOrientation Surface.torusOrientation) R A :=
  Polynomial.aeval
    (curveClass Surface.torusOrientation R A
      (torusCurve (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ))))
    (Polynomial.Chebyshev.C R (Int.gcd v.1 v.2 : ℤ))

end Skein
