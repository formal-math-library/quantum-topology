import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Threaded curves on the torus

For arbitrary integers `p` and `q` the element `(p, q)_T` of the skein algebra of the torus is
the Chebyshev polynomial of degree `gcd(p, q)` evaluated at the curve of the primitive slope.
-/

noncomputable section

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R]

/-- The threaded element `(p, q)_T` of the skein algebra of the torus: with `g = gcd(p, q)`, the
Chebyshev polynomial `T_g` (`T_0 = 2`, `T_1 = x`) evaluated at the class of the curve of slope
`(p / g, q / g)` through `1`, lifted flatly. For `p = q = 0` it is `T_0 = 2`, which has no
variable.

-/
def threaded (A : Rˣ) (p q : ℤ) : SkeinAlgebra orientation R A :=
  if h : Int.gcd p q = 0 then 2
  else Polynomial.aeval
    (SkeinAlgebra.mk orientation R A (curve 1 (p / Int.gcd p q) (q / Int.gcd p q)
      (Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h)))).flatLift)
    (Polynomial.Chebyshev.C R (Int.gcd p q))

end Canon.Skein.Torus
