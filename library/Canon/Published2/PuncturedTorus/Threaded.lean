/-
The threaded curves of the once-punctured torus.
-/
import Canon.Skein.CurveClass
import Canon.Skein.TorusMulticurve
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Threaded curves of the once-punctured torus

A pair of integers `(p, q)` with greatest common divisor `g` gives an element `(p, q)_T` of the
skein algebra of the torus: the Chebyshev polynomial `T_g` of the simple closed curve of slope
`(p / g, q / g)`.  The same curves lie in the once-punctured torus, and threading them there gives
elements of its skein algebra.

## Main definitions

* `Published2.PuncturedTorus.threaded o R A v`: the element `(p, q)_T` of the skein algebra of the
  once-punctured torus, for `v = (p, q)`.
-/

open scoped Manifold

namespace Published2.PuncturedTorus

/-- The **threaded curve** `(p, q)_T` of the once-punctured torus `Surface.puncturedTorus`, for the
pair of integers `v = (p, q)`: the element of its skein algebra that is obtained by threading the
Chebyshev polynomial `T_g` along the simple closed curve of slope `(p / g, q / g)`, where `g` is the
greatest common divisor of `p` and `q`.  Here `T_0 = 2`, `T_1 = x` and `T_(n+1) = x T_n - T_(n-1)`,
and since the curve is simple, with the vertical framing, threading is the evaluation of `T_g` at
the class of the curve.  For a coprime pair this is the class of the curve of slope `(p, q)`, and
for `(0, 0)` it is `2`.

See more: bonahon-wong-representations-I p.8
See more: frohman-gelca-torus p.5
Convention: the notation `(p, q)_T` is that of the second source, which has the closed torus; filling in the puncture gives its elements. The greatest common divisor of `0` and `0` is `0`. -/
noncomputable def threaded (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) (v : ℤ × ℤ) : Skein.SkeinAlgebra o R A :=
  Polynomial.aeval
    (Skein.curveClass o R A (Skein.puncturedTorusMulticurve
      (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))))
    (Polynomial.Chebyshev.C R (Int.gcd v.1 v.2 : ℤ))

end Published2.PuncturedTorus
