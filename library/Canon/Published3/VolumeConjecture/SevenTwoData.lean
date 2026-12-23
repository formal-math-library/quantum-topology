import Canon.Published3.VolumeConjecture.RootSum

/-!
# The triple sum of the knot `7₂`

The knot `7₂` is a twist knot, and the coloured Jones polynomials of twist knots are known as
multiple sums.  At a root of unity the one of `7₂` is a sum over three indices.

## Main definitions

* `Published3.RootSum.sevenTwo`: the data of the triple sum.
-/

open Matrix

namespace Published3.RootSum

/-- The **data of the triple sum for the Kashaev invariant of the twist knot `7₂`** over the indices
`n ≥ s ≥ t`, which is `∑ q ^ n (q)_n ^ 2 [n, s] q ^ (s (s + 1)) [s, t] q ^ (t (t + 1))`, with the
Gaussian binomial coefficients `[n, s] = (q)_n / ((q)_s (q)_(n - s))`.

See more: standard textbooks
Convention: this is Masbaum's formula for the twist knots, the formula with two binomial coefficients, at a root of unity; for the mirror image the value is the complex conjugate. -/
def sevenTwo : RootSum (Fin 3) (Fin 4) where
  form := ![![1, 0, 0], ![1, -1, 0], ![0, 0, 1], ![0, 1, -1]]
  sign := 1
  exponent := ![3, -1, -1, -1]
  quadratic := !![0, 0, 0; 0, 1, 0; 0, 0, 1]
  linear := ![1, 1, 1]
  level := 0

end Published3.RootSum
