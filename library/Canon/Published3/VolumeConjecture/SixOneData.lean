/-
The double sum for the Kashaev invariant of the knot `6₁`.
-/
import Canon.Published3.VolumeConjecture.RootSum

/-!
# The double sum of the knot `6₁`

Kashaev's formula for his invariant of the knot `6₁` is a sum over three indices.  The sum over one
of them is a product, by the `q`-binomial theorem, and a double sum is left.

## Main definitions

* `Published3.RootSum.sixOne`: the data of the double sum.
-/

open Matrix

namespace Published3.RootSum

/-- The **data of the double sum for the Kashaev invariant of the knot `6₁`** over the indices `n`,
`k`, which is `∑ (q)_n (q⁻¹)_n [n, k] q ^ (-k (n + 1))`, with the Gaussian binomial coefficient
`[n, k] = (q)_n / ((q)_k (q)_(n - k))`.

See more: kashaev-hyperbolic-volume-conjecture p.3
Convention: the source's sum over three indices is the value at `ω⁻¹`, the complex conjugate of that at `ω`; one of the three sums is carried out. -/
def sixOne : RootSum (Fin 2) (Fin 4) where
  form := ![![1, 0], ![1, 0], ![0, 1], ![1, -1]]
  sign := ![1, -1, 1, 1]
  exponent := ![2, 1, -1, -1]
  quadratic := !![0, -1; 0, 0]
  linear := ![0, -1]
  level := 0

end Published3.RootSum
