/-
The data of Kashaev's sum for the knot 5_2.
-/
import Canon.Published3.VolumeConjecture.RootSum

/-!
# The data of Kashaev's sum for the knot `5₂`

Kashaev's invariant of the knot `5₂` is a sum over two indices `k ≤ l` of quotients of factorials at
a root of unity. Here are the linear forms, the exponents and the quadratic polynomial of this sum.

## Main definitions

* `Published3.RootSum.fiveTwo`: the data of the sum.
-/

namespace Published3.RootSum

/-- The **data of Kashaev's sum for the knot `5₂`**, in the indices `k`, `l`: the sum over
`0 ≤ k ≤ l < N` of `(q)_l ^ 2 / (q⁻¹)_k * q ^ (-k (l + 1))`. The factorials have the linear forms
`l` and `k` and the exponents `2` and `-1`; the third linear form `l - k` has the exponent `0` and
gives the condition `k ≤ l`.

See more: kashaev-hyperbolic-volume-conjecture p.3 -/
def fiveTwo : RootSum (Fin 2) (Fin 3) where
  form := ![![0, 1], ![1, 0], ![-1, 1]]
  sign := ![1, -1, 1]
  exponent := ![2, -1, 0]
  quadratic := !![0, -1; 0, 0]
  linear := ![-1, 0]
  level := 0

end Published3.RootSum
