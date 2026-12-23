import Canon.Published3.VolumeConjecture.RootSum

/-!
# The triple sum of the knot `6₂`

The Kashaev invariant of the knot `6₂` is a sum over three indices of quotients of factorials at a
root of unity. No power of the root of unity occurs in it.

## Main definitions

* `Published3.RootSum.sixTwo`: the data of the triple sum.
-/

namespace Published3.RootSum

/-- The **data of the triple sum for the Kashaev invariant of the knot `6₂`** over the indices `i`,
`j`, `k`, which is `N ∑ (q)_i (q⁻¹)_i (q)_m / ((q)_j (q⁻¹)_j (q)_k (q⁻¹)_(i - j) (q⁻¹)_m)` with
`m = j + k`.

See more: bettin-drappeau-modularity-value-distribution p.22
Convention: the source divides the factorials by `√N`, which gives the factor `N`; the invariant is the one without a power of `q` in front of the sum, and that of the mirror image is the complex conjugate. -/
def sixTwo : RootSum (Fin 3) (Fin 8) where
  form := ![![1, 0, 0], ![0, 1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 0], ![1, -1, 0],
    ![0, 1, 1]]
  sign := ![1, 1, -1, 1, 1, -1, -1, -1]
  exponent := ![1, 1, 1, -1, -1, -1, -1, -1]
  quadratic := 0
  linear := 0
  level := 1

end Published3.RootSum
