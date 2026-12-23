/-
Habiro's formula for the coloured Jones polynomials of the Borromean rings at a root of unity.
-/
import Canon.Published3.QuantumGroup.SineFactorial

/-!
# Habiro's formula for the Borromean rings

Habiro gave a finite sum for the coloured Jones polynomial `J_(k,l,n)(t)` of the Borromean rings
whose components are coloured by the irreducible representations of quantum `sl₂` of the dimensions
`k`, `l` and `n`.  At `t = e^{4πi/r}` each summand is a quotient of products of sines.

## Main definitions

* `Published3.borromeanTerm r k l n j`: the summand with the number `j`.
* `Published3.borromeanSum r k l n`: the sum.
-/

namespace Published3

/-- The summand with the number `j` in Habiro's formula for the coloured Jones polynomial of the
**Borromean rings** with the colours `k`, `l` and `n` at `t = e^{4πi/r}`:
`(-1) ^ j / {1} · {k+j}! {l+j}! {n+j}! / ({k-j-1}! {l-j-1}! {n-j-1}!) · ({j}! / {2j+1}!) ^ 2`,
where `{n}!` is the product of the numbers `2 sin (2πi / r)` for `1 ≤ i ≤ n`.

See more: detcherry-kalfagianni-yang-tv-volume p.16
Convention: meant for `r = 2m + 1`, colours at most `m` and `j < min (k, l, n)`, where no denominator vanishes; elsewhere the formula is kept, with truncated subtraction and `x / 0 = 0`. -/
noncomputable def borromeanTerm (r k l n j : ℕ) : ℝ :=
  (-1) ^ j / sineFactorial r 1 *
    (sineFactorial r (k + j) * sineFactorial r (l + j) * sineFactorial r (n + j) /
      (sineFactorial r (k - j - 1) * sineFactorial r (l - j - 1) * sineFactorial r (n - j - 1))) *
    (sineFactorial r j / sineFactorial r (2 * j + 1)) ^ 2

/-- **Habiro's formula** for the coloured Jones polynomial of the Borromean rings at
`t = e^{4πi/r}`, for components coloured by the irreducible representations of the dimensions `k`,
`l` and `n`: its right-hand side, the sum of the numbers `borromeanTerm r k l n j` over
`0 ≤ j < min (k, l, n)`.  The polynomial is not divided by that of the unknot.

See more: detcherry-kalfagianni-yang-tv-volume p.16
Convention: meant for `r = 2m + 1` and colours from `1` to `m`, for which no denominator vanishes; for other `r` and colours the formula is kept, with `x / 0 = 0`. -/
noncomputable def borromeanSum (r k l n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min k (min l n)), borromeanTerm r k l n j

end Published3
