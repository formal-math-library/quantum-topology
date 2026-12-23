/-
The q-Pochhammer symbol with an integer as subscript.
-/
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Mathlib.Algebra.Field.Defs

/-!
# The `q`-Pochhammer symbol with an integer as subscript

For a natural number `n` the symbol `(x; q)_n` is the product of the factors `1 - x * q ^ j` for
`0 ≤ j < n`.  It is extended to all integers in such a way that
`(x; q)_(n + 1) = (x; q)_n * (1 - x * q ^ n)` remains true, so that the symbols with negative
subscripts are reciprocals of finite products.

## Main definitions

* `Published3.qPochhammerInt x q n`: the symbol `(x; q)_n` for an integer `n`.
-/

namespace Published3

/-- The **`q`-Pochhammer symbol** `(x; q)_n` of two elements `x` and `q ≠ 0` of a field for an
integer `n`. For `n ≥ 0` it is the product of the factors `1 - x * q ^ j`, `j = 0, …, n - 1`, and
for `n < 0` it is the reciprocal of `(x * q ^ n; q)_(-n)`, the product of the factors
`1 - x * q ^ (-j)`, `j = 1, …, -n`.

See more: gppv-bps-spectra-3 p.28
Convention: the reciprocal is `0` if one of the factors vanishes; for `q = 0` the values at `n < 0` are `1`. -/
def qPochhammerInt {K : Type*} [Field K] (x q : K) : ℤ → K
  | .ofNat n => Ring.qPochhammer x q n
  | .negSucc m => (Ring.qPochhammer (x * q ^ (-(m + 1 : ℤ))) q (m + 1))⁻¹

end Published3
