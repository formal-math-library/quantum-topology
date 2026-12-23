import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.QNumber

/-!
# The coefficients of divided powers in the universal R-matrix

Without its Cartan part the universal R-matrix of a quantum group is a product of series, one for
each letter of a reduced word of the longest element of the Weyl group, in the divided powers
`E ^ n / [n]!` and `F ^ n / [n]!` of root vectors. Its coefficients have no denominators, so they
make sense over every commutative ring.

## Main definitions

* `Published3.rMatrixDividedCoeff v n`: the coefficient in the R-matrix of quantum `sl₂`.
* `Published3.rMatrixWordCoeff C v w n`: the coefficient in the R-matrix of the quantum group of a
  Cartan datum, in the product formula along a word.
-/

namespace Published3

variable {k : Type*} [CommRing k]

/-- The coefficient `v ^ (n (n - 1) / 2) (v - v⁻¹) ^ n [n]!` of the product of the divided powers
`E ^ n / [n]!` and `F ^ n / [n]!` in the universal R-matrix of quantum `sl₂` with parameter `v`,
without its Cartan part. The inverse of the R-matrix has the coefficient for `v⁻¹`.

See more: habiro-unified-wrt p.11
See more: habiro-unified-wrt p.11
See more: habiro-le-unified-simple-lie p.43 -/
def rMatrixDividedCoeff (v : kˣ) (n : ℕ) : k :=
  (v : k) ^ n.choose 2 * ((v : k) - (v⁻¹ : kˣ)) ^ n * QuantumGroup.qFactorial v n

/-- The coefficient of a product of divided powers of root vectors in the universal R-matrix of the
quantum group of a Cartan datum `C` with parameter `v`, without its Cartan part. The R-matrix is
written as a product along a word `w`, the `r`-th root vectors `E_r`, `F_r` belonging to the `r`-th
letter `i` of `w`, and the coefficient belongs to the product of all `E_r ^ (n r) / [n r]!` and
`F_r ^ (n r) / [n r]!`. It is the product over the letters of the coefficients for quantum `sl₂`
with parameter `v ^ d i`. The inverse of the R-matrix has the coefficient for `v⁻¹`.

See more: habiro-le-unified-simple-lie p.43
See more: ganev-jordan-safronov p.29
Convention: `w` is any word; the sources take a reduced word of the longest element of the Weyl group, whose letters correspond to the positive roots. -/
def rMatrixWordCoeff {I : Type*} (C : QuantumGroup.CartanDatum I) (v : kˣ) (w : List I)
    (n : Fin w.length → ℕ) : k :=
  ∏ r, rMatrixDividedCoeff (v ^ C.d (w.get r)) (n r)

end Published3
