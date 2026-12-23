import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Field.Basic

/-!
# The coefficients of the universal R-matrix of quantum `sl₂`

The universal R-matrix of quantum `sl₂` is the product of a factor that depends on the weights alone
and of a sum over `n` of multiples of `E ^ n ⊗ F ^ n`. This file defines the coefficients.

## Main definitions

* `Published3.rMatrixCoeff q n`: the coefficient of `E ^ n ⊗ F ^ n`.
-/

namespace Published3

/-- The coefficient `q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q!` of `E ^ n ⊗ F ^ n` in the universal
R-matrix of quantum `sl₂`.

See more: egno-tensor-categories p.217
Convention: the coefficient is `0` when `[n]_q!` vanishes; this happens only at roots of unity, for powers that do not occur in the R-matrix. -/
def rMatrixCoeff {k : Type*} [Field k] (q : kˣ) (n : ℕ) : k :=
  (q : k) ^ (n * (n - 1) / 2) * ((q : k) - (q : k)⁻¹) ^ n / QuantumGroup.qFactorial q n

end Published3
