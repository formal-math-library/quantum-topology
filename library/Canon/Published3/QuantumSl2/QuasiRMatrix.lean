/-
The two factors of the R-matrix of quantum `sl₂` on a pair of weight modules.
-/
import Canon.QuantumSl2.RMatrix

/-!
# The quasi-R-matrix of quantum `sl₂` and the Cartan factor

The universal R-matrix of quantum `sl₂` acts on the tensor product of two weight modules as the
product of two operators: the quasi-R-matrix, a sum of multiples of `E ^ n ⊗ F ^ n`, and a factor
that depends on the weights only.

## Main definitions

* `Published3.QuantumSl2.quasiRMatrix X Y`: the quasi-R-matrix on `X ⊗ Y`.
* `Published3.QuantumSl2.cartanFactor X Y`: the operator `q ^ (H ⊗ H / 2)` on `X ⊗ Y`.
-/

namespace Published3.QuantumSl2

open _root_.QuantumSl2

universe u

variable {k : Type u} [Field k]

/-- The **quasi-R-matrix** `Θ = ∑ₙ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n` of
quantum `sl₂` on the tensor product of two weight modules `X` and `Y`, in the product of the two
weight bases. Followed by the Cartan factor it is the action of the universal R-matrix.

See more: egno-tensor-categories p.217
Convention: the sum ends before the dimension of `X`, from which on `E ^ n = 0`; terms whose quantum factorial vanishes are omitted: none unless `q` is a root of unity. -/
def quasiRMatrix {q : kˣ} (X Y : WeightModuleB q) : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k :=
  WeightModuleB.theta X Y

/-- The **Cartan factor** `q ^ (H ⊗ H / 2)` of the universal R-matrix of quantum `sl₂` on the tensor
product of two weight modules, at `q = s ^ 2`: it multiplies the tensor product of two vectors of
the weights `a` and `b` by `q ^ (a b / 2) = s ^ (a b)`.

See more: egno-tensor-categories p.217
Convention: `s` is the chosen square root of `q`. -/
def cartanFactor {s : kˣ} (X Y : WeightModuleB (s ^ 2)) : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k :=
  WeightModuleB.cartan X Y

end Published3.QuantumSl2
