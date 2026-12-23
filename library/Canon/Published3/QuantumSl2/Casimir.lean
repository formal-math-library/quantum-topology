/-
The quantum Casimir element of quantum `sl₂` on a weight module.
-/
import Canon.QuantumSl2.WeightModule

/-!
# The quantum Casimir element of quantum `sl₂`

The centre of the quantum group `U_q(sl₂)` is generated, for `q` not a root of unity, by the quantum
Casimir element `F E + (q K + q⁻¹ K⁻¹) / (q - q⁻¹) ^ 2`.  It acts on a module of highest weight `l`
by a scalar that depends on `l` only.

## Main definitions

* `Published3.QuantumSl2.casimir X`: the matrix of the quantum Casimir element on a weight module.
* `Published3.QuantumSl2.casimirValue q l`: its scalar on a module of highest weight `l`.
-/

namespace Published3.QuantumSl2

open _root_.QuantumSl2

variable {k : Type*} [Field k] {q : kˣ}

/-- The matrix of the **quantum Casimir element** `F E + (q K + q⁻¹ K⁻¹) / (q - q⁻¹) ^ 2` of the
quantum group `U_q(sl₂)` on a weight module.

See more: standard textbooks
Convention: meant for `q ^ 2 ≠ 1`; for `q ^ 2 = 1` the second term is zero. -/
def casimir (X : WeightModuleB q) : Matrix X.ι X.ι k :=
  X.F * X.E + (((q : k) - (q : k)⁻¹) ^ 2)⁻¹ • ((q : k) • X.K + (q : k)⁻¹ • X.Kinv)

/-- The scalar `(q ^ (l + 1) + q ^ (-l - 1)) / (q - q⁻¹) ^ 2` by which the quantum Casimir element
of `U_q(sl₂)` acts on a vector of highest weight `l`.

See more: standard textbooks
Convention: meant for `q ^ 2 ≠ 1`; for `q ^ 2 = 1` the value is zero. -/
def casimirValue (q : kˣ) (l : ℤ) : k :=
  ((q : k) ^ (l + 1) + (q : k) ^ (-l - 1)) / ((q : k) - (q : k)⁻¹) ^ 2

end Published3.QuantumSl2
