/-
The generators of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.Unrolled
import Mathlib.Data.Fin.VecNotation

/-!
# The generators of the unrolled quantum group of `sl(2)`

The unrolled quantum group of `sl(2)` is presented by five generators and relations between them.

## Main definitions

* `RelativeModular.unrolledGenerator`: the generators `E`, `F`, `K`, `K⁻¹` and `H`.
-/

namespace RelativeModular

open QuantumGroup

/-- The generators of the unrolled quantum group of `sl(2)`: `E`, `F`, `K`, `K⁻¹` and `H`, in this
order.

See more: costantino-geer-patureau-surgery-non-semisimple p.37 -/
noncomputable def unrolledGenerator {k : Type*} [Field k] {q : kˣ} : Fin 5 → UnrolledSl2 k q :=
  ![.E, .F, .K, .Kinv, .H]

end RelativeModular
