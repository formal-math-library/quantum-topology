import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# The qubits of Haah's cubic code

Two qubits, labelled `1` and `2`, sit at each site of a cubic lattice with coordinates in a ring
`R`: the lattice is `ℤ³` for `R = ℤ` and the three-dimensional torus of side `L` for
`R = ZMod L`.

## Main definitions

* `Quantum.CubicCode.Qubit`: the qubits of the cubic code.
-/

namespace Quantum

namespace CubicCode

/-- The qubits of the cubic code on the lattice with coordinates in `R`: a site and one of the
two labels, `0` for the qubit `1` of the site and `1` for its qubit `2`.

See more: haah-local-stabilizer-codes p.4
Convention: two qubits per site, the qubit 1 has label 0 and the qubit 2 label 1. -/
abbrev Qubit (R : Type*) : Type _ := (Fin 3 → R) × Fin 2

end CubicCode

end Quantum
