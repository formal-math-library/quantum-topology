import Canon.Other.Proofs.QuantumGroup.RootDatum
import Mathlib.GroupTheory.Index

/-!
# The connection index

The connection index of a Cartan datum is the order of the quotient of the weight lattice by the
root lattice.

## Main definitions

* `Canon.CartanDatum.connectionIndex`: the number `|X/Y|`.
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The connection index `|X/Y|`, the index of the root lattice in the weight lattice.


-/
def connectionIndex : ℕ := (LinearMap.range D.weightLattice.rootHom).toAddSubgroup.index

end Canon.CartanDatum

end
