import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Cartan data of type `G₂`

The exceptional simple Lie algebra `𝔤₂` has rank two, and its Cartan matrix has the rows
`(2, -3)` and `(-1, 2)`: the two simple roots are joined by a triple bond.

## Main definition

* `QuantumGroup.CartanDatum.IsTypeG2`: the Cartan matrix of the datum is that of `G₂`, for some
  numbering of the two indices.
-/

namespace QuantumGroup

namespace CartanDatum

/-- The Cartan datum `C` is of type `G₂`: its index type has two elements and, for some numbering
of them by `0` and `1`, its Cartan matrix is the Cartan matrix of `G₂`, with rows `(2, -3)` and
`(-1, 2)` (Mathlib's `CartanMatrix.G₂`).  The numbering may be either of the two, so the matrix
with rows `(2, -1)` and `(-3, 2)` is included; the symmetrizers are not restricted.  These are
the Cartan data of the exceptional simple Lie algebra `𝔤₂`.

See more: standard textbooks -/
def IsTypeG2 {I : Type*} (C : CartanDatum I) : Prop :=
  ∃ e : I ≃ Fin 2, Matrix.reindex e e C.cartan = CartanMatrix.G₂

end CartanDatum

end QuantumGroup
