/-
The Cartan datum of gl_N.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The Cartan datum of `gl_N`

`QuantumGroup.glCartan N` is the Cartan datum of `gl_N`, of type `A_{N-1}`, which the lattice data
and the quantum group of `gl_N` are built on.
-/

namespace QuantumGroup

/-- The Cartan datum of `gl_N`: that of type `A_{N-1}`, a chain of `N - 1` nodes with `2` on the
diagonal, `-1` between neighbours, `0` otherwise, and all symmetrisers `1`.

See more: standard textbooks
Convention: the node `i` of `Fin (N - 1)` is the simple root between the coordinates `i` and `i + 1`. -/
def glCartan (N : ℕ) : CartanDatum (Fin (N - 1)) := CartanDatum.typeA (N - 1)

end QuantumGroup
