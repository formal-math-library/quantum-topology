import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.ZMod.Basic

/-!
# Product operators on a register of qubits

In a register of qubits indexed by `ι`, with Hilbert space `EuclideanSpace ℂ (ι → ZMod 2)`, a
family of `2 × 2` matrices `u j`, one for each qubit `j`, defines the product operator `⊗_j u_j`,
which applies `u j` to the qubit `j` for all `j` at once. A product of one-spin rotations is of this
form.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product operator `⊗_j u_j` on a register of qubits indexed by `ι`, for a family of `2 × 2`
complex matrices `u j`, one for each qubit: it acts on the tensor factor `j` by `u j`, for all `j`
at once. Its matrix entry at the bit strings `(x, y)` is the product over all qubits `j` of the
entries of `u j` at `(x j, y j)`. It equals the product, taken in any order, of the operators that
act by `u j` on the qubit `j` and as the identity on the other qubits.

See more: standard textbooks -/
noncomputable def tensorOp (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x y : ι → ZMod 2 => ∏ j, u j (x j) (y j))

end Quantum
