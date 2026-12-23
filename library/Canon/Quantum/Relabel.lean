import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# Relabelling the qubits of a register

A bijection `e : ι ≃ κ` between two index sets identifies the register of qubits indexed by `ι`
with the register indexed by `κ`: the qubit `j` of the first is the qubit `e j` of the second.
Operators on the first register are transported to operators on the second.
-/

namespace Quantum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Transport of an operator along a relabelling `e : ι ≃ κ` of the qubits of a register: the
operator `A` on the register indexed by `ι` becomes the operator on the register indexed by `κ`
whose matrix entry at the bit strings `x`, `y` is the entry of `A` at the bit strings `x ∘ e`,
`y ∘ e`, whose bit at `j` is the bit of `x`, `y` at `e j`. This is the operator `W A W⁻¹`, where `W`
is the unitary map sending the basis vector of a bit string `x : ι → ZMod 2` to the basis vector of
`x ∘ e.symm`. The transport is linear and multiplicative, commutes with adjoints, and carries an
operator acting on the qubit `j` to the same operator acting on the qubit `e j`.

See more: standard textbooks -/
noncomputable def relabel (e : ι ≃ κ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    EuclideanSpace ℂ (κ → ZMod 2) →L[ℂ] EuclideanSpace ℂ (κ → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x y : κ → ZMod 2 => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A (x ∘ e) (y ∘ e))

end Quantum
