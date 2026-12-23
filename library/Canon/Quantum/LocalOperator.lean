import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.ZMod.Basic

/-!
# Local operators on a register of qubits

In a register of qubits indexed by `ι`, with Hilbert space `EuclideanSpace ℂ (ι → ZMod 2)`, an
operator is supported on a set `S` of qubits when it has the form `A ⊗ Id`: an operator `A` on the
tensor factors in `S`, tensored with the identity on all the others. An operator is `k`-local when
it is supported on a set of `k` qubits.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `A ⊗ Id` on a register of qubits indexed by `ι`, for a finite set `S` of qubits
and a matrix `A` indexed by the bit strings on `S`: it acts by `A` on the tensor factors in `S` and
as the identity on the others. Its matrix entry at the bit strings `(x, y)` is the entry of `A` at
the restrictions of `x` and `y` to `S` when `x` and `y` agree outside `S`, and `0` otherwise. -/
noncomputable def localOp (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x y : ι → ZMod 2 =>
      if ∀ i, i ∉ S → x i = y i then A (fun i => x i) (fun i => y i) else 0)

/-- An operator `O` on a register of qubits indexed by `ι` is supported on the finite set `S` of
qubits when it is of the form `A ⊗ Id` for an operator `A` on the qubits in `S`, that is, when it
acts as the identity on all the qubits outside `S`. -/
def SupportedOn (S : Finset ι)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) : Prop :=
  ∃ A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ, O = localOp S A

/-- An operator `O` on a register of qubits indexed by `ι` is `k`-local when it is of the form
`A ⊗ Id` for an operator `A` that acts on `k` of the qubits: it is supported on some set of `k`
qubits, and acts as the identity on all the others. For `k` less than the number of qubits this
is a proper condition: at least one qubit is left alone, and some operator is not `k`-local.

See more: rowell-wang-math-tqc p.19
Convention: the `k` qubits are any `k` of the qubits, as in §3.2.3 of the source (not a disk, as in its Definition 4.5); where that section has `m > k` qubits the notion is the source's, and otherwise the same formula is kept: every operator is `m`-local, none is `k`-local for `k > m`. -/
def IsLocal (k : ℕ)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) : Prop :=
  ∃ S : Finset ι, S.card = k ∧ SupportedOn S O

end Quantum
