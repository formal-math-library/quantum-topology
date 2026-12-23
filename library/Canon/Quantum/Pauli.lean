import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.ZMod.Basic

/-!
# Pauli operators on a register of qubits

A register of qubits indexed by a finite type `ι` is modelled by the Hilbert space
`EuclideanSpace ℂ (ι → ZMod 2)`: its standard orthonormal basis is indexed by the bit strings
`x : ι → ZMod 2`, so that it is the tensor product of one copy of `ℂ²` for each `i : ι`, with the
product basis. Operators are continuous linear endomorphisms of this space, so that `*` is
composition and `star` is the adjoint.

This file defines the three Pauli operators acting on a single qubit of the register.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Pauli operator `σˣ` on the qubit `e` of a register of qubits indexed by `ι`: it flips the
bit `e` of every basis vector and acts as the identity on the other tensor factors. Its matrix in
the basis of bit strings has the entry `1` at `(x, y)` when `x` is `y` with the bit at `e` flipped,
and `0` elsewhere.

See more: rowell-wang-math-tqc p.26 -/
noncomputable def pauliX (e : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x y : ι → ZMod 2 => if x = y + Pi.single e 1 then 1 else 0)

/-- The Pauli operator `σʸ` on the qubit `e` of a register of qubits indexed by `ι`, acting as the
identity on the other tensor factors: it sends a basis vector `y` to `i` times the flipped vector
when the bit of `y` at `e` is `0`, and to `-i` times the flipped vector when that bit is `1`.

See more: rowell-wang-math-tqc p.26
Convention: `σʸ` has rows `(0, -i)` and `(i, 0)` in the basis `|0⟩, |1⟩`, so that `σʸ = i σˣ σᶻ`. -/
noncomputable def pauliY (e : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x y : ι → ZMod 2 =>
      if x = y + Pi.single e 1 then (if y e = 0 then Complex.I else -Complex.I) else 0)

/-- The Pauli operator `σᶻ` on the qubit `e` of a register of qubits indexed by `ι`, acting as the
identity on the other tensor factors: it is diagonal in the basis of bit strings, with eigenvalue
`1` on the bit strings whose bit at `e` is `0` and `-1` on those whose bit at `e` is `1`.

See more: rowell-wang-math-tqc p.26 -/
noncomputable def pauliZ (e : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun x : ι → ZMod 2 => if x e = 0 then 1 else -1)

end Quantum
