/-
The elementary gates on a register of qudits.
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.ZMod.Basic

/-!
# Gates on qudits

A qudit has the basis states `|0⟩, …, |d - 1⟩`, which are indexed here by `ZMod d`; the basis states
of a register of qudits are the functions from the set `ι` of the qudits to `ZMod d`.  Gates are
given by their matrices in these bases.  The root of unity `e^(2πi/d)` enters through the additive
character `ψ : j ↦ e^(2πij/d)` of `ZMod d`, in whose place any additive character is allowed.

## Main definitions

* `Published3.Quantum.clockMatrix ψ`, `Published3.Quantum.shiftMatrix d`: the clock and shift
  matrices, that is the generalised gates `Z` and `X` on one qudit.
* `Published3.Quantum.quditHadamard ψ`: the generalised Hadamard gate on one qudit.
* `Published3.Quantum.HZXSumGate ι`: the names of the gates `H`, `Z`, `X` and `SUM` on a register.
* `Published3.Quantum.HZXSumGate.matrix ψ`: the matrix of such a gate.
-/

namespace Published3.Quantum

variable {d : ℕ}

/-- The **clock matrix**, the generalised gate `Z` on one qudit: it multiplies the basis state
`|j⟩` by `ω ^ j` for a `d`-th root of unity `ω`.

See more: cui-wang-universal-quantum-computation p.3
Convention: the powers of `ω` are the values of an additive character of `ZMod d`. -/
def clockMatrix {R : Type*} [CommRing R] (ψ : AddChar (ZMod d) R) : Matrix (ZMod d) (ZMod d) R :=
  Matrix.diagonal ψ

/-- The **shift matrix**, the generalised gate `X` on one qudit: it sends `|j⟩` to `|j + 1⟩`.

See more: cui-wang-universal-quantum-computation p.3 -/
def shiftMatrix (d : ℕ) (R : Type*) [CommRing R] : Matrix (ZMod d) (ZMod d) R :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- The **generalised Hadamard gate** on one qudit: it sends `|j⟩` to `d^(-1/2) ∑ ω^(ij) |i⟩`.

See more: cui-wang-universal-quantum-computation p.3
Convention: the powers of `ω` are the values of an additive character of `ZMod d`; for `d = 0`, which is no dimension of a qudit, the value is `0`. -/
noncomputable def quditHadamard (ψ : AddChar (ZMod d) ℂ) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => ψ (i * j) / (√(d : ℝ) : ℂ)

/-- The names of the four gates **`H`, `Z`, `X` and `SUM`** on a register of qudits that is indexed
by `ι`: the generalised Hadamard gate and the generalised gates `Z` and `X` on one qudit, and the
gate `SUM` on two.

See more: cui-wang-universal-quantum-computation p.3 -/
inductive HZXSumGate (ι : Type*) where
  /-- The generalised Hadamard gate on the qudit `i`. -/
  | hadamard (i : ι)
  /-- The generalised gate `Z` on the qudit `i`. -/
  | clock (i : ι)
  /-- The generalised gate `X` on the qudit `i`. -/
  | shift (i : ι)
  /-- The gate `SUM` that adds the qudit `i` to the qudit `j`. -/
  | sum (i j : ι) (h : i ≠ j)

/-- The matrix, on a register of qudits, of a gate `U` applied to the qudit `i`. -/
def onQudit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (i : ι)
    (U : Matrix (ZMod d) (ZMod d) R) : Matrix (ι → ZMod d) (ι → ZMod d) R :=
  Matrix.of fun y x => if ∀ j, j ≠ i → y j = x j then U (y i) (x i) else 0

/-- The **matrix** of one of the gates `H`, `Z`, `X` and `SUM` on a register of qudits.  The gates
`H`, `Z` and `X` act on one qudit; the gate `SUM` sends the basis state with the values `a` and `b`
of the qudits `i` and `j` to the one with the values `a` and `a + b`.

See more: cui-wang-universal-quantum-computation p.3
Convention: the powers of `ω` are the values of an additive character of `ZMod d`; for `d = 0`, which is no dimension of a qudit, the matrix of a Hadamard gate is `0`. -/
noncomputable def HZXSumGate.matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : AddChar (ZMod d) ℂ) : HZXSumGate ι → Matrix (ι → ZMod d) (ι → ZMod d) ℂ
  | hadamard i => onQudit i (quditHadamard ψ)
  | clock i => onQudit i (clockMatrix ψ)
  | shift i => onQudit i (shiftMatrix d ℂ)
  | sum i j _ => Matrix.of fun y x => if y = Function.update x j (x i + x j) then 1 else 0

end Published3.Quantum
