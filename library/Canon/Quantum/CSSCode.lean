import Canon.Quantum.PauliString
import Mathlib.Data.ENat.Lattice
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# CSS codes and their Hamiltonians

A CSS code on `n` qubits is given by two binary check matrices whose rows are orthogonal to each
other. The rows of the first are read as products of `σˣ`, those of the second as products of
`σᶻ`; these operators commute, and the code Hamiltonian penalises each of them by a projection.

## Main definitions

* `Quantum.CSSCode`: a pair of orthogonal binary check matrices.
* `Quantum.CSSCode.dimension`, `Quantum.CSSCode.distance`, `Quantum.CSSCode.IsSparse`: its
  parameters.
* `Quantum.CSSCode.term`, `Quantum.CSSCode.hamiltonian`: the code Hamiltonian and its terms.
-/

namespace Quantum

/-- A CSS code on `n` qubits with `mX` checks of `X` type and `mZ` checks of `Z` type: two binary
matrices with `n` columns, every row of one being orthogonal to every row of the other.

See more: abn-nlts-hamiltonians-good p.4
Convention: the code is given by its check matrices, which may have dependent, repeated or zero rows; orthogonality is `HX * HZᵀ = 0`. -/
structure CSSCode (n mX mZ : ℕ) where
  /-- the `X` checks, one in each row -/
  HX : Matrix (Fin mX) (Fin n) (ZMod 2)
  /-- the `Z` checks, one in each row -/
  HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)
  /-- every `X` check meets every `Z` check in an even number of qubits -/
  orthogonal : HX * HZ.transpose = 0

namespace CSSCode

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ)

/-- The dimension `k = n - rank HX - rank HZ` of a CSS code: the number of qubits that it encodes.

See more: abn-nlts-hamiltonians-good p.4 -/
noncomputable def dimension : ℕ :=
  n - C.HX.rank - C.HZ.rank

/-- The distance of a CSS code: the least Hamming weight of a binary vector that is in the kernel
of `HZ` and not in the row space of `HX`, or in the kernel of `HX` and not in the row space of
`HZ`.

See more: standard textbooks
Convention: the distance is `⊤` when there is no such vector, that is, when the dimension is `0`. -/
noncomputable def distance : ℕ∞ :=
  ⨅ v ∈ {v : Fin n → ZMod 2 |
      (C.HZ.mulVec v = 0 ∧ v ∉ Submodule.span (ZMod 2) (Set.range C.HX.row)) ∨
      (C.HX.mulVec v = 0 ∧ v ∉ Submodule.span (ZMod 2) (Set.range C.HZ.row))},
    (hammingNorm v : ℕ∞)

/-- A CSS code is `w`-sparse when every row and every column of both check matrices has at most
`w` nonzero entries.

See more: abn-nlts-hamiltonians-good p.4
Convention: sparseness is stated with an explicit bound `w`, one for rows and columns of both matrices. -/
structure IsSparse (w : ℕ) : Prop where
  /-- the rows of `HX` -/
  rowX : ∀ a, hammingNorm (C.HX a) ≤ w
  /-- the rows of `HZ` -/
  rowZ : ∀ b, hammingNorm (C.HZ b) ≤ w
  /-- the columns of `HX` -/
  colX : ∀ q, hammingNorm (C.HX.col q) ≤ w
  /-- the columns of `HZ` -/
  colZ : ∀ q, hammingNorm (C.HZ.col q) ≤ w

/-- The terms of the code Hamiltonian, one for each row of the two check matrices: `(1 - X(a)) / 2`
for a row `a` of `HX` and `(1 - Z(b)) / 2` for a row `b` of `HZ`.

See more: abn-nlts-hamiltonians-good p.4 -/
noncomputable def term : Fin mX ⊕ Fin mZ →
    EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2) :=
  Sum.elim (fun a => (2⁻¹ : ℂ) • (1 - pauliXString (C.HX a)))
    (fun b => (2⁻¹ : ℂ) • (1 - pauliZString (C.HZ b)))

/-- The code Hamiltonian: the sum of the terms of all the checks.

See more: abn-nlts-hamiltonians-good p.4 -/
noncomputable def hamiltonian :
    EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2) :=
  ∑ t, C.term t

end CSSCode

end Quantum
