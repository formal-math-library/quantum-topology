/-
The universal R-matrix of quantum `sl₂` on a tensor product of two weight modules.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Canon.QuantumSl2.Tensor

/-!
# The R-matrix of quantum `sl₂`

For two weight modules `X` and `Y` of quantum `sl₂` at `q = s ^ 2` this file defines the matrix
of the universal R-matrix on `X ⊗ Y`,

`R = q ^ (H ⊗ H / 2) ∑ₙ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`,

where the first factor multiplies the tensor product of two weight vectors of weights `a` and `b`
by `s ^ (a b)`.  The sum is a `q`-exponential of `(q - q⁻¹) E ⊗ F`, truncated so that only the
terms with `[n]_q! ≠ 0` occur.  Composed with the flip of the two tensor factors it gives the
braiding `X ⊗ Y → Y ⊗ X`.

## Main definitions

* `QuantumSl2.qExp v N z`: the truncated `q`-exponential
  `∑_{n < N} v ^ (n (n - 1) / 2) / [n]_v! z ^ n`.
* `QuantumSl2.WeightModuleB.IsRestricted X`: `E ^ n = F ^ n = 0` on `X` whenever `[n]_q! = 0`.
* `QuantumSl2.WeightModuleB.rMatrix X Y`: the R-matrix on `X ⊗ Y`.
* `QuantumSl2.WeightModuleB.braidingMatrix X Y`: the R-matrix followed by the flip.
* `QuantumSl2.WeightModuleB.braidingInvMatrix X Y`: the flip followed by the inverse R-matrix.
-/

namespace QuantumSl2

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

/-- The coefficient `v ^ (n (n - 1) / 2) / [n]_v!` of `z ^ n` in the `q`-exponential; it is `0`
when the quantum factorial `[n]_v!` vanishes (division by zero). -/
def qExpCoeff (v : kˣ) (n : ℕ) : k :=
  (v : k) ^ (n * (n - 1) / 2) / QuantumGroup.qFactorial v n

/-- The truncated `q`-exponential `∑_{n < N} v ^ (n (n - 1) / 2) / [n]_v! z ^ n` of an element
`z` of a `k`-algebra; the terms with `[n]_v! = 0` are omitted. -/
def qExp {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (N : ℕ) (z : A) : A :=
  ∑ n ∈ Finset.range N, qExpCoeff v n • z ^ n

namespace WeightModuleB

/-- A weight module of the quantum group `U_q(sl₂)` is restricted when `E ^ n` and `F ^ n` vanish
on it for every `n` such that the quantum factorial `[n]_q!` vanishes. -/
def IsRestricted {q : kˣ} (X : WeightModuleB q) : Prop :=
  ∀ n, QuantumGroup.qFactorial q n = 0 → X.E ^ n = 0 ∧ X.F ^ n = 0

/-- The quasi-R-matrix `Θ = ∑ₙ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n` on the
tensor product of two weight modules of `U_q(sl₂)`; the sum runs over the `n` below the dimension
of the first module (beyond which `E ^ n = 0`) with `[n]_q! ≠ 0`. -/
def theta {q : kˣ} (X Y : WeightModuleB q) : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k :=
  qExp q (Fintype.card X.ι) (((q : k) - ((q⁻¹ : kˣ) : k)) • (X.E ⊗ₖ Y.F))

variable {s : kˣ}

/-- The Cartan part `q ^ (H ⊗ H / 2)` of the R-matrix at `q = s ^ 2`: the diagonal matrix
multiplying the tensor product of basis vectors of weights `a` and `b` by `s ^ (a b)`. -/
def cartan (X Y : WeightModuleB (s ^ 2)) : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k :=
  Matrix.diagonal fun p => ((s ^ (X.wt p.1 * Y.wt p.2) : kˣ) : k)

/-- The matrix of the universal R-matrix of quantum `sl₂` on the tensor product `X ⊗ Y` of two
weight modules, `R = q ^ (H ⊗ H / 2) ∑ₙ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`
with `q = s ^ 2`: the quasi-R-matrix followed by the Cartan part.  On modules on which `E ^ n`
and `F ^ n` vanish whenever `[n]_q! = 0`, which are all weight modules when `q` is not a root of
unity, it intertwines the coproduct with the opposite coproduct; followed by the flip of the two
tensor factors it is then the braiding.

See more: egno-tensor-categories p.217
Convention: `s` is the chosen square root of `q`; `q ^ (H ⊗ H / 2)` multiplies a pair of weight vectors of weights `i`, `j` by `s ^ (i * j)`; the sum runs over `n` below the dimension of `X`, beyond which `E ^ n = 0`; terms whose quantum factorial vanishes are omitted: none unless `q` is a root of unity. -/
def rMatrix (X Y : WeightModuleB (s ^ 2)) : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k :=
  cartan X Y * theta X Y

/-- The matrix of the braiding `X ⊗ Y → Y ⊗ X`: the R-matrix followed by the flip of the two
tensor factors. -/
def braidingMatrix (X Y : WeightModuleB (s ^ 2)) : Matrix (Y.ι × X.ι) (X.ι × Y.ι) k :=
  (rMatrix X Y).submatrix Prod.swap id

/-- The matrix of the inverse braiding `Y ⊗ X → X ⊗ Y`: the flip followed by the inverse of the
R-matrix. -/
noncomputable def braidingInvMatrix (X Y : WeightModuleB (s ^ 2)) :
    Matrix (X.ι × Y.ι) (Y.ι × X.ι) k :=
  ((rMatrix X Y)⁻¹).submatrix id Prod.swap

end WeightModuleB

end QuantumSl2
