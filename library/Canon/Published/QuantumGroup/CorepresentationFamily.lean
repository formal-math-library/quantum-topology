/-
Inequivalent irreducible corepresentations of a compact quantum group, and direct sums of them.
-/
import Canon.QuantumGroup.Woronowicz
import Mathlib.Data.Matrix.Block

/-!
# Families of corepresentations of a compact quantum group

Every unitary corepresentation of a compact quantum group on a finite-dimensional Hilbert space is
a direct sum of irreducible ones, and one wants to name the summands: one fixes a family of
irreducible corepresentations, no two of them equivalent, and writes a given corepresentation as a
direct sum of members of the family.  A corepresentation on a Hilbert space with an orthonormal
basis is a unitary matrix over the C*-algebra of the quantum group.

## Main definitions

* `Published.QuantumGroup.IsUnitarilyEquivalent v w`: a unitary intertwines `v` and `w`.
* `Published.QuantumGroup.IsInequivalentIrreducible Δ u`: the members of the family `u` are
  irreducible unitary corepresentations, and no two of them are equivalent.
* `Published.QuantumGroup.IsDirectSumOf u v`: `v` is equivalent to a finite direct sum of members
  of the family `u`.
-/

noncomputable section

universe u

namespace Published.QuantumGroup

open CompactMatrixQuantumGroup

variable {A : Type u} [CStarAlgebra A]

/-- Two unitary corepresentations, given by square matrices `v` and `w` over `A`, are *unitarily
equivalent* when there is a unitary complex matrix `T` with `(T ⊗ 1) v = w (T ⊗ 1)`.

See more: bdv-ergodic-coactions-with p.6
Convention: the Hilbert spaces are finite-dimensional, with orthonormal bases indexed by arbitrary finite types; the predicate is stated for all square matrices and used for unitary corepresentations. -/
def IsUnitarilyEquivalent {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : Matrix I I A) (w : Matrix J J A) : Prop :=
  ∃ T : Matrix J I ℂ, T.conjTranspose * T = 1 ∧ T * T.conjTranspose = 1 ∧
    T.map (algebraMap ℂ A) * v = w * T.map (algebraMap ℂ A)

variable {ι : Type*} {d : ι → ℕ}

/-- The family `u` consists of *mutually inequivalent irreducible corepresentations* of the quantum
group `(A, Δ)`: each member is a unitary corepresentation and is irreducible, and two members with
different indices are not unitarily equivalent.

See more: bdv-ergodic-coactions-with p.16
See more: bdv-ergodic-coactions-with p.6
Convention: the zero-dimensional corepresentation is not irreducible; the family need not contain every irreducible corepresentation up to equivalence. -/
structure IsInequivalentIrreducible (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (u : ∀ i, Matrix (Fin (d i)) (Fin (d i)) A) : Prop where
  /-- The members are unitary corepresentations. -/
  isUnitaryCorepMatrix : ∀ i, IsUnitaryCorepMatrix Δ (u i)
  /-- The members are irreducible. -/
  isIrreducibleMatrix : ∀ i, IsIrreducibleMatrix (u i)
  /-- Two different members are not equivalent. -/
  not_isUnitarilyEquivalent : Pairwise fun i j => ¬IsUnitarilyEquivalent (u i) (u j)

/-- The unitary corepresentation `v` decomposes as a *direct sum of members of the family* `u` of
unitary corepresentations: there are finitely many indices `i₁, …, i_N`, repetitions allowed, such
that `v` is unitarily equivalent to the block diagonal matrix `u_{i₁} ⊕ ⋯ ⊕ u_{i_N}`.

See more: bdv-ergodic-coactions-with p.6
Convention: only finite-dimensional corepresentations are considered, so the sum is finite; the empty sum is the zero-dimensional corepresentation. -/
def IsDirectSumOf (u : ∀ i, Matrix (Fin (d i)) (Fin (d i)) A) {m : ℕ}
    (v : Matrix (Fin m) (Fin m) A) : Prop :=
  ∃ (N : ℕ) (f : Fin N → ι), IsUnitarilyEquivalent (Matrix.blockDiagonal' fun k => u (f k)) v

end Published.QuantumGroup

end
