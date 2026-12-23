/-
Matrix representations of an algebra over a field.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix representations of an algebra

For an algebra `R` over a field `k`, a `k`-representation of dimension `n` is an algebra
homomorphism `ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k`; it acts on column vectors `Fin n → k` by
`Matrix.mulVec`.  This file defines irreducibility and equivalence of such representations and the
relation "`ρ` has central character `τ`".
-/

namespace MatrixRep

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- A matrix representation `ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k` is irreducible if `n > 0` and
the only subspaces of the space `Fin n → k` of column vectors that are mapped into themselves by
all the matrices `ρ a` are the zero subspace and the whole space.

See more: fkl-unicity p.5 -/
def IsIrreducible {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : Prop :=
  0 < n ∧ ∀ W : Submodule k (Fin n → k),
    (∀ a : R, ∀ v ∈ W, (ρ a).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Two matrix representations of the same dimension are equivalent if they are conjugate by an
invertible matrix: `ρ₁ a = x * ρ₂ a * x⁻¹` for all `a`.

See more: fkl-unicity p.5 -/
def IsEquivalent {n : ℕ} (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ x : GL (Fin n) k, ∀ a : R,
    ρ₁ a = (x : Matrix (Fin n) (Fin n) k) * ρ₂ a * ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)

/-- A matrix representation `ρ` has central character `τ`, an algebra homomorphism from the centre
of `R` to `k`, if every central element `z` acts as the scalar matrix `τ z`.

See more: fkl-unicity p.6 -/
def HasCentralCharacter {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (τ : Subalgebra.center k R →ₐ[k] k) : Prop :=
  ∀ z : Subalgebra.center k R, ρ (z : R) = τ z • (1 : Matrix (Fin n) (Fin n) k)

end MatrixRep
