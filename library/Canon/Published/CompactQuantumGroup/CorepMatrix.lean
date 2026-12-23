import Canon.Analysis.CStarAlgebra.MinTensor
import Mathlib.Data.Matrix.Basic

/-!
# Corepresentation matrices

A finite-dimensional corepresentation of a comultiplication `Δ : A → A ⊗ A`, in a basis, is a square
matrix over `A` on whose entries `Δ` is the product of matrices.

## Main definitions

* `IsCorepMatrix Δ v`: `Δ v_ij = ∑ k, v_ik ⊗ v_kj`.
-/

open CStarMinTensor

universe u

namespace Published.CompactQuantumGroup

/-- The square matrix `v` over `A` is a corepresentation of `(A, Δ)`, not necessarily invertible or
unitary: `Δ v_ij = ∑ k, v_ik ⊗ v_kj` for all `i` and `j`.

See more: Woronowicz, Compact matrix pseudogroups (1987), Section 2 -/
def IsCorepMatrix {A : Type u} [CStarAlgebra A] (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    {ι : Type*} [Fintype ι] (v : Matrix ι ι A) : Prop :=
  ∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)

end Published.CompactQuantumGroup
