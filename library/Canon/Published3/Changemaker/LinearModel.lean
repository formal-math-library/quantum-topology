import Canon.Published3.Changemaker.LinearLattice
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Lattices of integer vectors that are sums of linear lattices

The orthogonal complement of an integer vector `σ` is a lattice of integer vectors.  Greene's
classification of the changemakers whose complement is a linear lattice, or a sum of linear
lattices, reads the vectors of this lattice through such an identification.

## Main definition

* `Published3.LinearModel L`: an isometry of the lattice `L` with a sum of linear lattices.
-/

namespace Published3

open Matrix

/-- An **identification of a lattice `L` of integer vectors with a sum of linear lattices**: linear
lattices `L₁, …, L_m`, given by their weights, and an isomorphism of `L` with `⨁ L_k` that carries
the scalar product of `L` to the inner product of the sum.  For `L` the orthogonal complement of a
changemaker, the vectors of the standard basis become, up to sign, the classes of intervals.

See more: greene-lens-space-realization p.20
Convention: the data of an isomorphism are kept, and not only its existence; `L` is any group of integer vectors with the standard scalar product; summands without generators are allowed and contribute nothing. -/
structure LinearModel {κ : Type*} [Fintype κ] (L : Submodule ℤ (κ → ℤ)) where
  /-- The number `m` of summands. -/
  summands : ℕ
  /-- The number of generators of a summand. -/
  rank : Fin summands → ℕ
  /-- The weights of a summand, the norms of its generators. -/
  weight : (k : Fin summands) → Fin (rank k) → ℤ
  /-- The weights are at least two. -/
  two_le_weight : ∀ k i, 2 ≤ weight k i
  /-- The isomorphism with the sum of the linear lattices. -/
  toLinearEquiv : L ≃ₗ[ℤ] ((Σ k, Fin (rank k)) → ℤ)
  /-- The isomorphism carries the scalar product to the inner product of the sum. -/
  inner_eq : ∀ x y : L, toLinearEquiv x ⬝ᵥ linearLatticeSum weight *ᵥ toLinearEquiv y =
    (x : κ → ℤ) ⬝ᵥ (y : κ → ℤ)

end Published3
