import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Feeds as lattice data

A feed, that is an integer matrix `ε` on a finite index set `I` with positive integer multipliers
`d`, can be encoded by a lattice with a basis indexed by `I`, a skew-symmetric rational form and
the multipliers, subject to `d_j (e_i, e_j) ∈ ℤ`; the matrix is then `ε_ij = d_j (e_i, e_j)`.
This file has the lattice data. The passage between feeds and lattice data is in
`Canon.Skein.Cluster.Ensemble.Lattice`.

## Main definition

* `ClusterAlgebra.FeedLattice I Λ`: lattice data of a feed with index set `I` on the group `Λ`.
-/

open Module

namespace ClusterAlgebra

/-- Lattice data of a feed with finite index set `I` on an abelian group `Λ`: a basis `e_i` of
`Λ` indexed by `I`, which makes `Λ` a free abelian group of finite rank, positive integer
multipliers `d_i`, and a skew-symmetric bilinear form on `Λ` with rational values such that
`d_j (e_i, e_j)` is an integer for all `i` and `j`.

See more: fock-goncharov-quantum-dilogarithm p.16
See more: fock-goncharov-quantum-dilogarithm p.16 -/
structure FeedLattice (I : Type*) [Finite I] (Λ : Type*) [AddCommGroup Λ] where
  /-- The basis `e_i` of the lattice. -/
  basis : Basis I ℤ Λ
  /-- The multipliers `d_i`. -/
  d : I → ℤ
  d_pos : ∀ i, 0 < d i
  /-- The form `(x, y)` on the lattice. -/
  form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℚ
  form_skew : ∀ x y, form x y = -form y x
  integral : ∀ i j, ∃ n : ℤ, (d j : ℚ) * form (basis i) (basis j) = n

end ClusterAlgebra
