/-
The filtration of a group algebra that a series of subgroups induces.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Filtered group algebras

A descending series of subgroups of a group gives a weight to every element `g - 1` of the group
algebra, and the weights of the factors of a product are added.  The elements of weight at least `i`
form the terms of a filtration by ideals.  For the lower central series these are the powers of the
augmentation ideal.

## Main definition

* `Published3.groupAlgebraFiltration k F i`: the `i`-th term of the filtration of the group algebra
  induced by the series of subgroups `F`.
-/

namespace Published3

/-- The *filtration of the group algebra* `k[G]` induced by a series `F 1, F 2, …` of subgroups of
`G`.  Its `i`-th term is the `k`-submodule spanned by the products `(g₁ - 1) ⋯ (g_r - 1)`, where
each `g_j` lies in a subgroup `F (m_j)` with `m_j ≥ 1` and the sum of the indices `m_j` is at least
`i`.  A product is given by the list of the pairs `(m_j, g_j)`; the empty product is `1`.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1
Convention: the sequence of subgroups is arbitrary, where the source has a descending one that starts with `G` and satisfies `[F i, F j] ⊆ F (i + j)`; its value at `0` is not used. -/
noncomputable def groupAlgebraFiltration (k : Type*) [CommRing k] {G : Type*} [Group G]
    (F : ℕ → Subgroup G) (i : ℕ) : Submodule k (MonoidAlgebra k G) :=
  Submodule.span k {x | ∃ l : List (ℕ × G), (∀ p ∈ l, 1 ≤ p.1 ∧ p.2 ∈ F p.1) ∧
    i ≤ (l.map Prod.fst).sum ∧ x = (l.map fun p => MonoidAlgebra.of k G p.2 - 1).prod}

end Published3
