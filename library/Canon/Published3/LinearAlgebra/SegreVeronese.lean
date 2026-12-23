/-
The Segre–Veronese map of a finite family of vector spaces.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic

/-!
# The Segre–Veronese map

The Segre map sends a family of vectors to their tensor product, and the Veronese map sends a vector
to a tensor power of it.  Together they embed a product of projective spaces in one projective
space.

## Main definitions

* `Published3.segreVeronese n v`: the coordinates of the tensor product of the powers `v g ^ ⊗ n g`.
-/

namespace Published3

/-- The **Segre–Veronese map**: it sends vectors `v g`, one in each of finitely many coordinate
spaces `σ g → K`, to the tensor product of the tensor powers `v g ^ ⊗ n g`.  This tensor has a
coordinate for every choice `f` of words, `n g` indices of the coordinates of `v g` for each `g`:
the product of the corresponding coordinates of the vectors.

See more: standard notion (Araujo–Massarenti–Rischter, On non-secant defectivity of Segre-Veronese varieties,
arXiv:1611.01674, Notation 2.2: Segre and Veronese maps; Ranganathan, Eight Weeks of Algebraic
Geometry)
Convention: the indices are ordered words, so a monomial appears once for each of its orderings. -/
def segreVeronese {G : Type*} [Fintype G] {σ : G → Type*} {K : Type*} [CommMonoid K] (n : G → ℕ)
    (v : ∀ g, σ g → K) (f : ∀ g, Fin (n g) → σ g) : K :=
  ∏ g, ∏ k, v g (f g k)

end Published3
