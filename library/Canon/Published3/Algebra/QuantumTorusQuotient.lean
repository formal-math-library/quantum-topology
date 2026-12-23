/-
Quotients of quantum tori at roots of unity.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Quantum tori at roots of unity and their quotients

The monomials of a quantum torus form a basis indexed by a lattice.  A product of two monomials is a
scalar multiple of a third one, and two monomials commute up to a scalar.  If these last scalars are
roots of unity of bounded order, high powers of the monomials are central, and the algebra has
representations of finite dimension.  In the image of such a representation the monomials still
multiply in the same way, but they are no longer linearly independent.

## Main definition

* `Published3.IsQuantumTorusQuotient K N e`: the family `e`, indexed by a lattice, presents an
  algebra as a quotient of a quantum torus whose monomials commute up to `N`-th roots of unity.
-/

namespace Published3

/-- The family `e`, indexed by the lattice `Λ`, makes the algebra `A` over `K` a *quotient of a
quantum torus at `N`-th roots of unity*: the elements `e a` span `A`, the product of `e a` and `e b`
is an invertible multiple of `e (a + b)`, and `e a` and `e b` commute up to an `N`-th root of unity.

If the elements `e a` are linearly independent, this is the quantum torus itself, with one parameter
for each pair of generators of the lattice: the group algebra of `Λ` twisted by a cocycle.

See more: standard textbooks
Convention: `Λ` may be any additive commutative group; for `N = 0` every invertible scalar counts as an `N`-th root of unity, and the quantum torus is a general one. -/
structure IsQuantumTorusQuotient (K : Type*) [CommRing K] {Λ A : Type*} [AddCommGroup Λ] [Ring A]
    [Algebra K A] (N : ℕ) (e : Λ → A) : Prop where
  /-- The elements span the algebra. -/
  span_eq_top : Submodule.span K (Set.range e) = ⊤
  /-- The elements multiply up to invertible scalars. -/
  exists_mul_eq (a b : Λ) : ∃ c : Kˣ, e a * e b = c • e (a + b)
  /-- The elements commute up to `N`-th roots of unity. -/
  exists_mul_comm (a b : Λ) : ∃ ζ ∈ rootsOfUnity N K, e a * e b = ζ • (e b * e a)

end Published3
