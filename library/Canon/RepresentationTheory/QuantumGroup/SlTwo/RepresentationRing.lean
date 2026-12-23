import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The representation ring of quantum `sl₂`

The representation ring `R_A` of the quantized enveloping algebra `U_h(sl₂)` with coefficients in
a commutative ring `A` has the classes `V_n`, `n ≥ 0`, of the irreducible representations of rank
`n + 1` as a basis over `A`, and they multiply as the tensor products decompose:
`V_m V_n = V_{|m-n|} + V_{|m-n|+2} + ⋯ + V_{m+n}`.  This file says when an algebra with a family
of elements is this ring.
-/

namespace QuantumSl2

/-- An `A`-algebra `R` with elements `V n`, `n ≥ 0`, is *the representation ring* `R_A` of
`U_h(sl₂)` when `R` is free as an `A`-module with basis the `V n`, and the product of two basis
elements is given by the Clebsch–Gordan rule
`V m * V n = V |m - n| + V (|m - n| + 2) + ⋯ + V (m + n)`, a sum of `min m n + 1` terms.  The
product of `R` is then determined, being `A`-bilinear; `V n` stands for the irreducible
representation of rank `n + 1`.  Such a pair `(R, V)` exists and is unique up to a unique
isomorphism, so that this describes one algebra.  The free module on the `V n` with the product that
the tensor product of representations induces is such a pair, by the theorem
`ComparisonTheorems.RepresentationRing.isRepresentationRing_of_tensorProduct`.

See more: standard textbooks -/
structure IsRepresentationRing (A : Type*) {R : Type*} [CommRing A] [Ring R] [Algebra A R]
    (V : ℕ → R) : Prop where
  /-- The `V n` are linearly independent over `A`. -/
  linearIndependent : LinearIndependent A V
  /-- The `V n` span `R` over `A`. -/
  span_range : Submodule.span A (Set.range V) = ⊤
  /-- The product of two basis elements:
  `V_m V_n = V_{|m-n|} + V_{|m-n|+2} + ⋯ + V_{m+n}`. -/
  mul (m n : ℕ) : V m * V n = ∑ j ∈ Finset.range (min m n + 1), V (Nat.dist m n + 2 * j)

end QuantumSl2
