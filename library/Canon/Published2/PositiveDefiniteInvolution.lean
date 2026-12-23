import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic

/-!
# Positive definite involutions

In a star ring with a positive definite involution, such as a C*-algebra, a sum of elements of the
form `a⋆ a` vanishes only if every `a` does.

## Main definition

* `Published2.IsPositiveDefiniteInvolution A`
-/

namespace Published2

/-- The involution of the star ring `A` is **positive definite** (formally real): a finite sum
`∑ i, (a i)⋆ (a i)` is zero only if every `a i` is zero.

See more: standard textbooks -/
def IsPositiveDefiniteInvolution (A : Type*) [NonUnitalSemiring A] [StarRing A] : Prop :=
  ∀ (n : ℕ) (a : Fin n → A), ∑ i, star (a i) * a i = 0 → ∀ i, a i = 0

end Published2
