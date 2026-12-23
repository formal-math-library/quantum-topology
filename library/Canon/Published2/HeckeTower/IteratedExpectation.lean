/-
The conditional expectations over several strands in the tower of Hecke algebras of type A.
-/
import Canon.Published2.HeckeTower.ConditionalExpectation

/-!
# Conditional expectations over several strands

## Main definition

* `Published2.HeckeTower.iteratedExpectation a b z n k`: the conditional expectation from the Hecke
  algebra on `n + k` strands to the one on `n` strands.
-/

namespace Published2.HeckeTower

variable {R : Type*} [CommRing R]

/-- The **conditional expectation** `H_(n+k) → H_n` with parameter `z` of the tower of Hecke
algebras: the composite `H_(n+k) → H_(n+k-1) → ⋯ → H_n` of the conditional expectations that take
off one strand.

See more: standard textbooks -/
noncomputable def iteratedExpectation (a b z : R) (n : ℕ) :
    (k : ℕ) → HeckeAlgebraB R a b (n + k) →ₗ[R] HeckeAlgebraB R a b n
  | 0 => LinearMap.id
  | k + 1 => iteratedExpectation a b z n k ∘ₗ conditionalExpectation a b z (n + k)

end Published2.HeckeTower
