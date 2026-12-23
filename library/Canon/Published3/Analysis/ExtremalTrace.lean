import Mathlib.Analysis.Complex.Order

/-!
# Extremal traces

A tracial state of a complex `*`-algebra is extremal when it does not dominate any positive trace
but its own multiples. For a C*-algebra these are the tracial states whose representation generates
a factor.

## Main definition

* `Published3.IsExtremalTrace τ`: the functional `τ` is an extremal tracial state.
-/

open scoped ComplexOrder

namespace Published3

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The linear functional `τ` on the complex `*`-algebra `A` is an **extremal trace**: it is a
tracial state, that is `τ 1 = 1`, `τ (a b) = τ (b a)` and `τ (a* a) ≥ 0`, and every positive trace
`σ` on `A` that is dominated by `τ`, in the sense that `σ (a* a) ≤ τ (a* a)` for all `a`, is a
scalar multiple of `τ`.

See more: standard textbooks -/
def IsExtremalTrace (τ : A →ₗ[ℂ] ℂ) : Prop :=
  (τ 1 = 1 ∧ (∀ a b, τ (a * b) = τ (b * a)) ∧ ∀ a, 0 ≤ τ (star a * a)) ∧
    ∀ σ : A →ₗ[ℂ] ℂ, (∀ a b, σ (a * b) = σ (b * a)) → (∀ a, 0 ≤ σ (star a * a)) →
      (∀ a, σ (star a * a) ≤ τ (star a * a)) → ∃ c : ℂ, σ = c • τ

end Published3
