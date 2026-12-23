import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tracial states on the inductive limit of a sequence of C*-algebras

A tower of finite-dimensional C*-algebras is given by its stages `A 0 → A 1 → A 2 → ⋯`, and a
tracial state on its inductive limit by the restrictions to the stages.  The tracial states form a
convex set; the extreme ones are those that are no proper convex combination of two others.

## Main definitions

* `Published2.LimitTrace.IsTracialState ι τ`: the functionals `τ n` on the stages form a tracial
  state on the inductive limit.
* `Published2.LimitTrace.IsExtremeTracialState ι τ`: this tracial state is extreme.
-/

open scoped ComplexOrder

namespace Published2.LimitTrace

variable {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, StarRing (A n)] [∀ n, Algebra ℂ (A n)]

/-- The linear functionals `τ n` form a **tracial state on the inductive limit** of the sequence
`A 0 → A 1 → A 2 → ⋯` of unital C*-algebras with the unital `*`-homomorphisms `ι n`: every `τ n` is
positive, takes the value `1` at the unit and satisfies `τ n (a b) = τ n (b a)`, and `τ n` is the
restriction of `τ (n + 1)` along `ι n`.

The definition needs no norm and makes sense for unital complex `*`-algebras.

See more: standard notion (Goodman, de la Harpe, Jones, Coxeter Graphs and Towers of Algebras) -/
structure IsTracialState (ι : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (τ : ∀ n, A n →ₗ[ℂ] ℂ) : Prop where
  /-- The functionals are positive. -/
  nonneg : ∀ n a, 0 ≤ τ n (star a * a)
  /-- The functionals are normalised. -/
  map_one : ∀ n, τ n 1 = 1
  /-- The functionals are traces. -/
  map_mul_comm : ∀ n a b, τ n (a * b) = τ n (b * a)
  /-- The functionals are compatible. -/
  map_next : ∀ n a, τ (n + 1) (ι n a) = τ n a

/-- The functionals `τ n` form an **extreme tracial state on the inductive limit** of the sequence
`A 0 → A 1 → A 2 → ⋯`: an extreme point of the convex set of its tracial states.

See more: standard notion (Goodman, de la Harpe, Jones, Coxeter Graphs and Towers of Algebras) -/
def IsExtremeTracialState (ι : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (τ : ∀ n, A n →ₗ[ℂ] ℂ) : Prop :=
  τ ∈ Set.extremePoints ℝ {σ | IsTracialState ι σ}

end Published2.LimitTrace
