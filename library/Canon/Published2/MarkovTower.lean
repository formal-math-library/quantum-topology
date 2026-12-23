/-
Markov towers: towers of algebras with conditional expectations and Jones projections.
-/
import Canon.Published.Subfactor.JonesSequence
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Markov towers

The basic construction, iterated, gives from an inclusion of algebras with a conditional expectation
an increasing sequence of algebras with conditional expectations and Jones projections. The
properties that such a tower has are axioms here.

## Main definitions

* `Published2.IsMarkovTower M E e τ`: the algebras `M 0 ⊆ M 1 ⊆ ⋯` form a Markov tower with the
  conditional expectations `E n`, the Jones projections `e n` and the parameter `τ`.
* `Published2.IsTracialMarkovTower M tr E e τ`: the algebras have finite dimension as well, and the
  conditional expectations preserve the trace `tr`.
-/

namespace Published2

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A **Markov tower**; no trace is part of it. It consists of star-subalgebras `M 0 ⊆ M 1 ⊆ ⋯` of
one star-algebra, a faithful conditional expectation `E n` of `M (n + 1)` onto `M n` and a Jones
projection `e n` in `M (n + 2)`, for every `n`.

The projections satisfy the Temperley–Lieb–Jones relations with a parameter `τ > 0`. Further
`e n * x * e n = E n x * e n` for `x` in `M (n + 1)`, the expectation of `e n` in `M (n + 1)` is
`τ`, and `M (n + 2) * e n = M (n + 1) * e n`.

See more: chen-standard-lambda-lattices p.7 ; chen-standard-lambda-lattices p.6
See more: jones-penneys-embedding-theorem-finite p.5
Convention: `τ` is `d⁻²` for the modulus `d` of the sources, and `E n` and `e n` have the index `n + 1` there. The algebras are any star-algebras, whose positive elements are the sums of elements `star y * y`; the first source has von Neumann algebras of finite dimension, the second has the towers of basic constructions. -/
structure IsMarkovTower (M : ℕ → StarSubalgebra ℂ 𝔄) (E : ∀ n, M (n + 1) →ₗ[ℂ] M n)
    (e : ∀ n, M (n + 2)) (τ : ℝ) : Prop where
  /-- The algebras increase. -/
  le_succ : ∀ n, M n ≤ M (n + 1)
  /-- The expectation onto `M n` fixes the elements of `M n`. -/
  apply_of_mem : ∀ n (x : M (n + 1)), (x : 𝔄) ∈ M n → (E n x : 𝔄) = x
  /-- The expectation onto `M n` is a map of bimodules over `M n`. -/
  apply_mul_mul : ∀ n (a b : M n) (x y : M (n + 1)), (y : 𝔄) = a * x * b → E n y = a * E n x * b
  /-- The expectation is positive. -/
  apply_nonneg : ∀ n (x : M (n + 1)),
    E n (star x * x) ∈ AddSubmonoid.closure (Set.range fun y : M n => star y * y)
  /-- The expectation is faithful. -/
  eq_zero_of_apply : ∀ n (x : M (n + 1)), E n (star x * x) = 0 → x = 0
  /-- The parameter is positive. -/
  pos : 0 < τ
  /-- The Jones projections are projections. -/
  isStarProjection : ∀ n, IsStarProjection (e n)
  /-- The Jones projections satisfy the Temperley–Lieb–Jones relations. -/
  isJonesSequence : Published.Subfactor.IsJonesSequence (τ : ℂ) fun n => (e n : 𝔄)
  /-- The Jones projections implement the conditional expectations. -/
  mul_mul : ∀ n (x : M (n + 1)), (e n : 𝔄) * x * e n = E n x * e n
  /-- The expectation of the Jones projection `e n` in `M (n + 1)` is `τ`. -/
  apply_e : ∀ n, E (n + 1) (e n) = (τ : ℂ) • 1
  /-- The pull-down property. -/
  pull_down : ∀ n (x : M (n + 2)), ∃ y : M (n + 1), (x : 𝔄) * e n = y * e n

/-- A **tracial Markov tower**: a Markov tower of algebras of finite dimension with a faithful
unital trace on their union that the conditional expectations preserve.

See more: chen-standard-lambda-lattices p.76 ; chen-standard-lambda-lattices p.6
Convention: the trace is a functional on the large algebra, of which only the values on the algebras of the tower count; the algebras carry no norm, since the faithful trace makes them C*-algebras for exactly one norm. -/
structure IsTracialMarkovTower (M : ℕ → StarSubalgebra ℂ 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ)
    (E : ∀ n, M (n + 1) →ₗ[ℂ] M n) (e : ∀ n, M (n + 2)) (τ : ℝ) : Prop
    extends IsMarkovTower M E e τ where
  /-- The algebras have finite dimension. -/
  finiteDimensional : ∀ n, FiniteDimensional ℂ (M n)
  /-- The trace takes the value one at the unit. -/
  tr_one : tr 1 = 1
  /-- The trace property. -/
  tr_mul_comm : ∀ n (x y : M n), tr (x * y) = tr (y * x)
  /-- The trace is positive and faithful. -/
  tr_star_mul_self_pos : ∀ n (x : M n), x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r
  /-- The conditional expectations preserve the trace. -/
  tr_apply : ∀ n (x : M (n + 1)), tr (E n x) = tr x

end Published2
