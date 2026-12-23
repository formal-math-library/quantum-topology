/-
Root systems together with a small orbit of weights, in coordinates.
-/
import Canon.Published2.ClassicalRoots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Root systems with a small orbit

In some root systems the Weyl group has an orbit of weights in which two distinct elements differ by
a root or are opposite. The definitions below describe such pairs `(R, X)` of a root system `R` and
an orbit `X` in coordinates, in a vector space with a symmetric bilinear form over a field of
characteristic zero, which `R` need not span. For the types `A`, `D` and `G₂` the orbit is that of
the first fundamental weight, and in rank one it is that of any multiple of a root.

## Main definitions

* `Published2.SmallOrbit.IsRankOne K R X`: the vectors `±α` and `±cα`.
* `Published2.SmallOrbit.IsTypeA B R X`: the differences `e_i - e_j` of the vertices of a regular
  simplex with centre zero, and these vertices `e_i`.
* `Published2.SmallOrbit.IsTypeD B R X`: the vectors `±e_i ± e_j` and `±e_i` of an orthogonal frame.
* `Published2.SmallOrbit.IsTypeG₂ B R X`: the root system of type `G₂` and its short roots.
-/

namespace Published2.SmallOrbit

open ClassicalRoots

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The set `R` is a root system of rank one, and `X` is the orbit of a nonzero multiple of a root
under its Weyl group: there are a vector `α ≠ 0` and a scalar `c ≠ 0` such that `R` consists of `α`
and `-α`, and `X` of `cα` and `-cα`.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Examples 21.4(1) and 21.20,
type A₁; Wikipedia, Root system) -/
@[nolint unusedArguments]
def IsRankOne [CharZero K] (R X : Set V) : Prop :=
  ∃ (α : V) (c : K), α ≠ 0 ∧ c ≠ 0 ∧ R = {α, -α} ∧ X = {c • α, -(c • α)}

variable {K}

/-- The set `R` is a root system of type `A_n` with `n ≥ 1`, and `X` is the orbit of its first
fundamental weight: there are vectors `e_0, …, e_n` of sum zero, any two of which have the same
product `c ≠ 0`, such that `R` consists of the differences `e_i - e_j` with `i ≠ j`, and `X` of the
vectors `e_i`.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Examples 21.4(1) and 21.8,
with the orbit of the weight ω₁; Kirillov, Introduction to Lie Groups and Lie Algebras) -/
@[nolint unusedArguments]
def IsTypeA [CharZero K] (B : LinearMap.BilinForm K V) (R X : Set V) : Prop :=
  ∃ (n : ℕ) (e : Fin (n + 1) → V) (c : K), 1 ≤ n ∧ c ≠ 0 ∧ ∑ i, e i = 0 ∧
    (∀ i j, i ≠ j → B (e i) (e j) = c) ∧ R = typeA e ∧ X = Set.range e

/-- The set `R` is a root system of type `D_n` with `n ≥ 3`, and `X` is the orbit of its first
fundamental weight: there are mutually orthogonal vectors `e_1, …, e_n` of the same square `a ≠ 0`
such that `R` consists of the vectors `±e_i ± e_j` with `i ≠ j`, and `X` of the vectors `±e_i`.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Example 20.13; Section 30.3,
with the orbit of the weight ω₁) -/
@[nolint unusedArguments]
def IsTypeD [CharZero K] (B : LinearMap.BilinForm K V) (R X : Set V) : Prop :=
  ∃ (n : ℕ) (e : Fin n → V) (a : K), 3 ≤ n ∧ a ≠ 0 ∧ (∀ i, B (e i) (e i) = a) ∧ B.iIsOrtho e ∧
    R = typeD e ∧ X = {x | ∃ i, ∃ s : ℤˣ, x = s • e i}

/-- The set `R` is a root system of type `G₂`, and `X` is the orbit of its first fundamental weight,
the set of its short roots: there are three vectors `e_i` of sum zero, any two of which have the
same product `c ≠ 0`, such that `X` consists of the differences `e_i - e_j` with `i ≠ j`, and `R` of
these and of the vectors `±(2e_i - e_j - e_k) = ±3e_i`.

Original citation: Bourbaki, Lie Groups and Lie Algebras.
See more: standard notion (Wikipedia, Root system, with the orbit of the weight ω₁) -/
@[nolint unusedArguments]
def IsTypeG₂ [CharZero K] (B : LinearMap.BilinForm K V) (R X : Set V) : Prop :=
  ∃ (e : Fin 3 → V) (c : K), c ≠ 0 ∧ ∑ i, e i = 0 ∧ (∀ i j, i ≠ j → B (e i) (e j) = c) ∧
    X = typeA e ∧ R = X ∪ {x | ∃ i, ∃ s : ℤˣ, x = s • (3 • e i)}

end Published2.SmallOrbit
