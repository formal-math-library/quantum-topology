/-
Changemakers and the standard basis of a changemaker lattice.
-/
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Changemakers

Coins with the values `1 = σ₀ ≤ σ₁ ≤ ⋯ ≤ σₙ` are a changemaker if they give exact change for every
amount up to their total value.  The integer vectors that are orthogonal to a changemaker `σ` form a
changemaker lattice.  Its standard basis `v₁, …, vₙ` changes each coin `σⱼ` into smaller coins, with
large coins preferred.

## Main definitions

* `Published3.IsChangemaker σ`: the vector `σ` is a changemaker.
* `Published3.Changemaker.IsTight σ j`: the coin `σⱼ` is one more than the sum of the smaller coins.
* `Published3.Changemaker.changeSet σ j`: the smaller coins that make up `σⱼ`.
* `Published3.Changemaker.standardVector σ j`: the vector `vⱼ`.
* `Published3.Changemaker.standardBasis σ`: the standard basis `v₁, …, vₙ`.
* `Published3.Changemaker.IsGappy σ j`, `Published3.Changemaker.IsJustRight σ j`: the two kinds of
  vectors `vⱼ` that are not tight.
-/

namespace Published3

variable {n : ℕ}

/-- The integer vector `σ = (σ₀, …, σₙ)` is a **changemaker**: `1 = σ₀ ≤ σ₁ ≤ ⋯ ≤ σₙ`, and every
integer `k` with `0 ≤ k ≤ σ₀ + ⋯ + σₙ` is the sum of the entries `σᵢ` over some set `A` of indices.

See more: greene-lens-space-realization p.5 -/
structure IsChangemaker (σ : Fin (n + 1) → ℤ) : Prop where
  /-- The first entry is `1`. -/
  zero_eq : σ 0 = 1
  /-- The entries increase weakly. -/
  monotone : Monotone σ
  /-- Every amount up to the total is a sum of entries. -/
  exists_sum_eq : ∀ k, 0 ≤ k → k ≤ ∑ i, σ i → ∃ A : Finset (Fin (n + 1)), ∑ i ∈ A, σ i = k

namespace Changemaker

/-- The index `j` of the changemaker `σ`, or the vector `vⱼ` of the standard basis, is **tight**:
`σⱼ = 1 + σ₀ + ⋯ + σⱼ₋₁`.

See more: greene-lens-space-realization p.18
Convention: the source has `1 ≤ j`; the index `0` of a changemaker satisfies the equation. -/
def IsTight (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Prop :=
  σ j = 1 + ∑ i ∈ Finset.Iio j, σ i

instance IsTight.instDecidable (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Decidable (IsTight σ j) :=
  inferInstanceAs (Decidable (_ = _))

/-- The set of smaller coins that make up the coin `σⱼ`: among the sets `A` of indices less than `j`
with `∑ i ∈ A, σᵢ = σⱼ` the largest one, where `A'` is less than `A` if the largest index that lies
in only one of the two sets lies in `A`.

See more: greene-lens-space-realization p.18
Convention: if there is no such set, which for a changemaker and `1 ≤ j` means that `j` is tight, the value is the empty set. -/
def changeSet (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  ofColex (((Finset.Iio j).powerset.filter fun A => ∑ i ∈ A, σ i = σ j).sup toColex)

/-- The vector `vⱼ` of the **standard basis** of the lattice of the integer vectors orthogonal to
the changemaker `σ`, in the orthonormal basis `e₀, …, eₙ`. It is `-eⱼ + 2 e₀ + e₁ + ⋯ + eⱼ₋₁` if `j`
is tight, and otherwise `-eⱼ + ∑ i ∈ A, eᵢ`, for the set `A` of smaller coins that make up `σⱼ`.

See more: greene-lens-space-realization p.18
Convention: the source has `1 ≤ j`; here `v₀ = e₀`, which does not belong to the standard basis. -/
def standardVector (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  if IsTight σ j then -Pi.single j 1 + 2 • Pi.single 0 1 + ∑ i ∈ Finset.Ioo 0 j, Pi.single i 1
  else -Pi.single j 1 + ∑ i ∈ changeSet σ j, Pi.single i 1

/-- The **standard basis** `v₁, …, vₙ` of the lattice of the integer vectors orthogonal to the
changemaker `σ = (σ₀, …, σₙ)`.

See more: greene-lens-space-realization p.18
Convention: the indices are numbered from `0`, so the vector with the index `j` is `vⱼ₊₁`. -/
def standardBasis (σ : Fin (n + 1) → ℤ) (j : Fin n) : Fin (n + 1) → ℤ :=
  standardVector σ j.succ

/-- The vector `vⱼ = -eⱼ + ∑ i ∈ A, eᵢ` of the standard basis is **gappy**: it is not tight, and the
set `A` does not consist of consecutive integers.

See more: greene-lens-space-realization p.18 -/
def IsGappy (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Prop :=
  ¬ IsTight σ j ∧ ¬ (changeSet σ j : Set (Fin (n + 1))).OrdConnected

/-- The vector `vⱼ = -eⱼ + ∑ i ∈ A, eᵢ` of the standard basis is **just right**: it is not tight,
and the set `A` consists of consecutive integers.

See more: greene-lens-space-realization p.18 -/
def IsJustRight (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Prop :=
  ¬ IsTight σ j ∧ (changeSet σ j : Set (Fin (n + 1))).OrdConnected

end Changemaker

end Published3
