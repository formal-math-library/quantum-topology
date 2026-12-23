/-
How two intervals of a linear lattice can lie to each other.
-/
import Canon.Published3.Changemaker.LinearLattice

/-!
# The relations of two intervals of a linear lattice

Two intervals of generators of a linear lattice, or of a sum of linear lattices, can follow one
another, begin or end with the same generator, or be apart.  The product of their classes in the
lattice depends on this.

## Main definitions

* `Published3.ConsecutiveIntervals T T'`: one interval begins right after the end of the other.
* `Published3.IntervalsShareEndpoint T T'`: the intervals have the same first or last generator.
* `Published3.AbuttingIntervals T T'`: one of these two cases holds.
* `Published3.DistantIntervals T T'`: the intervals are apart.
-/

namespace Published3

variable {m : ℕ} {n : Fin m → ℕ}

/-- The set `T` consists of the generators `x_i, …, x_j` of the summand `L_s`, where `i ≤ j`. -/
def IsIntervalFromTo (T : Finset (Σ s, Fin (n s))) (s : Fin m) (i j : Fin (n s)) : Prop :=
  i ≤ j ∧ T = (Finset.Icc i j).map (Function.Embedding.sigmaMk s)
deriving Decidable

variable (T T' : Finset (Σ s, Fin (n s)))

/-- Two intervals of a linear lattice are **consecutive**, written `T † T'`, when one begins right
after the other ends: they are `{x_i, …, x_j}` and `{x_k, …, x_l}` with `i = l + 1` or `k = j + 1`.
In a sum of linear lattices they lie in the same summand.

See more: greene-lens-space-realization p.14
Convention: the source has i = k + 1 or l = j + 1, which differs from the form we formalise; its use of the word is the one here. -/
def ConsecutiveIntervals : Prop :=
  ∃ (s : Fin m) (i j k l : Fin (n s)), IsIntervalFromTo T s i j ∧ IsIntervalFromTo T' s k l ∧
    ((i : ℕ) = l + 1 ∨ (k : ℕ) = j + 1)
deriving Decidable

/-- Two distinct intervals of a linear lattice **share a common endpoint** when they begin or end
with the same generator: they are `{x_i, …, x_j}` and `{x_k, …, x_l}` with `i = k` or `j = l`.

See more: greene-lens-space-realization p.14 -/
def IntervalsShareEndpoint : Prop :=
  T ≠ T' ∧ ∃ (s : Fin m) (i j k l : Fin (n s)), IsIntervalFromTo T s i j ∧
    IsIntervalFromTo T' s k l ∧ (i = k ∨ j = l)
deriving Decidable

/-- Two distinct intervals of a linear lattice **abut** when they are consecutive or share a common
endpoint.

See more: greene-lens-space-realization p.14 -/
def AbuttingIntervals : Prop :=
  ConsecutiveIntervals T T' ∨ IntervalsShareEndpoint T T'
deriving Decidable

/-- Two intervals of a linear lattice are **distant** when at least one generator lies between them:
they are `{x_i, …, x_j}` and `{x_k, …, x_l}` with `k > j + 1` or `i > l + 1`.  Intervals in
different summands of a sum of linear lattices are distant as well.

See more: greene-lens-space-realization p.14 -/
def DistantIntervals : Prop :=
  ∃ (s t : Fin m) (i j : Fin (n s)) (k l : Fin (n t)), IsIntervalFromTo T s i j ∧
    IsIntervalFromTo T' t k l ∧ (s = t → (k : ℕ) > j + 1 ∨ (i : ℕ) > l + 1)
deriving Decidable

end Published3
