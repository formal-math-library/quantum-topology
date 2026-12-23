import Mathlib.Data.PNat.Notation
import Mathlib.SetTheory.Cardinal.Order

universe u

namespace Set

variable {α : Type*}

/-- A set `s` is countably infinite if there is a bijection `f` from the positive integers onto
it; its elements can then be enumerated as `x₁, x₂, x₃, …` with `xᵢ := f(i)`.
The positive integers are Mathlib's `ℕ+`; the bijection is an `Equiv` onto the subtype `↥s`.
The empty set and finite sets are not countably infinite.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Appendix A3,
unnumbered definition (p. 562).
Catalogue: nt-def-countably-infinite-set. -/
def CountablyInfinite (s : Set α) : Prop :=
  Nonempty (ℕ+ ≃ s)

end Set

namespace Cardinal

open scoped Cardinal

/-- A cardinal `κ` is *strongly inaccessible* (in Poonen's sense) if
(1) `2 ^ λ < κ` for every cardinal `λ < κ` (Mathlib's `IsStrongPrelimit κ`), and
(2) whenever `(λᵢ)_{i ∈ I}` is a family of cardinals indexed by a set `I` with `#I < κ` and
`λᵢ < κ` for every `i`, the sum `Σ_{i ∈ I} λᵢ` is `< κ`.
The index set `I` ranges over the types of the universe of `κ`. No uncountability is required:
`0` and `ℵ₀` are the two smallest strongly inaccessible cardinals in this sense, and above `ℵ₀`
the notion agrees with Mathlib's `Cardinal.IsInaccessible`.
Original citation: Poonen, Rational Points on Varieties.
See more: Lurie, Kerodon, Definition 4.7.3.20.
Catalogue: nt-def-strongly-inaccessible-cardinal. -/
structure IsStronglyInaccessible (κ : Cardinal.{u}) : Prop where
  /-- Clause (1): `κ` is closed under `λ ↦ 2 ^ λ`. -/
  protected isStrongPrelimit : IsStrongPrelimit κ
  /-- Clause (2): a sum of fewer than `κ` cardinals, each smaller than `κ`, is smaller than `κ`. -/
  sum_lt : ∀ (ι : Type u) (f : ι → Cardinal.{u}), #ι < κ → (∀ i, f i < κ) → sum f < κ

end Cardinal
