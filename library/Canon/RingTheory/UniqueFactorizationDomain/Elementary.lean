import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Content

variable {α : Type*}

/-- `m` is a common multiple of `a` and `b` (for Shoup, of two polynomials over a field):
`a ∣ m` and `b ∣ m`. The zero element is a common multiple of any two elements.
See more: shoup-computational-intro, §16.3, unnumbered (definition of common multiple of
polynomials).
Catalogue: nt-def-common-multiple-2. -/
def IsCommonMultiple [CommMonoid α] (a b m : α) : Prop :=
  a ∣ m ∧ b ∣ m

/-- `m` is a least common multiple of the family `(aᵢ)_{i ∈ ι}`: every `aᵢ` divides `m`, and `m`
divides every common multiple of the `aᵢ`. Shoup states it for finitely many elements
`a₁, …, a_k` of an integral domain `D` (the case `ι = Fin k`, `α = D`); a least common multiple
need not exist and is unique only up to associates. The empty family has exactly the units as
least common multiples.
See more: shoup-computational-intro, §16.9, unnumbered, prose (least common multiple in an integral
domain).
Catalogue: nt-def-least-common-multiple-2. -/
def IsLeastCommonMultiple [CommMonoid α] {ι : Type*} (a : ι → α) (m : α) : Prop :=
  (∀ i, a i ∣ m) ∧ ∀ n, (∀ i, a i ∣ n) → m ∣ n

/-- Unfolding `IsCommonMultiple`: `m` is a common multiple of `a` and `b` iff `a ∣ m` and `b ∣ m`.
See more: shoup-computational-intro, §16.3, unnumbered (definition of common multiple of
polynomials).
Catalogue: nt-def-common-multiple-2. -/
@[simp]
theorem isCommonMultiple_iff [CommMonoid α] {a b m : α} :
    IsCommonMultiple a b m ↔ a ∣ m ∧ b ∣ m :=
  Iff.rfl

/-- Unfolding `IsLeastCommonMultiple`: `m` is a least common multiple of `(aᵢ)` iff every `aᵢ`
divides `m` and `m` divides every common multiple of the `aᵢ`.
See more: shoup-computational-intro, §16.9, unnumbered, prose (least common multiple in an integral
domain).
Catalogue: nt-def-least-common-multiple-2. -/
@[simp]
theorem isLeastCommonMultiple_iff [CommMonoid α] {ι : Type*} {a : ι → α} {m : α} :
    IsLeastCommonMultiple a m ↔ (∀ i, a i ∣ m) ∧ ∀ n, (∀ i, a i ∣ n) → m ∣ n :=
  Iff.rfl
