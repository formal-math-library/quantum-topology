/-
The basic notation of set theory.
-/
import Mathlib.Data.Set.Card

/-!
# Basic set-theoretic notation

The notation for sets that a text fixes at its outset: the empty set `∅`, membership `x ∈ A`,
inclusion `A ⊆ B` and proper inclusion `A ⊊ B`, the union `A ∪ B`, the intersection `A ∩ B`, the
difference `A \ B`, the number of elements `|A|` of a finite set, and the two forms of set-builder
notation, `{f(x) : x ∈ S}` and `{x ∈ S : P(x)}`. Mathlib has all of them; this file lists them in
one declaration, in this order.

## Main definitions

* `Set.IsProperSubset`: the relation `A ⊊ B`.
* `Set.basicNotation α β`: the ten notations, for sets of elements of `α` and maps from `α`
  to `β`.
-/

universe u v

namespace Set

/-- The set `A` is a proper subset of the set `B`, written `A ⊊ B`: it is a subset of `B`, that
is, every element of `A` is an element of `B`, and it is not equal to `B`. -/
def IsProperSubset {α : Type u} (A B : Set α) : Prop :=
  A ⊆ B ∧ A ≠ B

/-- The basic notation of set theory, for sets `A`, `B`, `S` of elements `x` of a type `α`, a
map `f` from `α` to a type `β` and a property `P` of the elements of `α`. The ten components
are, in this order:

1. `∅`, the empty set;
2. `x ∈ A`: the element `x` is a member of `A`;
3. `A ⊆ B`: the set `A` is a subset of `B`, where `A = B` is allowed;
4. `A ⊊ B`: the set `A` is a proper subset of `B`, that is, `A ⊆ B` and `A ≠ B`;
5. `A ∪ B`, the union of `A` and `B`;
6. `A ∩ B`, the intersection of `A` and `B`;
7. `A \ B`, the set of the elements of `A` that do not belong to `B`;
8. `|A|`, the number of elements of `A`;
9. `{f(x) : x ∈ S}`, the set of all values `f(x)` as `x` runs through `S`;
10. `{x ∈ S : P(x)}`, the set of the elements of `S` that satisfy `P`.

See more: shoup-computational-intro p.14
See more: shoup-computational-intro p.14
Convention: `|A|` is `0` when `A` is infinite, where the source does not use the notation. One declaration lists the ten notations as a tuple, in the order of the passage; the values `f(x)` lie in a second type `β`. -/
noncomputable def basicNotation (α : Type u) (β : Type v) :
    Set α × (α → Set α → Prop) × (Set α → Set α → Prop) × (Set α → Set α → Prop) ×
      (Set α → Set α → Set α) × (Set α → Set α → Set α) × (Set α → Set α → Set α) ×
      (Set α → ℕ) × ((α → β) → Set α → Set β) × ((α → Prop) → Set α → Set α) :=
  (∅,
    fun x A => x ∈ A,
    fun A B => A ⊆ B,
    fun A B => A.IsProperSubset B,
    fun A B => A ∪ B,
    fun A B => A ∩ B,
    fun A B => A \ B,
    fun A => A.ncard,
    fun f S => {y | ∃ x ∈ S, f x = y},
    fun P S => {x | x ∈ S ∧ P x})

end Set
