import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Set.Defs

/-!
# Heads and tails of the elements of a monoid

Let `S` be a set of elements of a monoid, called simple. The head of an element is the greatest
simple element that divides it on the left, and the tail is what remains when the head is cut off.
Cutting off heads again and again gives the greedy normal form, in a Garside monoid with the
divisors of a Garside element as simple elements. The right head is the greatest simple element that
divides on the right.

## Main definitions

* `Published3.IsHead S s x`: the simple element `s` is the head of `x`.
* `Published3.IsTail S y x`: the element `y` is a tail of `x`.
* `Published3.IsRightHead S s x`: the simple element `s` is the right head of `x`.
-/

namespace Published3

variable {M : Type*} [Monoid M]

/-- The element `s` of the set `S` is a **head** of the element `x` of a monoid: it is the greatest
element of `S` that divides `x` on the left. That is, `x = s * y` for some `y`, and every element
of `S` that divides `x` on the left divides `s` on the left.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel 2015, Foundations of Garside Theory, Section IV.1) -/
structure IsHead (S : Set M) (s x : M) : Prop where
  /-- The head belongs to `S`. -/
  mem : s ∈ S
  /-- The head divides the element on the left. -/
  dvd : s ∣ x
  /-- The head is the greatest of these divisors. -/
  dvd_of_dvd : ∀ t ∈ S, t ∣ x → t ∣ s

/-- The element `y` is a **tail** of the element `x` of a monoid, for the set `S`: it remains when a
head is cut off, that is, `x = s * y` for a head `s` of `x`.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel 2015, Foundations of Garside Theory, Section IV.1) -/
def IsTail (S : Set M) (y x : M) : Prop :=
  ∃ s, IsHead S s x ∧ x = s * y

/-- The element `s` of the set `S` is a **right head** of the element `x` of a monoid: it is the
greatest element of `S` that divides `x` on the right. That is, `x = y * s` for some `y`, and every
element of `S` that divides `x` on the right divides `s` on the right.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel 2015, Foundations of Garside Theory, Section IV.1) -/
structure IsRightHead (S : Set M) (s x : M) : Prop where
  /-- The right head belongs to `S`. -/
  mem : s ∈ S
  /-- The right head divides the element on the right. -/
  exists_eq_mul : ∃ y, x = y * s
  /-- The right head is the greatest of these divisors. -/
  exists_eq_mul_of_eq_mul : ∀ t ∈ S, ∀ y, x = y * t → ∃ z, s = z * t

end Published3
