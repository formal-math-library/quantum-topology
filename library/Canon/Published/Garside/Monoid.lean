import Canon.Published3.Garside.GarsideMonoid
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Divisibility.Basic

/-!
# Right LCM monoids and greedy normal forms

In a monoid, `a ∣ b` means that `b = a * c` for some `c`: then `a` is a left divisor of `b`, and
`b` is a right multiple of `a`.

In a right LCM monoid two elements with a common right multiple have a least one. Garside monoids
and free monoids are examples. Every element of a Garside monoid is a product of divisors of the
Garside element, each of which is taken as large as possible; this is its normal form.

## Main definitions

* `Published.Garside.IsRightLCMMonoid M`: the monoid `M` is left cancellative, and two elements
  with a common right multiple have a least one.
* `Published.Garside.IsNormalForm Δ l`: the list `l` is in normal form with respect to the Garside
  element `Δ`.
-/

namespace Published.Garside

variable {M : Type*} [Monoid M]

/-- A right LCM monoid: a left cancellative monoid in which any two elements `a` and `b` that have
a common right multiple also have a least one, a common right multiple `m` that is a left divisor
of every common right multiple of `a` and `b`.

See more: standard textbooks -/
structure IsRightLCMMonoid (M : Type*) [Monoid M] : Prop where
  /-- The monoid is left cancellative. -/
  left_cancel (a b c : M) : a * b = a * c → b = c
  /-- Two elements with a common right multiple have a least common right multiple. -/
  exists_lcm (a b c : M) : a ∣ c → b ∣ c →
    ∃ m : M, a ∣ m ∧ b ∣ m ∧ ∀ d : M, a ∣ d → b ∣ d → m ∣ d

/-- The list `l = [a₁, …, aₖ]` of elements of a Garside monoid is in **normal form** with respect to
the Garside element `Δ`: every entry `aᵢ` is the greatest common left divisor of `Δ` and the product
`aᵢ * aᵢ₊₁ * ⋯ * aₖ` of the entries from `aᵢ` on.

See more: paris-braid-groups-artin p.25
Convention: as in the displayed condition of the source, entries may be equal to `1`; these can only stand at the end, and every element is the product of exactly one list in normal form without them. -/
structure IsNormalForm (Δ : M) (l : List M) : Prop where
  /-- The monoid is a Garside monoid. -/
  isGarsideMonoid : Published3.IsGarsideMonoid M
  /-- The element `Δ` is a Garside element. -/
  isGarsideElement : Published3.IsGarsideElement Δ
  /-- Every entry is a greatest common left divisor. -/
  isGreatest (i : ℕ) (hi : i < l.length) : l[i] ∣ Δ ∧ l[i] ∣ (l.drop i).prod ∧
    ∀ x : M, x ∣ Δ → x ∣ (l.drop i).prod → x ∣ l[i]

end Published.Garside
