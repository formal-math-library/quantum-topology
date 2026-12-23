import Mathlib.Algebra.Divisibility.Basic

/-!
# Greedy multiplication of simple elements

In a Garside monoid, such as the monoid of positive braids, every element is a product of left
divisors of the Garside element `Δ`, the simple elements, and in the normal form each of them is as
large as possible. The algorithm of Thurston, ElRifai and Morton finds the normal form of a product
`a * (b₁ * ⋯ * bₖ)` of a simple element and a normal form by passing `a` through the list
`b₁, …, bₖ` from the left: at each place it moves as much as possible from the second of two
neighbouring factors into the first one.

## Main definitions

* `Published.Garside.IsGreedyStep Δ a b a' b'`: one step turns the pair `(a, b)` into `(a', b')`.
* `Published.Garside.IsGreedyProduct Δ a l l'`: passing `a` through the list `l` gives `l'`.
-/

namespace Published.Garside

variable {M : Type*} [Monoid M]

/-- The **greedy step** for a pair `(a, b)` of simple elements, that is, of left divisors of `Δ`,
turns it into the pair `(a * s, b')` with `b = s * b'`, where `s` is the greatest left divisor of
`b` for which `a * s` is simple.

See more: standard textbooks -/
def IsGreedyStep (Δ a b a' b' : M) : Prop :=
  ∃ s : M, a' = a * s ∧ b = s * b' ∧ a * s ∣ Δ ∧ ∀ t : M, t ∣ b → a * t ∣ Δ → t ∣ s

/-- The list `l' = [b₁', …, bₖ', a']` results from passing the simple element `a` from the left
through the list `l = [b₁, …, bₖ]` of simple elements: the greedy step turns `(a, b₁)` into
`(b₁', a₁)`, then `(a₁, b₂)` into `(b₂', a₂)`, and so on; the last remainder is `a'`. If `l` is in
normal form, then `l'` is the normal form of `a * b₁ * ⋯ * bₖ`, with entries `1` at the end allowed.

See more: standard textbooks -/
inductive IsGreedyProduct (Δ : M) : M → List M → List M → Prop
  /-- Passing `a` through the empty list gives the list with the one entry `a`. -/
  | nil (a : M) : IsGreedyProduct Δ a [] [a]
  /-- The greedy step is applied to `a` and the first entry, and the remainder passes on. -/
  | cons {a b a' b' : M} {l l' : List M} : IsGreedyStep Δ a b a' b' → IsGreedyProduct Δ b' l l' →
      IsGreedyProduct Δ a (b :: l) (a' :: l')

end Published.Garside
