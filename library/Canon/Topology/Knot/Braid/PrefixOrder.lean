import Canon.Topology.Knot.Braid.PositiveMonoid

namespace BraidGroup

variable {n : ℕ}

/-- The prefix order `a ≼ b` on the braid group `B_n`: `a ≼ b` when `b` is `a` followed by a
positive braid, that is, `a * c = b` for some positive braid `c`.

This is the source's definition of the order on `B_n` (González-Meneses, p. 29). It extends to
`B_n` the order of p. 27 on the monoid `B_n^+` (there `a` is called a prefix of `b`). Here `c`
ranges over `ArtinPositiveMonoid n` and is sent to `B_n` by `ArtinPositiveMonoid.toBraidGroup`.

This is the left (prefix) order. The positive factor `c` is multiplied on the right of `a`, so
the relation is invariant under left multiplication.

Warning: Mathlib's divisibility `∣` on the group `B_n` holds of every pair (`b = a * (a⁻¹ * b)`)
and must never be used for this order on `B_n`. Statements on `B_n` use `PrefixLE`. On the monoid
`B_n^+` the order is `a ∣ b` for `a b : ArtinPositiveMonoid n`.

Not this relation: Birman–Ko–Lee's two-sided order `Submonoid.GarsideLE` (`W = p₁ V p₂`) is
another relation, declared separately. Birman–Ko–Lee's `B_n^+` is the monoid of the band
generators `a_{ts}`, not Artin's monoid, and is not the `B_n^+` of this docstring. Dehornoy's
ordering is a third relation (a total order).

Differences from the source:
* every `n : ℕ` is allowed, where the source starts from Artin's presentation in
  `σ_1, …, σ_{n−1}`. For `n ≤ 1` the group is trivial and the relation holds of every pair.
* `c` is taken in `ArtinPositiveMonoid n` and sent to `B_n` by `toBraidGroup`. The source
  considers `B_n^+` as the subset of positive braids of `B_n` (pp. 28–29). That subset is the
  range of `toBraidGroup` whether or not the map is injective, so this definition does not rely
  on Garside's embedding theorem.
* the name `PrefixLE`.

The suffix order `b ≽ a`, `b = ca`, which the source gives alongside in the same sentence, is
not declared.

Not claimed: that `PrefixLE` is a partial order (antisymmetry needs Garside's theory of the
positive monoid); least common multiples and greatest common divisors; that
`a ∣ b ↔ PrefixLE (toBraidGroup a) (toBraidGroup b)` for positive `a, b` (the converse direction
needs Garside's embedding `B_n^+ ↪ B_n`).

See more: González-Meneses, Basic results on braid groups, §4, p. 29 (the definition), p. 27 (the
order that it extends).
Catalogue: qt-def-garside-prefix-order-divisibility-order-on-a-braid-group. -/
def PrefixLE (a b : BraidGroup n) : Prop :=
  ∃ c : ArtinPositiveMonoid n, a * ArtinPositiveMonoid.toBraidGroup c = b

end BraidGroup
