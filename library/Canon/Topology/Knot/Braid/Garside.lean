import Canon.Topology.Knot.Braid.BandLetter
import Canon.Topology.Knot.Braid.Permutation
import Canon.Topology.Knot.Braid.Word
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.List.Chain

namespace FreeMonoid

variable {α : Type*}

/-- A single direct application of a defining relation: `Y` is `X` with a subword `x` replaced
by `y`, where `x = y` or `y = x` is one of the relations `rels`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose.
Catalogue: qt-def-positive-equivalence. -/
def RewriteStep (rels : FreeMonoid α → FreeMonoid α → Prop) (X Y : FreeMonoid α) : Prop :=
  ∃ u v x y : FreeMonoid α, (rels x y ∨ rels y x) ∧ X = u * x * v ∧ Y = u * y * v

end FreeMonoid

namespace BraidGroup

variable {n : ℕ}

/-- Birman–Ko–Lee's defining relations between positive words: (7) `a_{ts} a_{rq} = a_{rq} a_{ts}`
when `(t - r)(t - q)(s - r)(s - q) > 0`, and (8) `a_{ts} a_{sr} = a_{tr} a_{ts} = a_{sr} a_{tr}`
for `t > s > r`, each of the three equalities of (8) one relation.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose.
Catalogue: qt-def-positive-braid-monoid. -/
inductive BandRelation : FreeMonoid (BandLetter n) → FreeMonoid (BandLetter n) → Prop
  /-- Relation (7): `a_{ts}` and `a_{rq}` commute when `{t, s}` does not separate `{r, q}`. -/
  | commute (a b : BandLetter n)
      (h : 0 < ((a.1.1.val : ℤ) - b.1.1.val) * ((a.1.1.val : ℤ) - b.1.2.val) *
        ((a.1.2.val : ℤ) - b.1.1.val) * ((a.1.2.val : ℤ) - b.1.2.val)) :
      BandRelation (.of a * .of b) (.of b * .of a)
  /-- Relation (8), first equality: `a_{ts} a_{sr} = a_{tr} a_{ts}`. -/
  | left (t s r : Fin n) (hts : s < t) (hsr : r < s) :
      BandRelation (.of ⟨(t, s), hts⟩ * .of ⟨(s, r), hsr⟩)
        (.of ⟨(t, r), hsr.trans hts⟩ * .of ⟨(t, s), hts⟩)
  /-- Relation (8), second equality: `a_{tr} a_{ts} = a_{sr} a_{tr}`. -/
  | right (t s r : Fin n) (hts : s < t) (hsr : r < s) :
      BandRelation (.of ⟨(t, r), hsr.trans hts⟩ * .of ⟨(t, s), hts⟩)
        (.of ⟨(s, r), hsr⟩ * .of ⟨(t, r), hsr.trans hts⟩)
  /-- Relation (8), outer equality: `a_{ts} a_{sr} = a_{sr} a_{tr}`. -/
  | outer (t s r : Fin n) (hts : s < t) (hsr : r < s) :
      BandRelation (.of ⟨(t, s), hts⟩ * .of ⟨(s, r), hsr⟩)
        (.of ⟨(s, r), hsr⟩ * .of ⟨(t, r), hsr.trans hts⟩)

/-- The positive braid monoid `B_n^+` of Birman–Ko–Lee: the monoid presented by the band
letters `a_{ts}` and the relations (7), (8), i.e. positive words modulo positive equivalence.
Not claimed: no map to `B_n` is declared here, so this is the abstract monoid, not a submonoid
of `BraidGroup n`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose.
Catalogue: qt-def-positive-braid-monoid. -/
abbrev PositiveBraidMonoid (n : ℕ) : Type := PresentedMonoid (BandRelation (n := n))

instance (n : ℕ) : Monoid (PositiveBraidMonoid n) :=
  inferInstanceAs (Monoid (PresentedMonoid _))

/-- The class of the band letter `a_{ts}` in the positive braid monoid. -/
def PositiveBraidMonoid.of (a : BandLetter n) : PositiveBraidMonoid n :=
  PresentedMonoid.of _ a

/-- Positive equivalence `X ≐ Y` of positive words: `Y` is reached from `X` by a finite sequence
of positive words, each obtained from its predecessor by a single application of one of the
relations (7), (8), read in either direction (so the relation is symmetric). The step-by-step form
is the source's and is the one chain-length counts.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose.
Catalogue: qt-def-positive-equivalence. -/
def PositiveEquivalent (X Y : FreeMonoid (BandLetter n)) : Prop :=
  Relation.ReflTransGen (FreeMonoid.RewriteStep BandRelation) X Y

/-- A positive-equivalence transformation `X ≡ W₀ → W₁ → ⋯ → W_t ≡ Y`: the words `W₁, …, W_t`,
each a single application of (7) or (8) to its predecessor, the last one `Y`.
All three pairwise equalities of (8) count as single steps, in either direction:
`a32 a21 → a21 a31` and `a31 a32 → a21 a31` each have chain-length 1; reading (8) as two
equalities, one would cost 2. The count is of steps, not words. A minimum over chain-lengths
depends on this reading.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4).
Catalogue: qt-def-chain-length-of-a-positive-equivalence-transformation. -/
structure PositiveTransformation (X Y : FreeMonoid (BandLetter n)) where
  /-- The words `W₁, …, W_t` after `W₀ = X`. -/
  words : List (FreeMonoid (BandLetter n))
  /-- Each word is one application of a relation (7), (8) to its predecessor. -/
  isChain : (X :: words).IsChain (FreeMonoid.RewriteStep BandRelation)
  /-- The last word `W_t` is `Y`. -/
  getLast?_eq : (X :: words).getLast? = some Y

/-- The chain-length `t` of a transformation `X ≡ W₀ → ⋯ → W_t ≡ Y`. The chain-length belongs to
the transformation and not to the pair of words (`a32 a21` and `a21 a31` are joined by
transformations of chain-length 1 and 2).
All three pairwise equalities of (8) count as single steps, in either direction:
`a32 a21 → a21 a31` and `a31 a32 → a21 a31` each have chain-length 1; reading (8) as two
equalities, one would cost 2. The count is of steps, not words. A minimum over chain-lengths
depends on this reading.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose (preceding Theorem 2.4).
Catalogue: qt-def-chain-length-of-a-positive-equivalence-transformation. -/
def PositiveTransformation.chainLength {X Y : FreeMonoid (BandLetter n)}
    (T : PositiveTransformation X Y) : ℕ :=
  T.words.length

end BraidGroup

namespace Submonoid

variable {G : Type*} [Group G]

/-- The Garside order of a positive submonoid `P` of a group: `V ≤ W` iff `W = P₁ V P₂` for some
`P₁, P₂ ∈ P`. For every `P`: `e ≤ W ⟺ W ∈ P`, and `V ≤ W ⟺ W⁻¹ ≤ V⁻¹`. BKL's order on `B_n`
is the instance `P = Submonoid.closure (Set.range bandGenerator)` (the band braids of
`Canon.Topology.Knot.Braid.BandGenerator`); Garside's is `P = Submonoid.closure (Set.range sigma)`.
Not claimed: this is the source's two-sided relation, not the prefix (left-divisibility) order
`W = V P₂`; in `B_3`, `σ_2 ≤ σ_1 σ_2` although `σ_1 σ_2 ≠ σ_2 P₂` for every positive `P₂`.
Regime: the source assumes `V, W` are words of `B_n` and `P₁, P₂ ∈ B_n^+`; here `G` is any
group and `P` any submonoid of `G`; recovered by taking `G = B_n` and `P = B_n^+`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§3, unnumbered (prose after word length).
Catalogue: qt-def-garside-two-sided-order-on-a-braid-group. -/
def GarsideLE (P : Submonoid G) (V W : G) : Prop :=
  ∃ p₁ ∈ P, ∃ p₂ ∈ P, W = p₁ * V * p₂

end Submonoid
