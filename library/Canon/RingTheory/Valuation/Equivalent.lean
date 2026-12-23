import Mathlib.RingTheory.Valuation.Basic

/-!
# Equivalence of valuations

Two valuations on a commutative ring are equivalent when they compare the elements of the ring
in the same way. `Sanity.lean` shows that this is Mathlib's `Valuation.IsEquiv` and derives the
other descriptions: equal supports and valuation rings, and an isomorphism of value groups.
-/

/-- Equivalence of two valuations `v` and `v'` on a commutative ring `R`, with values in
totally ordered abelian groups with a least element `0` adjoined: for all `a` and `b` in `R`,
`v b ≤ v a` holds exactly when `v' b ≤ v' a` does.
See more: scholze-perfectoid-spaces p.8
Convention: of the three equivalent conditions of the source, the comparison of values (iii) is the definition. -/
def Valuation.AreEquivalent {R Γ₀ Γ₀' : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
    [LinearOrderedCommGroupWithZero Γ₀'] (v : Valuation R Γ₀) (v' : Valuation R Γ₀') : Prop :=
  ∀ a b : R, v b ≤ v a ↔ v' b ≤ v' a
