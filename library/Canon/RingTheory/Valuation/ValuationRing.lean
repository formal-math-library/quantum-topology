/-
Valuation rings.
-/
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Valuation rings

## Main definition

* `IsValuationRing R`: the integral domain `R` is a valuation ring, that is, every nonzero
  element `x` of its field of fractions satisfies `x ∈ R` or `x⁻¹ ∈ R`.
-/

/-- An integral domain `R` with field of fractions `K` is a *valuation ring* if every nonzero
element `x` of `K` satisfies `x ∈ R` or `x⁻¹ ∈ R` (possibly both).  The field `K` is taken to be
`FractionRing R`, and `x ∈ R` says that `x` is the image of an element of `R`.

See more: scholze-perfectoid-spaces p.7
See more: scholze-weinstein-berkeley p.26 -/
def IsValuationRing (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  ∀ x : FractionRing R, x ≠ 0 →
    x ∈ (algebraMap R (FractionRing R)).range ∨ x⁻¹ ∈ (algebraMap R (FractionRing R)).range
