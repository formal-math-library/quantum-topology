/-
Very special Γ-spaces.
-/
import Canon.Lemmas.Links2.GammaSpace.Components

/-!
# Very special Γ-spaces

The path components of the underlying space of a special Γ-space form a commutative monoid. If it is
a group, the Γ-space is very special.

## Main definition

* `Published2.GammaSpace.IsVerySpecial X`: the Γ-space `X` is very special.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.GammaSpace

/-- A Γ-space `X` is **very special** if it is special and the commutative monoid `π₀(X⟨1⟩)` is a
group: every component has a negative.  The addition is the composite of the bijection
`π₀(X⟨1⟩) × π₀(X⟨1⟩) ≅ π₀(X⟨2⟩)`, given by the Segal morphisms, and the map
`π₀(X⟨2⟩) ⟶ π₀(X⟨1⟩)` of the morphism `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1`.

See more: mmss-diagram-spectra p.53
Convention: Γ-spaces have simplicial sets as values, and `X⟨0⟩` is weakly contractible but need not be a point. -/
def IsVerySpecial (X : SegalGamma ⥤ SSet.{u}) : Prop :=
  ∃ hX : IsSpecialGamma X, letI := componentMonoid hX
    ∀ a : SSet.π₀ (X.obj (1 : ℕ)), IsAddUnit a

end Published2.GammaSpace
