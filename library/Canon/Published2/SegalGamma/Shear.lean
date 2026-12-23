import Canon.HigherCat.MultiplicativeZigzag
import Canon.HigherCat.SpecialGamma

/-!
# The shear map of a Γ-space

A `Γ`-space `X` has two maps from its value at the set `⟨2⟩` with two elements and a base point
to its value at `⟨1⟩` that see the first element: the projection forgets the second element, the
fold map identifies it with the first. Together they form the shear map of `X`. For the `Γ`-space
of a commutative monoid it is `(a, b) ↦ (a, a + b)`, which is bijective exactly when the monoid is
a group; so the shear map of a special `Γ`-space tells whether its multiplication has inverses.

## Main definitions

* `Published2.SegalGamma.shear X`: the map from `X⟨2⟩` to `X⟨1⟩ × X⟨1⟩`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Published2.SegalGamma

/-- The shear map of a `Γ`-space `X`, a functor from the category of the finite pointed sets `⟨n⟩`
to simplicial sets: the map `X⟨2⟩ ⟶ X⟨1⟩ × X⟨1⟩` whose first component is induced by the map
`⟨2⟩ → ⟨1⟩` that keeps the first element and sends the second to the base point, and whose second
component is induced by the fold map, which sends both elements to the element of `⟨1⟩`.

See more: schwede-symmetric-spectra p.155
Convention: the finite pointed sets are the objects `⟨n⟩` of `HigherCat.SegalGamma`, and spaces are simplicial sets; the map is defined for every functor `X`, which need not be special. -/
def shear (X : HigherCat.SegalGamma ⥤ SSet.{u}) :
    X.obj (2 : ℕ) ⟶ X.obj (1 : ℕ) ⊗ X.obj (1 : ℕ) :=
  lift (X.map (SegalGamma.collapseLeft 1 1)) (X.map (SegalGamma.foldMorphism 2))

end Published2.SegalGamma
