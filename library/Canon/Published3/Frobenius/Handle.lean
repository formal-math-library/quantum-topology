import Canon.CategoryTheory.Monoidal.Frobenius

/-!
# Handles of a Frobenius object

Let `X` be a Frobenius object of a monoidal category, with unit `η`, multiplication `μ` and
comultiplication `Δ`.

* `Published3.Frobenius.handle X`: the endomorphism `μ ∘ Δ` of `X`.
* `Published3.Frobenius.genusState X g`: the morphism `𝟙 ⟶ X` given by the unit followed by `g`
  handles.

When `X` is the circle in the category of two-dimensional cobordisms, they are the torus with one
incoming and one outgoing boundary circle, and the surface of genus `g` with one outgoing boundary
circle and no incoming one.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace Published3.Frobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) [FrobeniusObj X]

/-- The **handle** of a Frobenius object `X`: the endomorphism of `X` given by the comultiplication
`X ⟶ X ⊗ X` followed by the multiplication `X ⊗ X ⟶ X`.

See more: standard textbooks
See more: kock-frobenius-algebras-2d-tqft-notes p.14
See more: standard textbooks -/
def handle : X ⟶ X :=
  Δ[X] ≫ μ[X]

/-- The **state of genus `g`** of a Frobenius object `X`: the unit `𝟙 ⟶ X` followed by `g` handles.
It is the normal form of a connected surface of genus `g` that has no incoming and exactly one
outgoing boundary circle.

See more: standard textbooks
See more: kock-frobenius-algebras-2d-tqft-notes p.14
See more: teleman-five-lectures-tft p.3 -/
def genusState : ℕ → (𝟙_ C ⟶ X)
  | 0 => η[X]
  | g + 1 => genusState g ≫ handle X

end Published3.Frobenius
