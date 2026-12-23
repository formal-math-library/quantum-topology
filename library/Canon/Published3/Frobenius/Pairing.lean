import Canon.CategoryTheory.Monoidal.Frobenius

/-!
# The Frobenius pairing and the transpose of a morphism

Let `X` be a Frobenius object of a monoidal category, with unit `η`, multiplication `μ`, counit `ε`
and comultiplication `Δ`.

* `Published3.Frobenius.pairing X`: the morphism `ε ∘ μ : X ⊗ X ⟶ 𝟙`.
* `Published3.Frobenius.copairing X`: the morphism `Δ ∘ η : 𝟙 ⟶ X ⊗ X`.
* `Published3.Frobenius.transpose f`: the transpose `Y ⟶ X` of a morphism `f : X ⟶ Y` of Frobenius
  objects.

The pairing and the copairing make `X` a dual of itself.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace Published3.Frobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The **Frobenius pairing** of a Frobenius object `X`: the multiplication `X ⊗ X ⟶ X` followed by
the counit `X ⟶ 𝟙`. It is the evaluation of the self-duality of `X`.

See more: muger-subfactors-categories-i p.15
See more: kock-frobenius-algebras-2d-tqft-notes p.29 -/
def pairing (X : C) [FrobeniusObj X] : X ⊗ X ⟶ 𝟙_ C :=
  μ[X] ≫ ε[X]

/-- The **copairing** of a Frobenius object `X`: the unit `𝟙 ⟶ X` followed by the comultiplication
`X ⟶ X ⊗ X`. It is the coevaluation of the self-duality of `X`.

See more: muger-subfactors-categories-i p.15
See more: kock-frobenius-algebras-2d-tqft-notes p.29 -/
def copairing (X : C) [FrobeniusObj X] : 𝟙_ C ⟶ X ⊗ X :=
  η[X] ≫ Δ[X]

/-- The **transpose** of a morphism `f : X ⟶ Y` between Frobenius objects: the dual morphism `Y ⟶ X`
when `X` and `Y` are taken as their own duals by the Frobenius pairings. It creates a copairing of
`X` to the right of `Y`, applies `f` to the middle factor, and contracts the first two factors with
the pairing of `Y`. So it is the adjoint of `f` for the pairings: `⟨f' y, x⟩ = ⟨y, f x⟩`.

See more: egno-tensor-categories p.58
See more: moore-segal-dbranes-ktheory-2d-tft p.8
Convention: `f` stands in the second argument of the pairing; the transpose for the first argument is another morphism when the Frobenius objects are not symmetric. -/
def transpose {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) : Y ⟶ X :=
  (ρ_ Y).inv ≫ Y ◁ copairing X ≫ Y ◁ f ▷ X ≫ (α_ Y Y X).inv ≫ pairing Y ▷ X ≫ (λ_ X).hom

end Published3.Frobenius
