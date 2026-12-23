import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The trace forms of an algebra in a pivotal category

An algebra `A` in a pivotal category has two distinguished morphisms to the unit object, the traces
of its multiplication `μ : A ⊗ A ⟶ A` over one of the two factors. For a finite-dimensional algebra
over a field they send `a` to the trace of `x ↦ x * a` and to the trace of `x ↦ a * x`.

## Main definitions

* `Published.TensorCategory.leftTraceForm`: the trace over the first factor.
* `Published.TensorCategory.rightTraceForm`: the trace over the second factor.
-/

universe v u

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory MonObj PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The trace form `A ⟶ 𝟙` of an algebra `A` in a pivotal category, taken over the first factor of
the multiplication: the composite `A ⟶ Aᘁ ⊗ A ⊗ A ⟶ Aᘁ ⊗ A ⟶ 𝟙` of the coevaluation
`𝟙 ⟶ Aᘁ ⊗ Aᘁᘁ ≅ Aᘁ ⊗ A` on the left of `A`, the multiplication and the evaluation of `A`.

See more: frs-tft-construction-rcft p.41
See more: frs-tft-construction-rcft p.43
Convention: this is the first morphism of the source: the argument is the right factor of the product, and the loop of `A` closes on its left. -/
def leftTraceForm (A : C) [MonObj A] : A ⟶ 𝟙_ C :=
  (λ_ A).inv ≫ (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ (pivotalIso A).inv) ▷ A ≫
    (α_ (Aᘁ : C) A A).hom ≫ (Aᘁ : C) ◁ μ[A] ≫ ε_ A (Aᘁ : C)

/-- The trace form `A ⟶ 𝟙` of an algebra `A` in a pivotal category, taken over the second factor of
the multiplication: the composite `A ⟶ A ⊗ A ⊗ Aᘁ ⟶ A ⊗ Aᘁ ⟶ 𝟙` of the coevaluation of `A` on the
right of `A`, the multiplication and the evaluation `A ⊗ Aᘁ ≅ Aᘁᘁ ⊗ Aᘁ ⟶ 𝟙`.

See more: frs-tft-construction-rcft p.41
Convention: this is the second morphism of the source: the argument is the left factor of the product, and the loop of `A` closes on its right. -/
def rightTraceForm (A : C) [MonObj A] : A ⟶ 𝟙_ C :=
  (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫
    (μ[A] ≫ (pivotalIso A).hom) ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)

end Published.TensorCategory
