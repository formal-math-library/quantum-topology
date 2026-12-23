/-
Unitary ribbon categories.
-/
import Canon.TensorCat.Modular
import Canon.TensorCat.Unitary
import Mathlib.Analysis.Complex.Order

/-!
# Unitary ribbon categories

A ribbon Ab-category over `ℂ` with a dagger is unitary when the dagger respects composition, the
tensor product, the braiding, the twist and the duality, and the Hermitian form given by the
trace, `(f, g) = tr (f g†)`, is positive definite on every space of morphisms.

## Main definitions

* `TensorCat.IsUnitaryRibbon θ`: the ribbon category with the twist `θ` is unitary.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory
open scoped ComplexOrder

/-- The dagger makes the ribbon Ab-category with the twist `θ` a **unitary ribbon category**:
the tensor product is bilinear with `End 𝟙 = ℂ`, the dagger respects the tensor product, the
braiding and the twist are unitary, every object `X` has a dual whose coevaluation `b` and
evaluation `e` have the daggers `e ∘ c ∘ (θ_X ⊗ 1)` and `(1 ⊗ θ_X⁻¹) ∘ c⁻¹ ∘ b`, and the trace of
`f† ∘ f` is a positive real number for every non-zero morphism `f`.

See more: rowell-quantum-groups-unitary p.5
Convention: no semisimplicity or finiteness, as in the source; `k = ℂ` (the source allows a subfield); the source's strict coherence isomorphisms become unitary ones; `b_X`, `d_X` are those of some dual of each object; `tr` is `TensorCat.ribbonTrace`, a scalar as `End 𝟙 = ℂ`, whatever the chosen duals. -/
def IsUnitaryRibbon {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [DaggerCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ((∃ _ : MonoidalPreadditive C, MonoidalLinear ℂ C) ∧
      Function.Bijective (algebraMap ℂ (End (𝟙_ C))) ∧
      (∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) ∧
      (∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv) ∧
      (∀ X : C, dagger (λ_ X).hom = (λ_ X).inv ∧ dagger (ρ_ X).hom = (ρ_ X).inv) ∧
      ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv) ∧ IsRibbon θ ∧
    (∀ X : C, dagger (X := X) (Y := X) (θ.hom.app X) = θ.inv.app X) ∧
    (∀ X : C, ∃ (X' : C) (_ : ExactPairing X X'),
      dagger (η_ X X') = θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' ∧
        dagger (ε_ X X') = η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ θ.inv.app X) ∧
    ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 →
      ∃ c : ℂ, 0 < c ∧ ribbonTrace θ (f ≫ dagger f) = c • 𝟙 (𝟙_ C)

end TensorCat
