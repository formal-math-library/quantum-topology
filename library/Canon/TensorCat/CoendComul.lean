import Canon.TensorCat.CoendPairing

/-!
# The coproduct of the coend of `X ⊗ X∨`

The coend `F = ∫ X ⊗ X∨` has the coproduct that inserts the coevaluation between the two factors
of every component.

## Main definitions

* `TensorCat.IsCoendComul ι F i Δ`: `Δ` is the coproduct of the coend.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The morphism `Δ : F ⟶ F ⊗ F` is the coproduct of the coend `F = ∫^{X ∈ C} X ⊗ X∨`: the object
`F` of `Ĉ` with the morphisms `i_X : X ⊗ X∨ ⟶ F` is the coend and, for every object `X` of `C`,
`Δ ∘ i_X = (i_X ⊗ i_X) ∘ (X ⊗ coev_X ⊗ X∨)`.

Convention: `X∨` is Mathlib's left dual `ᘁX`, with `coev_X : 𝟙 ⟶ X∨ ⊗ X`; `Ĉ` is any monoidal category with a monoidal functor `ι` from `C`; the existence of `Δ` is not asserted.

See more: lyubashenko-invariants-mcg p.6 -/
def IsCoendComul (ι : C ⥤ D) [ι.Monoidal] (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F)
    (Δ : F ⟶ F ⊗ F) : Prop :=
  IsDualCoend ι F i ∧
    ∀ X : C, i X ≫ Δ = ι.map (coendComulLeg X) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫ (i X ⊗ₘ i X)

end TensorCat
