import Canon.CategoryTheory.Dagger.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The adjoint of a duality in a dagger monoidal category

In a dagger monoidal category duals are two-sided. Let an object `Y` be a dual of `X` with
coevaluation `η : 𝟙 ⟶ X ⊗ Y` and evaluation `ε : Y ⊗ X ⟶ 𝟙`. The adjoints of the two zigzag
identities are the zigzag identities of `ε† : 𝟙 ⟶ Y ⊗ X` and `η† : X ⊗ Y ⟶ 𝟙`, so `Y` is a dual
of `X` on the other side as well.

## Main definitions

* `Published.DaggerCategory.adjointDuality p`: the duality of `Y` with `X` given by the adjoints
  of the evaluation and of the coevaluation of a duality `p` of `X` with `Y`.
-/

universe v u

namespace Published.DaggerCategory

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- The adjoint of an isomorphism that is unitary is its inverse. -/
theorem dagger_hom_of_isUnitary {X Y : C} (e : X ≅ Y) [IsUnitary e.hom] : e.hom† = e.inv := by
  rw [← Category.id_comp e.hom†, ← e.inv_hom_id, Category.assoc, IsUnitary.hom_dagger_id,
    Category.comp_id]

/-- The adjoint of the inverse of an isomorphism that is unitary is the isomorphism. -/
theorem dagger_inv_of_isUnitary {X Y : C} (e : X ≅ Y) [IsUnitary e.hom] : e.inv† = e.hom := by
  rw [← dagger_hom_of_isUnitary e, DaggerCategory.dagger_dagger]

variable [MonoidalCategory C] [IsDaggerMonoidal C]

/-- The adjoint of `X ◁ f` is `X ◁ f†`. -/
theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : (X ◁ f)† = X ◁ f† := by
  rw [← id_tensorHom, IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id, id_tensorHom]

/-- The adjoint of `f ▷ X` is `f† ▷ X`. -/
theorem dagger_whiskerRight {Y Z : C} (f : Y ⟶ Z) (X : C) : (f ▷ X)† = f† ▷ X := by
  rw [← tensorHom_id, IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id, tensorHom_id]

/-- The **adjoint of a duality** in a dagger monoidal category. For a duality of `X` with `Y`, with
coevaluation `η : 𝟙 ⟶ X ⊗ Y` and evaluation `ε : Y ⊗ X ⟶ 𝟙`, it is the duality of `Y` with `X` that
has the coevaluation `ε† : 𝟙 ⟶ Y ⊗ X` and the evaluation `η† : X ⊗ Y ⟶ 𝟙`.

See more: kong-anyon-condensation-tensor p.42
Convention: the dagger monoidal category need not be linear over the complex numbers. -/
@[instance_reducible]
def adjointDuality {X Y : C} (p : ExactPairing X Y) : ExactPairing Y X where
  coevaluation' := p.evaluation'†
  evaluation' := p.coevaluation'†
  coevaluation_evaluation' := by
    have h := congrArg (fun k => k†) p.evaluation_coevaluation'
    simpa only [DaggerCategory.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight,
      dagger_hom_of_isUnitary, dagger_inv_of_isUnitary, Category.assoc] using h
  evaluation_coevaluation' := by
    have h := congrArg (fun k => k†) p.coevaluation_evaluation'
    simpa only [DaggerCategory.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight,
      dagger_hom_of_isUnitary, dagger_inv_of_isUnitary, Category.assoc] using h

end Published.DaggerCategory
