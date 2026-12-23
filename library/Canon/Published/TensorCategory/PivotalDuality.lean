import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Published.TensorCategory.PivotalDuality.Basic
import Canon.TensorCat.Pivotal

/-!
# The pivotal structure of a pivotal duality

A pivotal duality makes the chosen right dual `Xᘁ` of every object `X` a left dual of `X` as well.
So both `X` and the double dual `Xᘁᘁ` are right duals of `Xᘁ`. The canonical isomorphisms
`X ≅ Xᘁᘁ` between them form a pivotal structure.

## Main definitions

* `Published.TensorCategory.PivotalDuality.pivotalCategory`: the pivotal structure of a pivotal
  duality.
-/

universe v u

namespace Published.TensorCategory.PivotalDuality

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (D : PivotalDuality C)

/-- The canonical isomorphism from an object `X` to its double dual: both are right duals of
`Xᘁ`. -/
def toDoubleDual (X : C) : X ≅ ((Xᘁ : C)ᘁ : C) :=
  rightDualIso (D.pairing X) HasRightDual.exact

theorem toDoubleDual_comp_evaluation (X : C) :
    (D.toDoubleDual X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = D.evaluation X :=
  Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation _ _

theorem toDoubleDual_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (D.toDoubleDual Y).hom =
      (D.toDoubleDual X).hom ≫ rightAdjointMate (rightAdjointMate f) := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : C))
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    toDoubleDual_comp_evaluation, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    toDoubleDual_comp_evaluation, whiskerRight_comp_evaluation]

theorem toDoubleDual_tensor (X Y : C) :
    (D.toDoubleDual (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y =
      (D.toDoubleDual X).hom ⊗ₘ (D.toDoubleDual Y).hom := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : C) ⊗ (Xᘁ : C))
  rw [comp_whiskerRight, Category.assoc]
  unfold doubleDualTensorHom
  rw [Pivotal.RigidDuals.doubleDual_comparison_evaluation, ← whisker_exchange_assoc,
    toDoubleDual_comp_evaluation, tensor_evaluation, ExactPairing.tensor_evaluation,
    ← toDoubleDual_comp_evaluation, ← toDoubleDual_comp_evaluation, tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (((D.toDoubleDual Y).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
            (D.toDoubleDual X).hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The pivotal structure of a pivotal duality. Both an object `X` and its double dual are right
duals of `Xᘁ`, the object `X` by means of the coevaluation `𝟙_ C ⟶ Xᘁ ⊗ X` and the evaluation
`X ⊗ Xᘁ ⟶ 𝟙_ C` of the duality; the pivotal isomorphism is the canonical isomorphism `X ≅ Xᘁᘁ`
between the two.

See more: geer-patureau-virelizier-traces-ideals p.3 -/
@[implicit_reducible]
def pivotalCategory : PivotalCategoryB C where
  pivotalIso := D.toDoubleDual
  pivotalIso_naturality := D.toDoubleDual_naturality
  pivotalIso_tensor := D.toDoubleDual_tensor

end Published.TensorCategory.PivotalDuality
