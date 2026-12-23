import Canon.Published.TensorCategory.PivotalDuality
import Canon.Published.TensorCategory.PivotalDuality.Basic.Sanity

/-!
# First properties of the pivotal structure of a pivotal duality

Every pivotal structure comes from exactly one pivotal duality. The two traces of an endomorphism
close it with one morphism of the right duals and one of the duality.
-/

namespace Published.TensorCategory.PivotalDualityTest

open CategoryTheory MonoidalCategory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The isomorphism from an object to its double dual is the composite
`X ⟶ X ⊗ (Xᘁ ⊗ Xᘁᘁ) ⟶ (X ⊗ Xᘁ) ⊗ Xᘁᘁ ⟶ Xᘁᘁ` of the coevaluation of `Xᘁ` and the evaluation of the
duality. -/
theorem pivotalIso_hom (D : PivotalDuality C) (X : C) :
    (D.pivotalCategory.pivotalIso X).hom =
      (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
        D.evaluation X ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom := by
  change _ ≫ _ ≫ X ◁ 𝟙 (Xᘁ : C) ▷ _ ≫ _ = _
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  rfl

/-- Pivotal dualities and pivotal structures are the same thing: every pivotal structure comes
from exactly one pivotal duality. -/
theorem bijective_pivotalCategory :
    Function.Bijective
      (PivotalDuality.pivotalCategory : PivotalDuality C → PivotalCategoryB C) := by
  refine ⟨fun D D' h => ext_evaluation (funext fun X => ?_), fun P => ⟨ofPivotal P, ?_⟩⟩
  · rw [← D.toDoubleDual_comp_evaluation, ← D'.toDoubleDual_comp_evaluation]
    exact congrArg (fun P : PivotalCategoryB C =>
      (P.pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) h
  · refine pivotal_ext (funext fun X => ?_)
    ext
    apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C))
    exact (ofPivotal P).toDoubleDual_comp_evaluation X

/-- The left trace of an endomorphism closes it with the coevaluation of the duality and the
evaluation of its right dual. -/
theorem leftTrace_eq (D : PivotalDuality C) {X : C} (f : X ⟶ X) :
    letI := D.pivotalCategory
    PivotalCategoryB.leftTrace f =
      (D.pairing X).coevaluation' ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) := by
  have h := Pivotal.RigidDuals.coevaluation_comp_whiskerLeft_rightDualIso_inv (D.pairing X)
    (HasRightDual.exact (X := (Xᘁ : C)))
  change η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((D.toDoubleDual X).inv ≫ f) ≫
    ε_ X (Xᘁ : C) = _
  rw [whiskerLeft_comp, Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)) h

/-- The right trace of an endomorphism closes it with the coevaluation of its right dual and the
evaluation of the duality. -/
theorem rightTrace_eq (D : PivotalDuality C) {X : C} (f : X ⟶ X) :
    letI := D.pivotalCategory
    PivotalCategoryB.rightTrace f = η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ D.evaluation X := by
  rw [← D.toDoubleDual_comp_evaluation, ← comp_whiskerRight_assoc]
  rfl

end General

section Pointed

open TensorCat

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- On the pointed category of a group, the pivotal isomorphism of an object has the same scalar as
the evaluation of the duality. -/
theorem pivotalIso_pointed (D : PivotalDuality (PointedSkel k A)) (X : PointedSkel k A) :
    (D.pivotalCategory.pivotalIso X).hom.1 = (D.evaluation X).1 := by
  rw [pivotalIso_hom]
  simp

end Pointed

end Published.TensorCategory.PivotalDualityTest
