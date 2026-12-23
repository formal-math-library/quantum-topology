import Canon.Other.Proofs.QuantumInvariant.SignedObject
import Canon.Other.Proofs.Lemmas.Category.Ribbon

/-!
# The second duality of a ribbon category

The evaluation and coevaluation of the opposite orientation form an exact pairing of `Xᘁ` with
`X`, and are compatible with adjoint mates.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.RibbonCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The coevaluation is invariant under the double braiding followed by both twists. -/
lemma coevaluation_twist (X : C) :
    η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom ≫ ((twist X).hom ⊗ₘ (twist Xᘁ).hom) =
      η_ X Xᘁ := by
  rw [← twist_tensor, twist_naturality]
  simp [twist_tensorUnit]

/-- The two twists on a coevaluation can be collected on the first strand. -/
lemma coevaluation_twist_right (X : C) :
    η_ X Xᘁ ≫ X ◁ (twist Xᘁ).hom = η_ X Xᘁ ≫ (twist X).hom ▷ Xᘁ := by
  rw [twist_rightDual, coevaluation_comp_rightAdjointMate]

/-- The opposite coevaluation in terms of the inverse braiding and the inverse twist. -/
lemma leftCoevaluation_eq (X : C) :
    leftCoevaluation X = η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ (twist X).inv := by
  have h := coevaluation_twist X
  rw [← BraidedCategory.braiding_naturality, ← BraidedCategory.braiding_naturality_assoc,
      tensorHom_def', Category.assoc] at h
  rw [← Category.assoc (η_ X Xᘁ), coevaluation_twist_right] at h
  rw [leftCoevaluation, ← cancel_mono (Xᘁ ◁ (twist X).hom), ← cancel_mono (β_ Xᘁ X).hom]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id, Iso.inv_hom_id]
  conv_rhs => rw [← h]
  simp

/-- `Xᘁ` and `X` form an exact pairing by the opposite evaluation and coevaluation. -/
@[instance_reducible]
def leftExactPairing (X : C) : ExactPairing Xᘁ X :=
  letI := BraidedCategory.exactPairing_swap X Xᘁ
  exactPairingCongrRight (twist X)

lemma leftExactPairing_evaluation (X : C) :
    @evaluation C _ _ Xᘁ X (leftExactPairing X) = leftEvaluation X := rfl

lemma leftExactPairing_coevaluation (X : C) :
    @coevaluation C _ _ Xᘁ X (leftExactPairing X) = leftCoevaluation X := by
  rw [leftCoevaluation_eq]
  exact Category.assoc _ _ _

@[reassoc]
lemma leftEvaluation_naturality {X Y : C} (f : X ⟶ Y) :
    f ▷ Yᘁ ≫ leftEvaluation Y = X ◁ fᘁ ≫ leftEvaluation X := by
  simp only [leftEvaluation, ← comp_whiskerRight_assoc, twist_naturality]
  rw [comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc,
    ← rightAdjointMate_comp_evaluation, ← BraidedCategory.braiding_naturality_right_assoc,
    whisker_exchange_assoc]

@[reassoc]
lemma leftCoevaluation_naturality {X Y : C} (f : X ⟶ Y) :
    leftCoevaluation X ≫ Xᘁ ◁ f = leftCoevaluation Y ≫ fᘁ ▷ Y := by
  simp only [leftCoevaluation, Category.assoc, ← whiskerLeft_comp, ← twist_naturality]
  rw [whisker_exchange, whiskerLeft_comp, ← BraidedCategory.braiding_naturality_left_assoc,
    ← BraidedCategory.braiding_naturality_right_assoc, coevaluation_comp_rightAdjointMate_assoc]

/-- The evaluation is invariant under the double braiding followed by both twists. -/
lemma evaluation_twist (X : C) :
    (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ ((twist Xᘁ).hom ⊗ₘ (twist X).hom) ≫ ε_ X Xᘁ = ε_ X Xᘁ := by
  rw [← twist_tensor_assoc, ← twist_naturality]
  simp [twist_tensorUnit]

/-- The opposite evaluation in terms of the inverse braiding and the inverse twist. -/
lemma leftEvaluation_eq (X : C) :
    leftEvaluation X = (twist X).inv ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫ ε_ X Xᘁ := by
  have h := evaluation_twist X
  rw [tensorHom_def, Category.assoc] at h
  rw [← whisker_exchange_assoc, twist_rightDual, rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc] at h
  rw [leftEvaluation, ← cancel_epi ((twist X).hom ▷ Xᘁ), ← cancel_epi (β_ Xᘁ X).hom]
  simp only [hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  rw [← BraidedCategory.braiding_naturality_left_assoc, comp_whiskerRight,
    Category.assoc] at h
  exact h

lemma evaluation_eq_twisted (X : C) :
    ε_ X Xᘁ = (twist Xᘁ).hom ▷ X ≫ (β_ Xᘁ X).hom ≫ leftEvaluation X := by
  rw [leftEvaluation_eq, ← BraidedCategory.braiding_naturality_right_assoc,
    Iso.hom_inv_id_assoc, ← whisker_exchange_assoc, twist_rightDual,
    rightAdjointMate_comp_evaluation, whiskerLeft_inv_hom_assoc]

lemma evaluation_eq_twisted_inv (X : C) :
    ε_ X Xᘁ = (twist Xᘁ).inv ▷ X ≫ (β_ X Xᘁ).inv ≫ leftEvaluation X := by
  rw [leftEvaluation, ← BraidedCategory.braiding_inv_naturality_right_assoc,
    Iso.inv_hom_id_assoc, ← rightAdjointMate_comp_evaluation, ← twist_rightDual,
    inv_hom_whiskerRight_assoc]

lemma coevaluation_eq_twisted (X : C) :
    η_ X Xᘁ = leftCoevaluation X ≫ (β_ Xᘁ X).hom ≫ X ◁ (twist Xᘁ).hom := by
  rw [leftCoevaluation_eq]
  simp only [Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
    Iso.inv_hom_id_assoc]
  rw [← whisker_exchange, ← Category.assoc, coevaluation_twist_right]
  simp

lemma coevaluation_eq_twisted_inv (X : C) :
    η_ X Xᘁ = leftCoevaluation X ≫ (β_ X Xᘁ).inv ≫ X ◁ (twist Xᘁ).inv := by
  rw [leftCoevaluation]
  simp only [Category.assoc, BraidedCategory.braiding_inv_naturality_right_assoc,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← coevaluation_twist_right]
  simp

end Canon.RibbonCategory
