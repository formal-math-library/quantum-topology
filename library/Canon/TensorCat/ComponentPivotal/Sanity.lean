import Canon.TensorCat.ComponentPivotal
import Canon.Lemmas.TensorCat.ComponentPivotalModels

/-!
# Tests for restricted pivotal structures on components

On every component the duals of the category and its pivotal isomorphisms are restricted, and
they are the only such pivotal structure on these duals.  For the signs with the pivotal
structure of the sign character, the trivial character is not restricted.
-/

namespace TensorCat.ComponentPivotalSanity

universe v u

open CategoryTheory MonoidalCategory PivotalCategoryB ComponentPivotalModels

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {U : C} (R : Retract U (𝟙_ C))

attribute [local instance] componentRightRigid

/-- Every component carries the restricted structure. -/
theorem componentPivotal_isRestricted :
    @IsRestrictedPivotal C _ _ _ _ U R (componentRightRigid R) (componentPivotal R) := by
  let _ := componentPivotal R
  intro X
  refine ⟨Iso.refl _, ?_, ?_⟩
  · change (𝟙 (X.objᘁ : C)) ▷ X.obj ≫ ε_ X.obj (X.objᘁ : C) =
      (ε_ X.obj (X.objᘁ : C) ≫ R.r) ≫ R.i
    rw [id_whiskerRight, Category.id_comp, Category.assoc, evaluation_comp_r_i]
  · change X.obj ◁ 𝟙 (X.objᘁ : C) ≫ (pivotalIso X.obj).hom ▷ (X.objᘁ : C) ≫
        ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ : C) =
      ((pivotalIso X.obj).hom ▷ (X.objᘁ : C) ≫
        ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ : C) ≫ R.r) ≫ R.i
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, Category.assoc]
    exact (congrArg _ (evaluation_comp_r_i R (Xᘁ : Component R))).symm

/-- The two equations determine the pivotal isomorphisms on these duals. -/
theorem pivotalIso_eq_of_isRestricted [PivotalCategoryB (Component R)]
    (h : IsRestrictedPivotal R) (X : Component R) :
    (pivotalIso X).hom.hom = (pivotalIso X.obj).hom := by
  obtain ⟨φ, h1, h2⟩ := h X
  have hφ : φ.hom = 𝟙 (X.objᘁ : C) := by
    refine eq_of_whiskerRight_evaluation (B := X.obj) ?_
    refine h1.trans ?_
    change (ε_ X.obj (X.objᘁ : C) ≫ R.r) ≫ R.i = 𝟙 (X.objᘁ : C) ▷ X.obj ≫ ε_ _ _
    rw [id_whiskerRight, Category.id_comp, Category.assoc, evaluation_comp_r_i]
  refine eq_of_whiskerRight_evaluation (B := (X.objᘁ : C)) (B' := ((X.objᘁ : C)ᘁ : C)) ?_
  have e : ((pivotalIso X).hom ▷ (Xᘁ : Component R) ≫
      ε_ (Xᘁ : Component R) ((Xᘁ : Component R)ᘁ : Component R)).hom ≫ R.i =
      (pivotalIso X).hom.hom ▷ (X.objᘁ : C) ≫ ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ : C) := by
    change ((pivotalIso X).hom.hom ▷ (X.objᘁ : C) ≫
      ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ : C) ≫ R.r) ≫ R.i = _
    rw [Category.assoc, Category.assoc]
    exact congrArg _ (evaluation_comp_r_i R (Xᘁ : Component R))
  rw [← e, ← h2, hφ]
  exact (congrArg (fun t : X.obj ⊗ (X.objᘁ : C) ⟶ X.obj ⊗ (X.objᘁ : C) =>
      t ≫ (pivotalIso X.obj).hom ▷ (X.objᘁ : C) ≫ ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ : C))
    (MonoidalCategory.whiskerLeft_id X.obj (X.objᘁ : C))).trans (Category.id_comp _)

end General

/-- For the signs with the sign character, the trivial character is not restricted. -/
theorem trivial_not_isRestricted :
    ¬ @IsRestrictedPivotal Signs _ _ _ (PointedSkel.charPivotal signChar) _ wholeRetract
      (componentRightRigid wholeRetract) trivialPivotal := by
  intro h
  have e := @pivotalIso_eq_of_isRestricted Signs _ _ _ (PointedSkel.charPivotal signChar) _
    wholeRetract trivialPivotal h (lift odd)
  have e1 : ((1 : ℤˣ →* ℚˣ) (-1) : ℚ) = (signChar (-1) : ℚˣ) := congrArg Subtype.val e
  norm_num [signChar] at e1

/-- The signs with the sign character have a restricted structure on their component. -/
theorem signs_exists_isRestricted :
    ∃ P : @PivotalCategoryB (Component wholeRetract) _ _ (componentRightRigid wholeRetract),
      @IsRestrictedPivotal Signs _ _ _ (PointedSkel.charPivotal signChar) _ wholeRetract
        (componentRightRigid wholeRetract) P :=
  ⟨_, @componentPivotal_isRestricted Signs _ _ _ (PointedSkel.charPivotal signChar) _
    wholeRetract⟩

end TensorCat.ComponentPivotalSanity
