import Canon.TensorCat.Pivotal
import Canon.TensorCat.QuotientMonoidal

/-!
# Duals and the pivotal structure of the quotient by a tensor ideal

Let `I` be a tensor ideal of a linear monoidal category `C`. If `C` is rigid, so is the quotient
`I.Quotient`: right duals and left duals, with their coevaluations and evaluations, are the
images of those of `C` (`TensorIdeal.Quotient.rigidCategory`). If `C` is pivotal, so is the
quotient, with the images of the pivotal isomorphisms of `C`
(`TensorIdeal.Quotient.pivotalCategory`); the quotient functor then commutes with both traces.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

section RightDuals

variable [RightRigidCategory C]

theorem quotient_coevaluation_evaluation (X : C) :
    I.quotientFunctor.obj (Xᘁ : C) ◁ I.quotientFunctor.map (η_ X (Xᘁ : C)) ≫
      (α_ _ _ _).inv ≫ I.quotientFunctor.map (ε_ X (Xᘁ : C)) ▷ I.quotientFunctor.obj (Xᘁ : C) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  change I.quotientFunctor.map ((Xᘁ : C) ◁ η_ X (Xᘁ : C)) ≫
    I.quotientFunctor.map (α_ _ _ _).inv ≫ I.quotientFunctor.map (ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) =
    I.quotientFunctor.map (ρ_ _).hom ≫ I.quotientFunctor.map (λ_ _).inv
  simp only [← Functor.map_comp]
  exact congrArg I.quotientFunctor.map (ExactPairing.coevaluation_evaluation X (Xᘁ : C))

theorem quotient_evaluation_coevaluation (X : C) :
    I.quotientFunctor.map (η_ X (Xᘁ : C)) ▷ I.quotientFunctor.obj X ≫
      (α_ _ _ _).hom ≫ I.quotientFunctor.obj X ◁ I.quotientFunctor.map (ε_ X (Xᘁ : C)) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  change I.quotientFunctor.map (η_ X (Xᘁ : C) ▷ X) ≫
    I.quotientFunctor.map (α_ _ _ _).hom ≫ I.quotientFunctor.map (X ◁ ε_ X (Xᘁ : C)) =
    I.quotientFunctor.map (λ_ _).hom ≫ I.quotientFunctor.map (ρ_ _).inv
  simp only [← Functor.map_comp]
  exact congrArg I.quotientFunctor.map (ExactPairing.evaluation_coevaluation X (Xᘁ : C))

/-- Right duals in the quotient of a right rigid linear monoidal category by a tensor ideal: the
dual of an object, its coevaluation and its evaluation are the images of those of the original
category. -/
@[instance_reducible, instance low]
def quotientRightRigid : RightRigidCategory I.Quotient where
  rightDual X :=
    { rightDual := I.quotientFunctor.obj (X.asᘁ : C)
      exact :=
        { coevaluation' := I.quotientFunctor.map (η_ X.as (X.asᘁ : C))
          evaluation' := I.quotientFunctor.map (ε_ X.as (X.asᘁ : C))
          coevaluation_evaluation' := I.quotient_coevaluation_evaluation X.as
          evaluation_coevaluation' := I.quotient_evaluation_coevaluation X.as } }

theorem quotientFunctor_obj_rightDual (X : C) :
    ((I.quotientFunctor.obj X)ᘁ : I.Quotient) = I.quotientFunctor.obj (Xᘁ : C) := rfl

theorem quotientFunctor_map_coevaluation (X : C) :
    I.quotientFunctor.map (η_ X (Xᘁ : C)) =
      η_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) := rfl

theorem quotientFunctor_map_evaluation (X : C) :
    I.quotientFunctor.map (ε_ X (Xᘁ : C)) =
      ε_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) := rfl

theorem quotientFunctor_map_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    I.quotientFunctor.map (rightAdjointMate f) = rightAdjointMate (I.quotientFunctor.map f) := by
  simp only [rightAdjointMate, Functor.map_comp]
  rfl

theorem quotientFunctor_map_rightDualTensorIso_hom (X Y : C) :
    I.quotientFunctor.map (rightDualTensorIso X Y).hom =
      (rightDualTensorIso (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).hom := by
  simp only [rightDualTensorIso, rightDualIso, rightAdjointMate, Functor.map_comp]
  rfl

theorem quotientFunctor_map_rightDualTensorIso_inv (X Y : C) :
    I.quotientFunctor.map (rightDualTensorIso X Y).inv =
      (rightDualTensorIso (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).inv := by
  simp only [rightDualTensorIso, rightDualIso, rightAdjointMate, Functor.map_comp]
  rfl

theorem quotientFunctor_map_doubleDualTensorHom (X Y : C) :
    I.quotientFunctor.map (doubleDualTensorHom X Y) =
      doubleDualTensorHom (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) := by
  simp only [doubleDualTensorHom, Functor.map_comp, quotientFunctor_map_rightAdjointMate,
    quotientFunctor_map_rightDualTensorIso_inv]
  rfl

theorem quotientFunctor_map_rightAdjointMate_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    I.quotientFunctor.map (rightAdjointMate (rightAdjointMate f)) =
      rightAdjointMate (rightAdjointMate (I.quotientFunctor.map f)) := by
  simp only [rightAdjointMate, Functor.map_comp]
  rfl

theorem quotient_pivotalIso_naturality [PivotalCategoryB C] {X Y : C} (f : X ⟶ Y) :
    I.quotientFunctor.map f ≫ I.quotientFunctor.map (PivotalCategoryB.pivotalIso Y).hom =
      I.quotientFunctor.map (PivotalCategoryB.pivotalIso X).hom ≫
        rightAdjointMate (rightAdjointMate (I.quotientFunctor.map f)) := by
  rw [← quotientFunctor_map_rightAdjointMate_rightAdjointMate]
  exact ((I.quotientFunctor.map_comp _ _).symm.trans
    (congrArg I.quotientFunctor.map (PivotalCategoryB.pivotalIso_naturality f))).trans
    (I.quotientFunctor.map_comp _ _)

theorem quotient_pivotalIso_tensor [PivotalCategoryB C] (X Y : C) :
    I.quotientFunctor.map (PivotalCategoryB.pivotalIso (X ⊗ Y)).hom ≫
      doubleDualTensorHom (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) =
      I.quotientFunctor.map (PivotalCategoryB.pivotalIso X).hom ⊗ₘ
        I.quotientFunctor.map (PivotalCategoryB.pivotalIso Y).hom := by
  rw [← quotientFunctor_map_doubleDualTensorHom, ← quotientFunctor_map_tensorHom]
  exact (I.quotientFunctor.map_comp _ _).symm.trans
    (congrArg I.quotientFunctor.map (PivotalCategoryB.pivotalIso_tensor X Y))

/-- The pivotal structure of the quotient of a linear pivotal category by a tensor ideal: the
duals of the quotient are the images of the duals of the original category, with the images of
their coevaluations and evaluations, and the pivotal isomorphism of an object is the image of
its pivotal isomorphism in the original category.

See more: etingof-ostrik-semisimplification p.4
See more: barrett-westbury-pl-invariants p.7 -/
instance Quotient.pivotalCategory [PivotalCategoryB C] :
    @PivotalCategoryB I.Quotient _ _ I.quotientRightRigid where
  pivotalIso X := I.quotientFunctor.mapIso (PivotalCategoryB.pivotalIso X.as)
  pivotalIso_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    exact I.quotient_pivotalIso_naturality f
  pivotalIso_tensor := by
    rintro ⟨X⟩ ⟨Y⟩
    exact I.quotient_pivotalIso_tensor X Y

theorem quotientFunctor_map_pivotalIso_hom [PivotalCategoryB C] (X : C) :
    I.quotientFunctor.map (PivotalCategoryB.pivotalIso X).hom =
      (PivotalCategoryB.pivotalIso (I.quotientFunctor.obj X)).hom := rfl

theorem quotientFunctor_map_leftTrace [PivotalCategoryB C] {X : C} (f : X ⟶ X) :
    I.quotientFunctor.map (PivotalCategoryB.leftTrace f) =
      PivotalCategoryB.leftTrace (I.quotientFunctor.map f) := by
  simp only [PivotalCategoryB.leftTrace, Functor.map_comp]
  rfl

theorem quotientFunctor_map_rightTrace [PivotalCategoryB C] {X : C} (f : X ⟶ X) :
    I.quotientFunctor.map (PivotalCategoryB.rightTrace f) =
      PivotalCategoryB.rightTrace (I.quotientFunctor.map f) := by
  simp only [PivotalCategoryB.rightTrace, Functor.map_comp]
  rfl

end RightDuals

/-! ### Left duals, and the quotient of a rigid category -/

theorem quotient_leftDual_coevaluation_evaluation [LeftRigidCategory C] (X : C) :
    I.quotientFunctor.obj X ◁ I.quotientFunctor.map (η_ (ᘁX : C) X) ≫
      (α_ _ _ _).inv ≫ I.quotientFunctor.map (ε_ (ᘁX : C) X) ▷ I.quotientFunctor.obj X =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  change I.quotientFunctor.map (X ◁ η_ (ᘁX : C) X) ≫
    I.quotientFunctor.map (α_ _ _ _).inv ≫ I.quotientFunctor.map (ε_ (ᘁX : C) X ▷ X) =
    I.quotientFunctor.map (ρ_ _).hom ≫ I.quotientFunctor.map (λ_ _).inv
  simp only [← Functor.map_comp]
  exact congrArg I.quotientFunctor.map (ExactPairing.coevaluation_evaluation (ᘁX : C) X)

theorem quotient_leftDual_evaluation_coevaluation [LeftRigidCategory C] (X : C) :
    I.quotientFunctor.map (η_ (ᘁX : C) X) ▷ I.quotientFunctor.obj (ᘁX : C) ≫
      (α_ _ _ _).hom ≫ I.quotientFunctor.obj (ᘁX : C) ◁ I.quotientFunctor.map (ε_ (ᘁX : C) X) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  change I.quotientFunctor.map (η_ (ᘁX : C) X ▷ (ᘁX : C)) ≫
    I.quotientFunctor.map (α_ _ _ _).hom ≫ I.quotientFunctor.map ((ᘁX : C) ◁ ε_ (ᘁX : C) X) =
    I.quotientFunctor.map (λ_ _).hom ≫ I.quotientFunctor.map (ρ_ _).inv
  simp only [← Functor.map_comp]
  exact congrArg I.quotientFunctor.map (ExactPairing.evaluation_coevaluation (ᘁX : C) X)

/-- Left duals in the quotient of a left rigid linear monoidal category by a tensor ideal: the
left dual of an object, its coevaluation and its evaluation are the images of those of the
original category. -/
@[instance_reducible]
def quotientLeftRigid [LeftRigidCategory C] : LeftRigidCategory I.Quotient where
  leftDual X :=
    { leftDual := I.quotientFunctor.obj (ᘁX.as : C)
      exact :=
        { coevaluation' := I.quotientFunctor.map (η_ (ᘁX.as : C) X.as)
          evaluation' := I.quotientFunctor.map (ε_ (ᘁX.as : C) X.as)
          coevaluation_evaluation' := I.quotient_leftDual_coevaluation_evaluation X.as
          evaluation_coevaluation' := I.quotient_leftDual_evaluation_coevaluation X.as } }

/-- The quotient of a rigid linear monoidal category by a tensor ideal is rigid: the right dual
and the left dual of an object, with their coevaluations and evaluations, are the images of
those of the original category.

See more: etingof-ostrik-semisimplification p.4 -/
instance Quotient.rigidCategory [RigidCategory C] : RigidCategory I.Quotient where
  toRightRigidCategory := I.quotientRightRigid
  toLeftRigidCategory := I.quotientLeftRigid

theorem quotientFunctor_obj_leftDual [RigidCategory C] (X : C) :
    (ᘁ(I.quotientFunctor.obj X) : I.Quotient) = I.quotientFunctor.obj (ᘁX : C) := rfl

theorem quotientFunctor_map_leftDual_coevaluation [RigidCategory C] (X : C) :
    I.quotientFunctor.map (η_ (ᘁX : C) X) =
      η_ (ᘁ(I.quotientFunctor.obj X) : I.Quotient) (I.quotientFunctor.obj X) := rfl

theorem quotientFunctor_map_leftDual_evaluation [RigidCategory C] (X : C) :
    I.quotientFunctor.map (ε_ (ᘁX : C) X) =
      ε_ (ᘁ(I.quotientFunctor.obj X) : I.Quotient) (I.quotientFunctor.obj X) := rfl

end TensorIdeal

end CategoryTheory
