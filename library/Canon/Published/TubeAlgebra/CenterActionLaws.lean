/-
The laws of the action of the tube algebra on a half-braided object.
-/
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Published.TubeAlgebra.CenterAction

/-!
# The laws of the action of the tube algebra on a half-braided object

Let `X` be an object of the Drinfeld centre of a pivotal linear monoidal category. This file gives
the operators of a cut net on the morphisms into and out of `X` and shows that they are functorial:
the net of radial strands acts as the identity, and a composite of nets acts by the composite of
their operators.

* `Published.TubeAlgebra.actionOnHomTo_mk`, `Published.TubeAlgebra.actionOnHomFrom_mk`: the
  operators of a cut net.
* `actionOnHomTo_id`, `actionOnHomTo_comp`, `actionOnHomFrom_id`, `actionOnHomFrom_comp`: the laws
  of an action.
-/

universe w v u

namespace Published.TubeAlgebra

open CategoryTheory MonoidalCategory DirectSum TensorCat

attribute [local instance] PivotalCategoryB.leftDualPairing

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding of an object of the Drinfeld centre at the unit object is the unit
constraint. -/
theorem halfBraiding_unitObj (X : DrinfeldCenter C) :
    (DrinfeldCenter.halfBraiding X (𝟙_ C)).hom =
      (ρ_ ((DrinfeldCenter.forget C).obj X)).hom ≫
        (λ_ ((DrinfeldCenter.forget C).obj X)).inv :=
  HalfBraiding.β_unit_hom (Sigma.snd (show Center C from X))

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The left partial trace over the unit object only removes the unit object. -/
theorem leftPartialTrace_unit {V W : C} (g : 𝟙_ C ⊗ V ⟶ 𝟙_ C ⊗ W) :
    @Pivotal.leftPartialTrace C _ _ (𝟙_ C)
      (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) _
      (PivotalCategoryB.leftDualPairing (𝟙_ C)) V W g = (λ_ V).inv ≫ g ≫ (λ_ W).hom := by
  have h := @Pivotal.leftPartialTrace_eq_of_matesAgree C _ _ (𝟙_ C) (𝟙_ C)
    (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) _ _ _
    (PivotalCategoryB.leftDualPairing (𝟙_ C)) PivotalCategoryB.matesAgree_id_unit V W g
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [← h]
  dsimp only [Pivotal.leftPartialTrace]
  rw [hη, hε]
  monoidal

/-- The right partial trace over the unit object only removes the unit object. -/
theorem rightPartialTrace_unit {V W : C} (g : V ⊗ 𝟙_ C ⟶ W ⊗ 𝟙_ C) :
    @Pivotal.rightPartialTrace C _ _ (𝟙_ C)
      (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) _
      (PivotalCategoryB.leftDualPairing (𝟙_ C)) V W g = (ρ_ V).inv ≫ g ≫ (ρ_ W).hom := by
  have h := @Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ (𝟙_ C) (𝟙_ C)
    (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) _ _ _
    (PivotalCategoryB.leftDualPairing (𝟙_ C)) PivotalCategoryB.matesAgree_id_unit V W g
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [← h]
  dsimp only [Pivotal.rightPartialTrace]
  rw [hη, hε]
  monoidal

end Trace

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The operator of a cut net on the morphisms into an object of the Drinfeld centre. -/
theorem actionOnHomTo_mk (X : DrinfeldCenter C) {V W : C} (S : C) (f : S ⊗ V ⟶ W ⊗ S)
    (s : W ⟶ (DrinfeldCenter.forget C).obj X) :
    actionOnHomTo k X V W (Tube.mk k S f) s = Pivotal.leftPartialTrace S (Sᘁ : C)
      (f ≫ s ▷ S ≫ (DrinfeldCenter.halfBraiding X S).hom) := by
  classical
  have h : actionOnHomTo k X V W (Tube.mk k S f) = loopTo k X V W S f := by
    change (Tube.slide k V W).liftQ _ _ ((Tube.slide k V W).mkQ
      (lof k C (fun S => (S ⊗ V ⟶ W ⊗ S)) S f)) = _
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, toModule_lof]
  rw [h]
  rfl

/-- The operator of a cut net on the morphisms out of an object of the Drinfeld centre. -/
theorem actionOnHomFrom_mk (X : DrinfeldCenter C) {V W : C} (S : C) (f : S ⊗ V ⟶ W ⊗ S)
    (s : (DrinfeldCenter.forget C).obj X ⟶ V) :
    actionOnHomFrom k X V W (Tube.mk k S f) s = Pivotal.rightPartialTrace S (Sᘁ : C)
      ((DrinfeldCenter.halfBraiding X S).hom ≫ S ◁ s ≫ f) := by
  classical
  have h : actionOnHomFrom k X V W (Tube.mk k S f) = loopFrom k X V W S f := by
    change (Tube.slide k V W).liftQ _ _ ((Tube.slide k V W).mkQ
      (lof k C (fun S => (S ⊗ V ⟶ W ⊗ S)) S f)) = _
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, toModule_lof]
  rw [h]
  rfl

/-- The net of radial strands acts as the identity on the morphisms into `X`. -/
theorem actionOnHomTo_id (X : DrinfeldCenter C) (V : C) :
    actionOnHomTo k X V V (Tube.id k V) = .id := by
  ext s
  rw [Tube.id, actionOnHomTo_mk, leftPartialTrace_unit, halfBraiding_unitObj, LinearMap.id_apply]
  monoidal

/-- The net of radial strands acts as the identity on the morphisms out of `X`. -/
theorem actionOnHomFrom_id (X : DrinfeldCenter C) (V : C) :
    actionOnHomFrom k X V V (Tube.id k V) = .id := by
  ext s
  rw [Tube.id, actionOnHomFrom_mk, rightPartialTrace_unit, halfBraiding_unitObj,
    LinearMap.id_apply]
  monoidal

/-- On the morphisms into `X`, a composite of nets acts by its second net and then by its
first. -/
theorem actionOnHomTo_comp (X : DrinfeldCenter C) {U V W : C} (f : Tube.Hom k U V)
    (g : Tube.Hom k V W) :
    actionOnHomTo k X U W (Tube.comp k U V W f g) =
      actionOnHomTo k X U V f ∘ₗ actionOnHomTo k X V W g := by
  induction f using Tube.Hom.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb, LinearMap.add_comp]
  | mk S f =>
    induction g using Tube.Hom.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.comp_add]
    | mk T g =>
      ext s
      rw [Tube.comp_mk_mk, actionOnHomTo_mk, LinearMap.comp_apply, actionOnHomTo_mk,
        actionOnHomTo_mk, ← Pivotal.leftPartialTrace_eq_of_matesAgree (T ⊗ S)
          ((Sᘁ : C) ⊗ (Tᘁ : C)) ((T ⊗ S)ᘁ : C)
          (PivotalCategoryB.matesAgree_id_tensor_rightDual T S),
        Pivotal.leftPartialTrace_tensor, ← Pivotal.leftPartialTrace_whiskerRight,
        ← Pivotal.leftPartialTrace_comp_right, ← Pivotal.leftPartialTrace_comp_left,
        DrinfeldCenter.halfBraiding_tensor]
      congr 2
      monoidal

/-- On the morphisms out of `X`, a composite of nets acts by its first net and then by its
second. -/
theorem actionOnHomFrom_comp (X : DrinfeldCenter C) {U V W : C} (f : Tube.Hom k U V)
    (g : Tube.Hom k V W) :
    actionOnHomFrom k X U W (Tube.comp k U V W f g) =
      actionOnHomFrom k X V W g ∘ₗ actionOnHomFrom k X U V f := by
  induction f using Tube.Hom.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb, LinearMap.comp_add]
  | mk S f =>
    induction g using Tube.Hom.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.add_comp]
    | mk T g =>
      ext s
      rw [Tube.comp_mk_mk, actionOnHomFrom_mk, LinearMap.comp_apply, actionOnHomFrom_mk,
        actionOnHomFrom_mk, ← Pivotal.rightPartialTrace_eq_of_matesAgree (T ⊗ S)
          ((Sᘁ : C) ⊗ (Tᘁ : C)) ((T ⊗ S)ᘁ : C)
          (PivotalCategoryB.matesAgree_id_tensor_rightDual T S),
        Pivotal.rightPartialTrace_tensor, ← Pivotal.rightPartialTrace_whiskerLeft,
        ← Pivotal.rightPartialTrace_comp_right, ← Pivotal.rightPartialTrace_comp_left,
        DrinfeldCenter.halfBraiding_tensor]
      congr 2
      monoidal

end Published.TubeAlgebra
