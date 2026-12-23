/-
Categories of diagrams in a category with actions, with the actions given pointwise.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Pointwise actions on diagrams

The diagrams of a small shape in a category with a left action, a right action or both carry
these actions pointwise, and a reindexing commutes with them strictly.

* `RigidField.pointwiseLeft`, `pointwiseRight`, `pointwiseBimodule`: the actions.
* `RigidField.whiskeringLeftLinear`, `whiskeringRightLinear`: reindexing is linear.
* `RigidField.constLeftLinear`, `constRightLinear`: constant diagrams are linear.
-/

namespace BraidedDualizability.RigidField

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {J J' : Type u} [SmallCategory J] [SmallCategory J']
  {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D]
  {M : Type (u + 1)} [Category.{u} M]

section Left

variable [MonoidalLeftAction C M]

variable (J C M) in
/-- The left action on diagrams, pointwise. -/
@[instance_reducible]
def pointwiseLeft : MonoidalLeftAction C (J ⥤ M) where
  actionObj c X :=
    { obj := fun j => c ⊙ₗ X.obj j
      map := fun f => c ⊴ₗ X.map f
      map_id := fun j => by simp
      map_comp := fun f g => by simp }
  actionHomLeft f X :=
    { app := fun j => f ⊵ₗ X.obj j
      naturality := fun _ _ g => MonoidalLeftAction.action_exchange f (X.map g) }
  actionHomRight c _ _ φ :=
    { app := fun j => c ⊴ₗ φ.app j
      naturality := fun _ _ g => by
        simp [← MonoidalLeftAction.actionHomRight_comp] }
  actionHom {_ c' X _} f φ :=
    { app := fun j => f ⊙ₗₘ φ.app j
      naturality := fun _ _ g => by
        simp [← MonoidalLeftAction.id_actionHom, ← MonoidalLeftAction.actionHom_comp] }
  actionAssocIso c c' X :=
    NatIso.ofComponents (fun j => αₗ c c' (X.obj j)) fun g => by simp
  actionUnitIso X :=
    NatIso.ofComponents (fun j => λₗ (X.obj j)) fun g =>
      (MonoidalLeftAction.actionUnitIso_hom_naturality (X.map g)).symm
  actionHom_def f φ := by ext j; exact MonoidalLeftAction.actionHom_def _ _
  actionHomRight_id c X := by ext j; exact MonoidalLeftAction.actionHomRight_id _ _
  id_actionHomLeft c X := by ext j; exact MonoidalLeftAction.id_actionHomLeft _ _
  actionHom_comp f₁ f₂ g₁ g₂ := by ext j; exact MonoidalLeftAction.actionHom_comp _ _ _ _
  actionAssocIso_hom_naturality f g h := by
    ext j; exact MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _
  actionUnitIso_hom_naturality f := by
    ext j; exact MonoidalLeftAction.actionUnitIso_hom_naturality _
  whiskerLeft_actionHomLeft c _ _ f X := by
    ext j; exact MonoidalLeftAction.whiskerLeft_actionHomLeft _ _ _
  whiskerRight_actionHomLeft c f X := by
    ext j; exact MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _
  associator_actionHom a b c X := by
    ext j; exact MonoidalLeftAction.associator_actionHom _ _ _ _
  leftUnitor_actionHom c X := by ext j; exact MonoidalLeftAction.leftUnitor_actionHom _ _
  rightUnitor_actionHom c X := by ext j; exact MonoidalLeftAction.rightUnitor_actionHom _ _

end Left

section Right

variable [MonoidalRightAction D M]

variable (J D M) in
/-- The right action on diagrams, pointwise. -/
@[instance_reducible]
def pointwiseRight : MonoidalRightAction D (J ⥤ M) where
  actionObj X d :=
    { obj := fun j => X.obj j ⊙ᵣ d
      map := fun f => X.map f ⊵ᵣ d
      map_id := fun j => by simp
      map_comp := fun f g => by simp }
  actionHomRight X _ _ f :=
    { app := fun j => X.obj j ⊴ᵣ f
      naturality := fun _ _ g => (MonoidalRightAction.action_exchange (X.map g) f).symm }
  actionHomLeft φ d :=
    { app := fun j => φ.app j ⊵ᵣ d
      naturality := fun _ _ g => by
        simp [← MonoidalRightAction.comp_actionHomLeft] }
  actionHom φ f :=
    { app := fun j => φ.app j ⊙ᵣₘ f
      naturality := fun _ _ g => by
        simp [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_comp] }
  actionAssocIso X d d' :=
    NatIso.ofComponents (fun j => αᵣ (X.obj j) d d') fun g => by simp
  actionUnitIso X :=
    NatIso.ofComponents (fun j => ρᵣ (X.obj j)) fun g =>
      (MonoidalRightAction.actionUnitIso_hom_naturality (X.map g)).symm
  actionHom_def f g := by ext j; exact MonoidalRightAction.actionHom_def _ _
  actionHomRight_id c X := by ext j; exact MonoidalRightAction.actionHomRight_id _ _
  id_actionHomLeft c X := by ext j; exact MonoidalRightAction.id_actionHomLeft _ _
  actionHom_comp f₁ f₂ g₁ g₂ := by ext j; exact MonoidalRightAction.actionHom_comp _ _ _ _
  actionAssocIso_hom_naturality f g h := by
    ext j; exact MonoidalRightAction.actionAssocIso_hom_naturality _ _ _
  actionUnitIso_hom_naturality f := by
    ext j; exact MonoidalRightAction.actionUnitIso_hom_naturality _
  actionHomRight_whiskerRight f c X := by
    ext j; exact MonoidalRightAction.actionHomRight_whiskerRight _ _ _
  whiskerRight_actionHomLeft c _ _ f X := by
    ext j; exact MonoidalRightAction.whiskerRight_actionHomLeft _ _ _
  actionHom_associator a b c X := by
    ext j; exact MonoidalRightAction.actionHom_associator _ _ _ _
  actionHom_leftUnitor c X := by ext j; exact MonoidalRightAction.actionHom_leftUnitor _ _
  actionHom_rightUnitor c X := by ext j; exact MonoidalRightAction.actionHom_rightUnitor _ _

end Right

variable [MonoidalLeftAction C M] [MonoidalRightAction D M]

attribute [local instance] pointwiseLeft pointwiseRight

omit [MonoidalRightAction D M] in
@[local simp]
theorem pointwise_actionObj_left (c : C) (X : J ⥤ M) (j : J) :
    (c ⊙ₗ X).obj j = c ⊙ₗ X.obj j := rfl

omit [MonoidalRightAction D M] in
@[local simp]
theorem pointwise_actionObj_map_left (c : C) (X : J ⥤ M) {i j : J} (f : i ⟶ j) :
    (c ⊙ₗ X).map f = c ⊴ₗ X.map f := rfl

omit [MonoidalRightAction D M] in
@[local simp]
theorem pointwise_actionHomLeft_left {c c' : C} (f : c ⟶ c') (X : J ⥤ M) (j : J) :
    (f ⊵ₗ X).app j = f ⊵ₗ X.obj j := rfl

omit [MonoidalRightAction D M] in
@[local simp]
theorem pointwise_actionHomRight_left (c : C) {X Y : J ⥤ M} (f : X ⟶ Y) (j : J) :
    (c ⊴ₗ f).app j = c ⊴ₗ f.app j := rfl

omit [MonoidalRightAction D M] in
@[local simp]
theorem pointwise_actionAssocIso_left (c c' : C) (X : J ⥤ M) (j : J) :
    (αₗ c c' X).hom.app j = (αₗ c c' (X.obj j)).hom := rfl

omit [MonoidalRightAction D M] in
@[local simp]
theorem pointwise_actionUnitIso_left (X : J ⥤ M) (j : J) :
    (λₗ[C] X).hom.app j = (λₗ[C] (X.obj j)).hom := rfl

omit [MonoidalRightAction D M] in
@[local simp]
theorem pointwise_actionUnitIso_inv_left (X : J ⥤ M) (j : J) :
    (λₗ[C] X).inv.app j = (λₗ[C] (X.obj j)).inv := rfl

omit [MonoidalLeftAction C M] in
@[local simp]
theorem pointwise_actionObj_right (X : J ⥤ M) (d : D) (j : J) :
    (X ⊙ᵣ d).obj j = X.obj j ⊙ᵣ d := rfl

omit [MonoidalLeftAction C M] in
@[local simp]
theorem pointwise_actionObj_map_right (X : J ⥤ M) (d : D) {i j : J} (f : i ⟶ j) :
    (X ⊙ᵣ d).map f = X.map f ⊵ᵣ d := rfl

omit [MonoidalLeftAction C M] in
@[local simp]
theorem pointwise_actionHomRight_right {d d' : D} (X : J ⥤ M) (f : d ⟶ d') (j : J) :
    (X ⊴ᵣ f).app j = X.obj j ⊴ᵣ f := rfl

omit [MonoidalLeftAction C M] in
@[local simp]
theorem pointwise_actionHomLeft_right {X Y : J ⥤ M} (f : X ⟶ Y) (d : D) (j : J) :
    (f ⊵ᵣ d).app j = f.app j ⊵ᵣ d := rfl

omit [MonoidalLeftAction C M] in
@[local simp]
theorem pointwise_actionAssocIso_right (X : J ⥤ M) (d d' : D) (j : J) :
    (αᵣ X d d').hom.app j = (αᵣ (X.obj j) d d').hom := rfl

omit [MonoidalLeftAction C M] in
@[local simp]
theorem pointwise_actionUnitIso_right (X : J ⥤ M) (j : J) :
    (ρᵣ[D] X).hom.app j = (ρᵣ[D] (X.obj j)).hom := rfl

omit [MonoidalLeftAction C M] in
@[local simp]
theorem pointwise_actionUnitIso_inv_right (X : J ⥤ M) (j : J) :
    (ρᵣ[D] X).inv.app j = (ρᵣ[D] (X.obj j)).inv := rfl

variable (J C D M) in
/-- The bimodule structure on diagrams, pointwise. -/
@[instance_reducible]
def pointwiseBimodule [TensorCat.BimoduleCategory C D M] :
    TensorCat.BimoduleCategory C D (J ⥤ M) where
  middleAssocIso c X d :=
    NatIso.ofComponents
      (fun j => TensorCat.BimoduleCategory.middleAssocIso c (X.obj j) d) fun g => by
      have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (X.map g) (𝟙 d)
      simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h
      exact h
  middleAssocIso_hom_naturality f g h := by
    ext j; exact TensorCat.BimoduleCategory.middleAssocIso_hom_naturality _ _ _
  pentagon_left c c' X d := by
    ext j; exact TensorCat.BimoduleCategory.pentagon_left _ _ _ _
  pentagon_right c X d d' := by
    ext j; exact TensorCat.BimoduleCategory.pentagon_right _ _ _ _
  triangle_left X d := by ext j; exact TensorCat.BimoduleCategory.triangle_left _ _
  triangle_right c X := by ext j; exact TensorCat.BimoduleCategory.triangle_right _ _

variable (φ : J' ⥤ J)

/-- Reindexing commutes strictly with the left actions. -/
@[instance_reducible]
def whiskeringLeftLinear : ((Functor.whiskeringLeft J' J M).obj φ).LeftLinear C where
  μₗ _ X := ⟨fun _ => 𝟙 _, fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  δₗ _ X := ⟨fun _ => 𝟙 _, fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  μₗ_comp_δₗ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  δₗ_comp_μₗ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  μₗ_naturality_left := by
    intros; ext j; simp
  μₗ_naturality_right := by
    intros; ext j; simp
  μₗ_associativity := by
    intros; ext j; simp
  μₗ_unitality := by
    intros; ext j; simp
  δₗ_naturality_left := by
    intros; ext j; simp
  δₗ_naturality_right := by
    intros; ext j; simp
  δₗ_associativity := by
    intros; ext j; simp
  δₗ_unitality_inv := by
    intros; ext j; simp

/-- Reindexing commutes strictly with the right actions. -/
@[instance_reducible]
def whiskeringRightLinear : ((Functor.whiskeringLeft J' J M).obj φ).RightLinear D where
  μᵣ X _ := ⟨fun _ => 𝟙 _, fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  δᵣ X _ := ⟨fun _ => 𝟙 _, fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  μᵣ_comp_δᵣ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  δᵣ_comp_μᵣ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  μᵣ_naturality_left := by
    intros; ext j; simp
  μᵣ_naturality_right := by
    intros; ext j; simp
  μᵣ_associativity := by
    intros; ext j; simp
  μᵣ_unitality := by
    intros; ext j; simp
  δᵣ_naturality_left := by
    intros; ext j; simp
  δᵣ_naturality_right := by
    intros; ext j; simp
  δᵣ_associativity := by
    intros; ext j; simp
  δᵣ_unitality_inv := by
    intros; ext j; simp

/-- Constant diagrams commute strictly with the left actions. -/
@[instance_reducible]
def constLeftLinear : (Functor.const J : M ⥤ J ⥤ M).LeftLinear C where
  μₗ _ X := ⟨fun _ => 𝟙 _, fun _ _ _ => by simp⟩
  δₗ _ X := ⟨fun _ => 𝟙 _, fun _ _ _ => by simp⟩
  μₗ_comp_δₗ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  δₗ_comp_μₗ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  μₗ_naturality_left := by
    intros; ext j; simp
  μₗ_naturality_right := by
    intros; ext j; simp
  μₗ_associativity := by
    intros; ext j; simp
  μₗ_unitality := by
    intros; ext j; simp
  δₗ_naturality_left := by
    intros; ext j; simp
  δₗ_naturality_right := by
    intros; ext j; simp
  δₗ_associativity := by
    intros; ext j; simp
  δₗ_unitality_inv := by
    intros; ext j; simp

/-- Constant diagrams commute strictly with the right actions. -/
@[instance_reducible]
def constRightLinear : (Functor.const J : M ⥤ J ⥤ M).RightLinear D where
  μᵣ X _ := ⟨fun _ => 𝟙 _, fun _ _ _ => by simp⟩
  δᵣ X _ := ⟨fun _ => 𝟙 _, fun _ _ _ => by simp⟩
  μᵣ_comp_δᵣ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  δᵣ_comp_μᵣ _ _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  μᵣ_naturality_left := by
    intros; ext j; simp
  μᵣ_naturality_right := by
    intros; ext j; simp
  μᵣ_associativity := by
    intros; ext j; simp
  μᵣ_unitality := by
    intros; ext j; simp
  δᵣ_naturality_left := by
    intros; ext j; simp
  δᵣ_naturality_right := by
    intros; ext j; simp
  δᵣ_associativity := by
    intros; ext j; simp
  δᵣ_unitality_inv := by
    intros; ext j; simp

/-- Evaluation commutes strictly with the left actions. -/
@[instance_reducible]
def evaluationLeftLinear (j : J) : ((evaluation J M).obj j).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.comp_id _
  δₗ_comp_μₗ _ _ := Category.comp_id _
  μₗ_naturality_left := by intros; simp
  μₗ_naturality_right := by intros; simp
  μₗ_associativity := by intros; simp
  μₗ_unitality := by intros; simp
  δₗ_naturality_left := by intros; simp
  δₗ_naturality_right := by intros; simp
  δₗ_associativity := by intros; simp
  δₗ_unitality_inv := by intros; simp

/-- Evaluation commutes strictly with the right actions. -/
@[instance_reducible]
def evaluationRightLinear (j : J) : ((evaluation J M).obj j).RightLinear D where
  μᵣ _ _ := 𝟙 _
  δᵣ _ _ := 𝟙 _
  μᵣ_comp_δᵣ _ _ := Category.comp_id _
  δᵣ_comp_μᵣ _ _ := Category.comp_id _
  μᵣ_naturality_left := by intros; simp
  μᵣ_naturality_right := by intros; simp
  μᵣ_associativity := by intros; simp
  μᵣ_unitality := by intros; simp
  δᵣ_naturality_left := by intros; simp
  δᵣ_naturality_right := by intros; simp
  δᵣ_associativity := by intros; simp
  δᵣ_unitality_inv := by intros; simp

end BraidedDualizability.RigidField
