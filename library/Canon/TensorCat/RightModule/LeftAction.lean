import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.RightModule
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The module category of right modules

For an algebra `A` in a monoidal category `C` and an object `c` of `C`, the tensor product
`c ⊗ M` of `c` with a right `A`-module `M` is again a right `A`-module, with the action on the
second factor.  This makes the category `TensorCat.RightMod A` a left module category over `C`,
and a linear one when `C` is a linear monoidal category.

## Main definitions

* `TensorCat.RightMod.leftAction A`: the left action of `C` on right `A`-modules.
* `TensorCat.RightMod.actionLinear k A`: for a `k`-linear monoidal category `C` this action is
  `k`-bilinear on morphisms.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The tensor product of an object with a right module is unital. -/
theorem tensorLeft_act_one (c : C) (M : RightMod A) :
    (c ⊗ M.X) ◁ η[A] ≫ (α_ c M.X A).hom ≫ c ◁ M.act = (ρ_ (c ⊗ M.X)).hom := by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp, M.act_one]
  simp

/-- The tensor product of an object with a right module is associative. -/
theorem tensorLeft_act_mul (c : C) (M : RightMod A) :
    (c ⊗ M.X) ◁ μ[A] ≫ (α_ c M.X A).hom ≫ c ◁ M.act =
      (α_ (c ⊗ M.X) A A).inv ≫ ((α_ c M.X A).hom ≫ c ◁ M.act) ▷ A ≫
        (α_ c M.X A).hom ≫ c ◁ M.act := by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp, M.act_mul]
  monoidal

/-- The right module `c ⊗ M`: the action is that of `M` on the second factor. -/
abbrev tensorLeftObj (c : C) (M : RightMod A) : RightMod A where
  X := c ⊗ M.X
  act := (α_ c M.X A).hom ≫ c ◁ M.act
  act_one := tensorLeft_act_one c M
  act_mul := tensorLeft_act_mul c M

/-- A morphism of objects tensored with a right module is a morphism of right modules. -/
theorem whiskerRight_intertwine {c c' : C} (f : c ⟶ c') (M : RightMod A) :
    (tensorLeftObj c M).act ≫ f ▷ M.X = (f ▷ M.X) ▷ A ≫ (tensorLeftObj c' M).act := by
  change ((α_ c M.X A).hom ≫ c ◁ M.act) ≫ f ▷ M.X =
    (f ▷ M.X) ▷ A ≫ (α_ c' M.X A).hom ≫ c' ◁ M.act
  rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc]

/-- An object tensored with a morphism of right modules is a morphism of right modules. -/
theorem whiskerLeft_intertwine (c : C) {M N : RightMod A} (g : M ⟶ N) :
    (tensorLeftObj c M).act ≫ c ◁ g.1 = (c ◁ g.1) ▷ A ≫ (tensorLeftObj c N).act := by
  change ((α_ c M.X A).hom ≫ c ◁ M.act) ≫ c ◁ g.1 =
    (c ◁ g.1) ▷ A ≫ (α_ c N.X A).hom ≫ c ◁ N.act
  rw [Category.assoc, ← whiskerLeft_comp, g.2, whiskerLeft_comp,
    associator_naturality_middle_assoc]

/-- The associator is a morphism of right modules. -/
theorem associator_intertwine (c c' : C) (M : RightMod A) :
    (tensorLeftObj (c ⊗ c') M).act ≫ (α_ c c' M.X).hom =
      (α_ c c' M.X).hom ▷ A ≫ (tensorLeftObj c (tensorLeftObj c' M)).act := by
  change ((α_ (c ⊗ c') M.X A).hom ≫ (c ⊗ c') ◁ M.act) ≫ (α_ c c' M.X).hom =
    (α_ c c' M.X).hom ▷ A ≫ (α_ c (c' ⊗ M.X) A).hom ≫ c ◁ ((α_ c' M.X A).hom ≫ c' ◁ M.act)
  monoidal

/-- The inverse associator is a morphism of right modules. -/
theorem associator_inv_intertwine (c c' : C) (M : RightMod A) :
    (tensorLeftObj c (tensorLeftObj c' M)).act ≫ (α_ c c' M.X).inv =
      (α_ c c' M.X).inv ▷ A ≫ (tensorLeftObj (c ⊗ c') M).act := by
  change ((α_ c (c' ⊗ M.X) A).hom ≫ c ◁ ((α_ c' M.X A).hom ≫ c' ◁ M.act)) ≫ (α_ c c' M.X).inv =
    (α_ c c' M.X).inv ▷ A ≫ (α_ (c ⊗ c') M.X A).hom ≫ (c ⊗ c') ◁ M.act
  monoidal

/-- The left unitor is a morphism of right modules. -/
theorem leftUnitor_intertwine (M : RightMod A) :
    (tensorLeftObj (𝟙_ C) M).act ≫ (λ_ M.X).hom = (λ_ M.X).hom ▷ A ≫ M.act := by
  change ((α_ (𝟙_ C) M.X A).hom ≫ 𝟙_ C ◁ M.act) ≫ (λ_ M.X).hom = (λ_ M.X).hom ▷ A ≫ M.act
  monoidal

/-- The inverse left unitor is a morphism of right modules. -/
theorem leftUnitor_inv_intertwine (M : RightMod A) :
    M.act ≫ (λ_ M.X).inv = (λ_ M.X).inv ▷ A ≫ (tensorLeftObj (𝟙_ C) M).act := by
  change M.act ≫ (λ_ M.X).inv = (λ_ M.X).inv ▷ A ≫ (α_ (𝟙_ C) M.X A).hom ≫ 𝟙_ C ◁ M.act
  monoidal

variable (A) in
/-- The category of right `A`-modules in `C` as a left module category over the monoidal category
`C`: an object `c` sends a module `(M, ρ)` to `(c ⊗ M, (c ◁ ρ) ∘ α_{c,M,A})`, morphisms act by
the tensor product of `C`, and the associativity and unit constraints are the associator and the
left unitor of `C`.  When `C` is `k`-linear, so is `RightMod A` (`RightMod.linear`) and the action
is bilinear (`RightMod.actionLinear`): the linear module category of right modules.

Convention: a module category over an arbitrary monoidal category, no linearity assumed; for a linear monoidal category the linear structure is added by `RightMod.linear` and bilinearity is `RightMod.actionLinear`.

See more: dsps-dualizable-tensor-categories p.40
See more: egno-tensor-categories p.160 -/
instance leftAction : MonoidalLeftAction C (RightMod A) where
  actionObj := tensorLeftObj
  actionHomLeft f M := ⟨f ▷ M.X, whiskerRight_intertwine f M⟩
  actionHomRight c _ _ g := ⟨c ◁ g.1, whiskerLeft_intertwine c g⟩
  actionAssocIso c c' M :=
    { hom := ⟨(α_ c c' M.X).hom, associator_intertwine c c' M⟩
      inv := ⟨(α_ c c' M.X).inv, associator_inv_intertwine c c' M⟩
      hom_inv_id := hom_ext (α_ c c' M.X).hom_inv_id
      inv_hom_id := hom_ext (α_ c c' M.X).inv_hom_id }
  actionUnitIso M :=
    { hom := ⟨(λ_ M.X).hom, leftUnitor_intertwine M⟩
      inv := ⟨(λ_ M.X).inv, leftUnitor_inv_intertwine M⟩
      hom_inv_id := hom_ext (λ_ M.X).hom_inv_id
      inv_hom_id := hom_ext (λ_ M.X).inv_hom_id }
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := hom_ext (whiskerLeft_id _ _)
  id_actionHomLeft _ _ := hom_ext (id_whiskerRight _ _)
  actionHom_comp f₁ f₂ g₁ g₂ := hom_ext (by
    change (f₁ ≫ f₂) ▷ _ ≫ _ ◁ (g₁.1 ≫ g₂.1) = (f₁ ▷ _ ≫ _ ◁ g₁.1) ≫ f₂ ▷ _ ≫ _ ◁ g₂.1
    simp [whisker_exchange_assoc])
  actionAssocIso_hom_naturality f g h := hom_ext (by
    change ((f ⊗ₘ g) ▷ _ ≫ _ ◁ h.1) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ f ▷ _ ≫ _ ◁ (g ▷ _ ≫ _ ◁ h.1)
    simp [tensorHom_def])
  actionUnitIso_hom_naturality g := hom_ext (leftUnitor_naturality g.1).symm
  whiskerLeft_actionHomLeft c _ _ g M := hom_ext (by
    change (c ◁ g) ▷ M.X = (α_ _ _ _).hom ≫ c ◁ g ▷ M.X ≫ (α_ _ _ _).inv
    simp)
  whiskerRight_actionHomLeft c f M := hom_ext (by
    change (f ▷ c) ▷ M.X = (α_ _ _ _).hom ≫ f ▷ (c ⊗ M.X) ≫ (α_ _ _ _).inv
    simp)
  associator_actionHom c₁ c₂ c₃ M := hom_ext (pentagon c₁ c₂ c₃ M.X)
  leftUnitor_actionHom c M := hom_ext (by
    change (λ_ c).hom ▷ M.X = (α_ _ _ _).hom ≫ (λ_ _).hom
    simp)
  rightUnitor_actionHom c M := hom_ext (by
    change (ρ_ c).hom ▷ M.X = (α_ _ _ _).hom ≫ c ◁ (λ_ M.X).hom
    simp)

/-- Over a `k`-linear monoidal category the right modules form a `k`-linear module category: the
action is `k`-bilinear on morphisms. -/
theorem actionLinear (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (A : C) [MonObj A] :
    ActionLinear k C (RightMod A) where
  add_actionHomLeft _ _ _ := hom_ext (MonoidalPreadditive.add_whiskerRight ..)
  actionHomRight_add _ _ _ _ _ := hom_ext (MonoidalPreadditive.whiskerLeft_add ..)
  smul_actionHomLeft _ _ _ _ _ := hom_ext (MonoidalLinear.smul_whiskerRight ..)
  actionHomRight_smul _ _ _ _ _ := hom_ext (MonoidalLinear.whiskerLeft_smul ..)

end TensorCat.RightMod
