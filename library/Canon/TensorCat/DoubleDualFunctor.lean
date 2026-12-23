/-
A module category as a module category over its dual category, and the canonical functor to
the double dual.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.TensorCat.DualTensorCategory

/-!
# The canonical functor to the double dual category

Let `C` act on a linear category `M`. The module endofunctors of `M`, which form the dual
category `C*_M`, act on `M` by evaluation, so the dual category of `C*_M` with respect to `M`
makes sense. An object `X` of `C` gives one of its objects: the functor `X ⊙ₗ -`, which commutes
with a module endofunctor `F` through the module structure of `F`.

* `TensorCat.ModuleEnd.evaluationAction`: the action of `C*_M` on `M` by evaluation.
* `TensorCat.doubleDualTensorCat k C M`: the dual category of `C*_M` with respect to `M`.
* `TensorCat.doubleDualFunctor k C M`: the canonical functor from `C` to the double dual.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

namespace ModuleEnd

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The dual category acts on the module category by evaluation: `F ⊙ₗ m` is `F m`, a morphism
of module endofunctors acts by its components, a module endofunctor acts on morphisms as the
functor that it is, and the associativity and unit constraints are identities.

See more: egno-tensor-categories p.173 -/
instance evaluationAction : MonoidalLeftAction (ModuleEnd k C M) M where
  actionObj F m := F.toFunctor.obj m
  actionHomLeft ν m := (natTrans ν).app m
  actionHomRight F _ _ g := F.toFunctor.map g
  actionAssocIso F G m := Iso.refl (F.toFunctor.obj (G.toFunctor.obj m))
  actionUnitIso m := Iso.refl m
  actionHomRight_id F m := F.toFunctor.map_id m
  id_actionHomLeft F m := rfl
  actionHom_comp := by
    intro c c' c'' d d' d'' f₁ f₂ g₁ g₂
    simp
  actionAssocIso_hom_naturality := by
    intro c₁ c₂ c₃ c₄ d₁ d₂ f g h
    simp [MonoidalCategory.tensorHom_def]
  actionUnitIso_hom_naturality := by
    intro d d' f
    simp
  whiskerLeft_actionHomLeft := by
    intro c c' c'' f d
    simp
  whiskerRight_actionHomLeft := by
    intro c c' c'' f d
    simp
  associator_actionHom := by
    intro c₁ c₂ c₃ d
    simp
  leftUnitor_actionHom := by
    intro c d
    simp
  rightUnitor_actionHom := by
    intro c d
    simp

@[simp]
theorem evaluation_actionObj (F : ModuleEnd k C M) (m : M) : F ⊙ₗ m = F.toFunctor.obj m := rfl

@[simp]
theorem evaluation_actionHomLeft {F G : ModuleEnd k C M} (ν : F ⟶ G) (m : M) :
    ν ⊵ₗ m = (natTrans ν).app m := rfl

@[simp]
theorem evaluation_actionHomRight (F : ModuleEnd k C M) {m m' : M} (g : m ⟶ m') :
    F ⊴ₗ g = F.toFunctor.map g := rfl

section Linear

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [ActionLinear k C M]

/-- For a bilinear action of `C`, evaluation is a bilinear action of the dual category. -/
instance evaluation_actionLinear : ActionLinear k (ModuleEnd k C M) M where
  add_actionHomLeft f g m := by simp
  actionHomRight_add F {_ _} f g := by simp
  smul_actionHomLeft r {_ _} f m := by simp
  actionHomRight_smul r F {_ _} f := by simp

end Linear

end ModuleEnd

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The double dual `(C*_M)*_M`: the dual tensor category of `C*_M` relative to `M`, on which
`C*_M` acts by evaluation. Its objects are the right exact `k`-linear endofunctors of `M` with
isomorphisms that commute them past every module endofunctor, its tensor product is composition.

Convention: `C` is any linear monoidal category and `M` any linear category with a bilinear action, where the source takes an exact module category over a multitensor category.

See more: egno-tensor-categories p.173 -/
def doubleDualTensorCat : LinearMonoidalCat k :=
  dualTensorCat k (ModuleEnd k C M) M

variable [IsMultitensor k C]

/-- The functor `X ⊙ₗ -` commutes with every module endofunctor `F` of `M` by the module
structure of `F`, so it is a module functor over the dual category. -/
@[instance_reducible]
def actionLeftDualLinear (X : C) : (actionLeft M X).LeftLinear (ModuleEnd k C M) where
  μₗ F m := δₗ F.toFunctor X m
  δₗ F m := μₗ F.toFunctor X m
  μₗ_naturality_left ν m := (ModuleEnd.δₗ_natTrans ν X m).symm
  μₗ_naturality_right F _ _ g := δₗ_naturality_right F.toFunctor X g
  μₗ_associativity F G m := by
    change δₗ (ModuleEnd.comp F G).toFunctor X m ≫ X ⊴ₗ 𝟙 _ = 𝟙 _ ≫ _
    simp [ModuleEnd.δₗ_comp]
    exact (Category.id_comp _).symm
  μₗ_unitality m := by
    change 𝟙 _ = δₗ (ModuleEnd.one : ModuleEnd k C M).toFunctor X m ≫ X ⊴ₗ 𝟙 _
    simp [ModuleEnd.δₗ_one]
  δₗ_naturality_left ν m := ModuleEnd.natTrans_μₗ ν X m
  δₗ_naturality_right F _ _ g := μₗ_naturality_right F.toFunctor X g
  δₗ_associativity F G m := by
    change μₗ (ModuleEnd.comp F G).toFunctor X m ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _
    simp [ModuleEnd.μₗ_comp]
    exact (Category.id_comp _).symm
  δₗ_unitality_inv m := by
    change 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ μₗ (ModuleEnd.one : ModuleEnd k C M).toFunctor X m
    simp [ModuleEnd.μₗ_one]
  μₗ_comp_δₗ F m := δₗ_comp_μₗ F.toFunctor X m
  δₗ_comp_μₗ F m := μₗ_comp_δₗ F.toFunctor X m

/-- The functor `X ⊙ₗ -` as a module endofunctor of `M` over the dual category. -/
def doubleDualObj (X : C) : ModuleEnd k (ModuleEnd k C M) M where
  toFunctor := actionLeft M X
  additive := ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) X f g⟩
  linear := ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r X f⟩
  preservesFiniteColimits := by
    obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
    exact preservesFiniteColimits_actionLeft M X
  leftLinear := actionLeftDualLinear k C M X

/-- The canonical functor `can : C ⥤ (C*_M)*_M` to the double dual: an object `X` goes to the
endofunctor `X ⊙ₗ -` of `M`, with the module structure `F (X ⊙ₗ m) ≅ X ⊙ₗ F m` given for each
`F` in `C*_M` by the module structure of `F`; a morphism `f` goes to the natural transformation
with components `f ⊵ₗ m`.

Convention: `C` is any multitensor category and `M` any linear category with a bilinear action, where the source takes a faithful exact module category, which makes it an equivalence; the monoidal structure of the source's tensor functor is the instance `doubleDualFunctorMonoidal` on this functor.

See more: egno-tensor-categories p.173 -/
def doubleDualFunctor : C ⥤ doubleDualTensorCat k C M where
  obj X := doubleDualObj k C M X
  map {X Y} f := ⟨(curriedAction C M).map f, fun F m => by
    change μₗ F.toFunctor X m ≫ F.toFunctor.map (f ⊵ₗ m) =
      f ⊵ₗ F.toFunctor.obj m ≫ μₗ F.toFunctor Y m
    exact (μₗ_naturality_left F.toFunctor f m).symm⟩
  map_id X := ModuleEnd.hom_ext fun m => id_actionHomLeft X m
  map_comp f g := ModuleEnd.hom_ext fun m => comp_actionHomLeft f g m

@[simp]
theorem doubleDualFunctor_obj_obj (X : C) (m : M) :
    (show ModuleEnd k (ModuleEnd k C M) M from (doubleDualFunctor k C M).obj X).toFunctor.obj m =
      X ⊙ₗ m := rfl

@[simp]
theorem doubleDualFunctor_map_app {X Y : C} (f : X ⟶ Y) (m : M) :
    (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C M)
      ((doubleDualFunctor k C M).map f)).app m = f ⊵ₗ m := rfl

end TensorCat
