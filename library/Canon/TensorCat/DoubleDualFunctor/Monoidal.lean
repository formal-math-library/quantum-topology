/-
The monoidal structure of the canonical functor to the double dual.
-/
import Canon.TensorCat.DoubleDualFunctor

/-!
# The canonical functor to the double dual is monoidal

The unit constraint of the action makes the identity functor of `M` the action of `𝟙_ C`, and its
associativity constraint makes the composite of the actions of `X` and `Y` the action of `X ⊗ Y`.

* `TensorCat.doubleDualFunctorMonoidal k C M`: the monoidal structure of
  `TensorCat.doubleDualFunctor k C M` made of these constraints.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [IsMultitensor k C]

/-- The unit of the double dual is the image of the unit of `C`, by the unit constraint of the
action. -/
noncomputable def doubleDualFunctorUnitIso :
    𝟙_ (doubleDualTensorCat k C M) ≅ (doubleDualFunctor k C M).obj (𝟙_ C) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (λₗ m).symm)
    (fun {m m'} g => (actionUnitIso_inv_naturality g).symm)) (fun F m => by
    change 𝟙 _ ≫ F.toFunctor.map (λₗ m).inv = (λₗ (F.toFunctor.obj m)).inv ≫ _
    refine (Category.id_comp _).trans ?_
    change F.toFunctor.map (λₗ m).inv =
      (λₗ (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (𝟙_ C) m
    rw [Iso.eq_inv_comp, μₗ_unitality F.toFunctor m, Category.assoc, ← F.toFunctor.map_comp,
      Iso.hom_inv_id, F.toFunctor.map_id, Category.comp_id])

/-- The composite of the images of `X` and `Y` is the image of `X ⊗ Y`, by the associativity
constraint of the action. -/
noncomputable def doubleDualFunctorTensorIso (X Y : C) :
    (doubleDualFunctor k C M).obj X ⊗ (doubleDualFunctor k C M).obj Y ≅
      (doubleDualFunctor k C M).obj (X ⊗ Y) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (αₗ X Y m).symm)
    (fun {m m'} g => by
      change X ⊴ₗ Y ⊴ₗ g ≫ (αₗ X Y m').inv = (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ g
      simp)) (fun F m => by
    change (X ⊴ₗ μₗ F.toFunctor Y m ≫ μₗ F.toFunctor X (Y ⊙ₗ m)) ≫
        F.toFunctor.map (αₗ X Y m).inv =
      (αₗ X Y (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (X ⊗ Y) m
    rw [Iso.eq_inv_comp]
    simp only [Category.assoc]
    rw [← μₗ_associativity_assoc F.toFunctor X Y m]
    rw [← F.toFunctor.map_comp, Iso.hom_inv_id, F.toFunctor.map_id, Category.comp_id])

/-- The monoidal structure of the canonical functor to the double dual: at the unit it is
`λₗ⁻¹ : m ≅ 𝟙_ C ⊙ₗ m`, and at `X`, `Y` it is `αₗ⁻¹ : X ⊙ₗ Y ⊙ₗ m ≅ (X ⊗ Y) ⊙ₗ m`.

See more: egno-tensor-categories p.173 -/
noncomputable instance doubleDualFunctorMonoidal : (doubleDualFunctor k C M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := doubleDualFunctorUnitIso k C M
      μIso := doubleDualFunctorTensorIso k C M
      μIso_hom_natural_left := fun {X Y} f X' => ModuleEnd.hom_ext fun m => by
        change f ⊵ₗ (X' ⊙ₗ m) ≫ (αₗ Y X' m).inv = (αₗ X X' m).inv ≫ (f ▷ X') ⊵ₗ m
        simp
      μIso_hom_natural_right := fun {X Y} X' f => ModuleEnd.hom_ext fun m => by
        change X' ⊴ₗ (f ⊵ₗ m) ≫ (αₗ X' Y m).inv = (αₗ X' X m).inv ≫ (X' ◁ f) ⊵ₗ m
        simp
      associativity := fun X Y Z => ModuleEnd.hom_ext fun m => by
        change (αₗ X Y (Z ⊙ₗ m)).inv ≫ (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m =
          𝟙 _ ≫ X ⊴ₗ (αₗ Y Z m).inv ≫ (αₗ X (Y ⊗ Z) m).inv
        rw [Category.id_comp, ← cancel_epi (αₗ X Y (Z ⊙ₗ m)).hom,
          ← cancel_epi (αₗ (X ⊗ Y) Z m).hom, ← cancel_mono (αₗ X (Y ⊗ Z) m).hom,
          ← cancel_mono (X ⊴ₗ (αₗ Y Z m).hom)]
        simp [associator_actionHom]
      left_unitality := fun X => ModuleEnd.hom_ext fun m => by
        change 𝟙 _ = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) X m).inv ≫ (λ_ X).hom ⊵ₗ m
        simp
      right_unitality := fun X => ModuleEnd.hom_ext fun m => by
        change 𝟙 _ = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv ≫ (ρ_ X).hom ⊵ₗ m
        simp }

end TensorCat
