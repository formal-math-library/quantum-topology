import Canon.Published2.ModuleCategory.DualHom
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Lax module functors over a category with duals

Let a monoidal category `C` act on the categories `M` and `N`, and let `F : M ⥤ N` be a lax module
functor, with structure morphisms `x ⊙ F m ⟶ F (x ⊙ m)` that need not be invertible. If the objects
of `C` have right duals, then they are, so that `F` is a module functor.

## Main definitions

* `Published2.LaxModuleFunctor.leftLinear F`: the module functor that a lax module functor is.
-/

namespace Published2.LaxModuleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleCategory
open Functor.LaxLeftLinear

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N]
  [MonoidalLeftAction C N]

/-- The bijection of dual objects is natural in the first object. -/
private theorem comp_dualHomEquiv (x : C) {m m' n : M} (g : m ⟶ m') (f : xᘁ ⊙ₗ m' ⟶ n) :
    g ≫ dualHomEquiv x xᘁ m' n f = dualHomEquiv x xᘁ m n (xᘁ ⊴ₗ g ≫ f) := by
  have h : g ≫ (λₗ m').inv = (λₗ m).inv ≫ 𝟙_ C ⊴ₗ g := by simp
  have h' : (x ⊗ xᘁ) ⊴ₗ g ≫ (αₗ x xᘁ m').hom = (αₗ x xᘁ m).hom ≫ x ⊴ₗ xᘁ ⊴ₗ g := by simp
  change g ≫ _ ≫ _ = _ ≫ _
  rw [reassoc_of% h, action_exchange_assoc, reassoc_of% h', actionHomRight_comp]

/-- The structure morphism of `F` as an isomorphism: its inverse belongs under the duality of `x`
and `xᘁ` to the composite `xᘁ ⊙ F (x ⊙ m) ⟶ F (xᘁ ⊙ x ⊙ m) ⟶ F m`. -/
private def structureIso (F : M ⥤ N) [F.LaxLeftLinear C] (x : C) (m : M) :
    x ⊙ₗ F.obj m ≅ F.obj (x ⊙ₗ m) where
  hom := μₗ F x m
  inv := dualHomEquiv x xᘁ _ _
    (μₗ F xᘁ (x ⊙ₗ m) ≫ F.map ((dualHomEquiv x xᘁ (x ⊙ₗ m) m).symm (𝟙 (x ⊙ₗ m))))
  hom_inv_id := by
    have h : xᘁ ⊴ₗ μₗ F x m ≫ μₗ F xᘁ (x ⊙ₗ m) ≫
        F.map ((dualHomEquiv x xᘁ (x ⊙ₗ m) m).symm (𝟙 (x ⊙ₗ m))) =
        (dualHomEquiv x xᘁ _ _).symm (𝟙 (x ⊙ₗ F.obj m)) := by
      simp [dualHomEquiv]
    rw [comp_dualHomEquiv, h, Equiv.apply_symm_apply]
  inv_hom_id := by
    have h (f : xᘁ ⊙ₗ x ⊙ₗ m ⟶ m) :
        dualHomEquiv x xᘁ _ _ (μₗ F xᘁ (x ⊙ₗ m) ≫ F.map f) ≫ μₗ F x m =
          F.map (dualHomEquiv x xᘁ _ _ f) := by
      change (_ ≫ _ ≫ _ ≫ x ⊴ₗ (μₗ F xᘁ (x ⊙ₗ m) ≫ F.map f)) ≫ μₗ F x m = F.map (_ ≫ _ ≫ _ ≫ _)
      simp only [Category.assoc, actionHomRight_comp, μₗ_naturality_right, F.map_comp]
      rw [← μₗ_associativity_assoc, μₗ_naturality_left_assoc, μₗ_unitality_inv_assoc]
    rw [h, Equiv.apply_symm_apply, F.map_id]

/-- The **module functor that a lax module functor is** when the objects of `C` have right duals:
the structure morphism `x ⊙ F m ⟶ F (x ⊙ m)` is invertible, its inverse corresponding under the
duality of `x` and `xᘁ` to the composite `xᘁ ⊙ F (x ⊙ m) ⟶ F (xᘁ ⊙ x ⊙ m) ⟶ F m`.

See more: standard notion (Douglas, Schommer-Pries, Snyder, The balanced tensor product of module categories)
-/
@[instance_reducible]
def leftLinear (F : M ⥤ N) [F.LaxLeftLinear C] : F.LeftLinear C where
  δₗ x m := (structureIso F x m).inv
  δₗ_naturality_left f m := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (μₗ_naturality_left F f m).symm
  δₗ_naturality_right x _ _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (μₗ_naturality_right F x f).symm
  δₗ_associativity x y m := by
    have h := (structureIso F x (y ⊙ₗ m)).hom_inv_id
    have h' := congrArg (x ⊴ₗ ·) (structureIso F y m).hom_inv_id
    rw [Iso.inv_comp_eq]
    change _ = μₗ F (x ⊗ y) m ≫ _
    change μₗ F x (y ⊙ₗ m) ≫ _ = _ at h
    change x ⊴ₗ (μₗ F y m ≫ _) = _ at h'
    rw [μₗ_associativity_assoc, reassoc_of% h, ← actionHomRight_comp, h', actionHomRight_id,
      Category.comp_id]
  δₗ_unitality_inv m := by
    rw [Iso.eq_comp_inv]
    exact μₗ_unitality_inv F m
  μₗ_comp_δₗ x m := (structureIso F x m).hom_inv_id
  δₗ_comp_μₗ x m := (structureIso F x m).inv_hom_id

end Published2.LaxModuleFunctor
