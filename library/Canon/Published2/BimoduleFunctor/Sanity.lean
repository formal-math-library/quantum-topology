/-
Tests for the compatibility condition of bimodule functors.
-/
import Canon.Lemmas.Links2.BimoduleFunctor.TrivialAction
import Canon.Published2.BimoduleFunctor
import Canon.TensorCat.BimoduleFunctor

/-!
# Tests for the compatibility condition of bimodule functors

* The condition holds at the unit object, and at a tensor product if it holds at both factors.
* A right exact linear functor satisfies the condition if and only if it is a linear bimodule
  functor (`TensorCat.BimoduleFunctor`).
* For trivial actions with different middle associators the identity functor is a left and a right
  module functor, but not a bimodule functor.
-/

namespace Published2.BimoduleFunctorSanity

open CategoryTheory MonoidalCategory TensorCat BimoduleFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

section Properties

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D] [MonoidalCategory D]
  {M N : Type u} [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M] [Category.{v} N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory C D N]

/-- The condition holds at the unit object. -/
theorem compatible_unit (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D] (m : M) (d : D) :
    F.map (BimoduleCategory.middleAssocIso (𝟙_ C) m d).hom ≫ δₗ F (𝟙_ C) (m ⊙ᵣ d) ≫
        𝟙_ C ⊴ₗ δᵣ F m d =
      δᵣ F (𝟙_ C ⊙ₗ m) d ≫ δₗ F (𝟙_ C) m ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso (𝟙_ C) (F.obj m) d).hom := by
  rw [← cancel_mono (λₗ (F.obj m ⊙ᵣ d)).hom]
  simp only [Category.assoc, BimoduleCategory.triangle_left]
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc, ← F.map_comp_assoc,
    BimoduleCategory.triangle_left, δᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft,
    δₗ_unitality_hom]

/-- If the condition holds at two objects, then it holds at their tensor product. -/
theorem compatible_tensor (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D] {c c' : C}
    (h : ∀ (m : M) (d : D),
      F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F m d =
        δᵣ F (c ⊙ₗ m) d ≫ δₗ F c m ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c (F.obj m) d).hom)
    (h' : ∀ (m : M) (d : D),
      F.map (BimoduleCategory.middleAssocIso c' m d).hom ≫ δₗ F c' (m ⊙ᵣ d) ≫ c' ⊴ₗ δᵣ F m d =
        δᵣ F (c' ⊙ₗ m) d ≫ δₗ F c' m ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c' (F.obj m) d).hom)
    (m : M) (d : D) :
    F.map (BimoduleCategory.middleAssocIso (c ⊗ c') m d).hom ≫ δₗ F (c ⊗ c') (m ⊙ᵣ d) ≫
        (c ⊗ c') ⊴ₗ δᵣ F m d =
      δᵣ F ((c ⊗ c') ⊙ₗ m) d ≫ δₗ F (c ⊗ c') m ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso (c ⊗ c') (F.obj m) d).hom := by
  have n := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (δₗ F c' m) (𝟙 d)
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at n
  have t : (c ⊗ c') ⊴ₗ δᵣ F m d ≫ (αₗ c c' (F.obj m ⊙ᵣ d)).hom =
      (αₗ c c' (F.obj (m ⊙ᵣ d))).hom ≫ c ⊴ₗ c' ⊴ₗ δᵣ F m d := by simp
  rw [← cancel_mono (αₗ c c' (F.obj m ⊙ᵣ d)).hom]
  simp only [Category.assoc, ← BimoduleCategory.pentagon_left]
  rw [t, δₗ_associativity_assoc, ← F.map_comp_assoc, ← BimoduleCategory.pentagon_left, F.map_comp,
    F.map_comp, Category.assoc, Category.assoc, δₗ_naturality_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp, h' m d]
  simp only [MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% h (c' ⊙ₗ m) d, ← reassoc_of% n, δᵣ_naturality_left_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc]
  simp

end Properties

section Official

variable {k : Type w} [Field k] {C D : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] {M N : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory C D N]

/-- The linear bimodule functors of `TensorCat.BimoduleFunctor` satisfy the condition. -/
theorem isCompatible_toFunctor (F : TensorCat.BimoduleFunctor k C D M N) :
    IsCompatible C D F.toFunctor :=
  F.middle

/-- A right exact linear functor with both structures that satisfies the condition is a linear
bimodule functor. -/
def toBimoduleFunctor (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D] (hF : IsRightExactLinear k F)
    (h : IsCompatible C D F) : TensorCat.BimoduleFunctor k C D M N where
  toFunctor := F
  isRightExactLinear := hF
  middle := h

end Official

section Twisted

open TrivialAction

attribute [local instance] left right idLeft idRight

/-- The identity functor, with identities as lineators, is a bimodule functor from the middle
associators of `s` to those of `t` only if `s = t`. -/
theorem isCompatible_id_iff (s t : ℤ) :
    @IsCompatible (Discrete (Multiplicative ℤ)) (Discrete (Multiplicative ℤ)) _ _ _ _ _ _ _ _ _
      (twisted s) _ _ _ (twisted t) (𝟭 (SingleObj (Multiplicative ℤ))) _ _ ↔ s = t := by
  constructor
  · intro h
    have h₁ := h ⟨.ofAdd 1⟩ (SingleObj.star _) ⟨.ofAdd 1⟩
    change (0 + 0 : ℤ) + s * 1 * 1 = (t * 1 * 1 + 0) + 0 at h₁
    simpa using h₁
  · rintro rfl c m d
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

end Twisted

end Published2.BimoduleFunctorSanity
