/-
Tests for module functors from the regular right module category.
-/
import Canon.Published3.ModuleCategory.RegularModuleFunctor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests of the isomorphism of a module functor with the action on its value at the unit

* At the unit object it is the inverse of the unit constraint, and this determines it.
* For the identity functor of a monoidal category it is the inverse of the left unitor.
* The constant functor with one point as value is no module functor on the category of types.
-/

namespace Published3.RegularModuleFunctorSanity

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction D M]

/-- The value at the unit object. -/
theorem hom_app_unit (F : D ⥤ M) [F.RightLinear D] :
    (regularModuleFunctorIso F).1.hom.app (𝟙_ D) = (ρᵣ (F.obj (𝟙_ D))).inv := by
  change F.map (λ_ (𝟙_ D)).inv ≫ δᵣ F (𝟙_ D) (𝟙_ D) = _
  have h : (ρᵣ (F.obj (𝟙_ D))).inv = F.map (ρ_ (𝟙_ D)).inv ≫ δᵣ F (𝟙_ D) (𝟙_ D) :=
    δᵣ_unitality_inv F (𝟙_ D)
  rw [h, unitors_inv_equal]

/-- No other morphism of module functors has this value at the unit object. -/
theorem hom_app_eq (F : D ⥤ M) [F.RightLinear D] (e : ∀ d, F.obj d ⟶ F.obj (𝟙_ D) ⊙ᵣ d)
    (he : ∀ {c d} (f : c ⟶ d), F.map f ≫ e d = e c ≫ F.obj (𝟙_ D) ⊴ᵣ f)
    (h : ∀ c d, μᵣ F c d ≫ e (c ⊗ d) = e c ⊵ᵣ d ≫ (αᵣ (F.obj (𝟙_ D)) c d).inv)
    (h1 : e (𝟙_ D) = (ρᵣ (F.obj (𝟙_ D))).inv) (d : D) :
    (regularModuleFunctorIso F).1.hom.app d = e d := by
  have h2 : (ρᵣ (F.obj (𝟙_ D))).inv ⊵ᵣ d ≫ (αᵣ (F.obj (𝟙_ D)) (𝟙_ D) d).inv =
      F.obj (𝟙_ D) ⊴ᵣ (λ_ d).inv := by
    rw [Iso.comp_inv_eq, ← cancel_mono ((ρᵣ (F.obj (𝟙_ D))).hom ⊵ᵣ d), Category.assoc,
      ← actionHom_leftUnitor, ← actionHomRight_comp, ← comp_actionHomLeft, Iso.inv_hom_id,
      Iso.inv_hom_id, actionHomRight_id, id_actionHomLeft]
  have h3 : μᵣ F (𝟙_ D) d ≫ e (𝟙_ D ⊗ d) = F.obj (𝟙_ D) ⊴ᵣ (λ_ d).inv := by rw [h, h1, h2]
  change F.map (λ_ d).inv ≫ δᵣ F (𝟙_ D) d = e d
  rw [← cancel_mono (F.obj (𝟙_ D) ⊴ᵣ (λ_ d).inv), ← he, Category.assoc, ← h3]
  congr 1
  exact Functor.RightLinear.δᵣ_comp_μᵣ_assoc F (𝟙_ D) d _

variable (D) in
/-- The identity functor is a module functor. -/
@[implicit_reducible]
def idRightLinear : (𝟭 D).RightLinear D where
  μᵣ d c := 𝟙 (d ⊗ c)
  δᵣ d c := 𝟙 (d ⊗ c)
  μᵣ_comp_δᵣ d c := Category.id_comp (𝟙 (d ⊗ c))
  δᵣ_comp_μᵣ d c := Category.id_comp (𝟙 (d ⊗ c))

/-- For the identity functor the isomorphism is the inverse of the left unitor. -/
theorem hom_app_id (d : D) : letI := idRightLinear D
    (regularModuleFunctorIso (𝟭 D)).1.hom.app d = (λ_ d).inv :=
  Category.comp_id _

/-- The constant functor with one point as value is no module functor on the category of types: a
module functor with this value at a point is the identity, up to an isomorphism. -/
theorem isEmpty_rightLinear_const : IsEmpty (((Functor.const Type).obj PUnit).RightLinear Type) :=
  ⟨fun h => by
    have e : PUnit ≅ PUnit × Bool :=
      (regularModuleFunctorIso ((Functor.const Type).obj PUnit)).1.app Bool
    have h1 : Function.Injective e.inv := ((isIso_iff_bijective e.inv).1 inferInstance).1
    have h2 := @h1 (⟨⟩, true) (⟨⟩, false) rfl
    simp at h2⟩

end Published3.RegularModuleFunctorSanity
