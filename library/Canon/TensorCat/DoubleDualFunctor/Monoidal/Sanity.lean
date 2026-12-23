import Canon.TensorCat.DoubleDualFunctor.Monoidal
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Tests for the monoidal structure of the canonical functor to the double dual

* Its structure morphisms are the constraints of the action, without signs or scalars.
* In the regular case its tensor constraint at the unit object is the identity of a product,
  up to the unit constraints, and its unit constraint composed with that of `C` is the identity.
* For rational vector spaces over themselves it regroups `x ⊗ (y ⊗ z)` as `(x ⊗ y) ⊗ z`, keeping
  the order of the factors, and sends `z` to `1 ⊗ z`.
-/

namespace TensorCat.DoubleDualMonoidalSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ v u

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [IsMultitensor k C]

/-- The monoidal structure of the canonical functor is made of the unit and associativity
constraints of the action, without signs or scalars. -/
theorem can_monoidal (X Y : C) (m : M) :
    (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C M)
        (Functor.LaxMonoidal.ε (doubleDualFunctor k C M))).app m = (λₗ m).inv ∧
      (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C M)
        (Functor.LaxMonoidal.μ (doubleDualFunctor k C M) X Y)).app m = (αₗ X Y m).inv :=
  ⟨rfl, rfl⟩

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultitensor k C]

/-- In the regular case the structure morphisms, read at the unit object and moved to `C` by
the unit constraints of `C`, are identities. -/
theorem can_monoidal_regular (X Y : C) :
    (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C C)
        (Functor.LaxMonoidal.μ (doubleDualFunctor k C C) X Y)).app (𝟙_ C) ≫ (ρ_ (X ⊗ Y)).hom =
        X ◁ (ρ_ Y).hom ∧
      (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C C)
        (Functor.LaxMonoidal.ε (doubleDualFunctor k C C))).app (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom =
        𝟙 (𝟙_ C) := by
  refine ⟨?_, ?_⟩
  · change (α_ X Y (𝟙_ C)).inv ≫ _ = _
    simp
  · change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = _
    rw [unitors_inv_equal, Iso.inv_hom_id]

end Regular

section Vectors

open scoped TensorProduct

/-- For rational vector spaces over themselves the tensor structure map is the regrouping of
three factors in their order, and the unit structure map puts a `1` in front. -/
theorem can_monoidal_vectors (X Y m : FGModuleCat.{0} ℚ) (x : X) (y : Y) (z : m) :
    haveI : IsMultitensor ℚ (FGModuleCat.{0} ℚ) :=
      (fgModuleCat_isFusion (k := ℚ)).toIsMultifusion.toIsMultitensor
    ((ModuleEnd.natTrans (k := ℚ) (C := ModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))
        (Functor.LaxMonoidal.μ (doubleDualFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)) X Y)).app
        m).hom.hom (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z)) = (x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z ∧
    ((ModuleEnd.natTrans (k := ℚ) (C := ModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))
        (Functor.LaxMonoidal.ε (doubleDualFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)))).app
        m).hom.hom z = (1 : ℚ) ⊗ₜ[ℚ] z := by
  constructor
  · rfl
  · rfl

end Vectors

end TensorCat.DoubleDualMonoidalSanity
