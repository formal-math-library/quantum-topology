/-
Tests for unitary module functors.
-/
import Canon.Lemmas.Links2.UnitaryDual.TwistedIdentity
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Published2.UnitaryDual.ModuleFunctor
import Canon.TensorCat.Unitary.ModuleEquivalence.Sanity

/-!
# Tests for unitary module functors

A unitary module equivalence is a linear unitary module functor that is an equivalence.  The unitary
module functors from a category to itself contain the identity and are closed under composition.  If
only the unit object acts, they are the dagger functors from the category to itself.

For a category that acts on itself the functors `- ⊗ X` are unitary.  On graded vector spaces the
identity functor with a module structure twisted by a character is unitary only if the character has
absolute value one.
-/

namespace Published2.UnitaryDualSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.DaggerCategory UnitaryDual
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v₀ u₀ v₁ u₁ v₂ u₂ v u

section General

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C]
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [TensorCat.DaggerCategory M]
  [MonoidalLeftAction C M]

/-- A unitary module equivalence is a linear unitary module functor that is an equivalence. -/
theorem isUnitaryModuleEquivalence_iff {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear ℂ N]
    [TensorCat.DaggerCategory N] [MonoidalLeftAction C N] (F : M ⥤ N) [F.LeftLinear C] :
    IsUnitaryModuleEquivalence C F ↔
      F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧ IsUnitaryModuleFunctor C F :=
  Iff.rfl

/-- The unitary module functors from `M` to itself contain the identity and are closed under
composition. -/
theorem isMonoidal_unitaryModuleEnd : (unitaryModuleEnd C M).IsMonoidal where
  prop_unit := ⟨fun _ _ _ => rfl, fun c m => dagger_id (c ⊙ₗ m)⟩
  prop_tensor F G hF hG := ⟨fun _ _ f => (congrArg F.toFunctor.map (hG.1 f)).trans (hF.1 _),
    fun c m => by
      change dagger (μₗ F.toFunctor c (G.toFunctor.obj m) ≫ F.toFunctor.map (μₗ G.toFunctor c m)) =
        F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m)
      rw [dagger_comp, hF.2, ← hF.1, hG.2]⟩

/-- If only the unit object acts, by unitary isomorphisms, the unitary module functors from `M` to
itself are the dagger functors. -/
theorem unitaryModuleEnd_iff_isDaggerFunctor (hC : ∀ c : C, c = 𝟙_ C)
    (hM : ∀ m : M, dagger (λₗ[C] m).hom = (λₗ m).inv) (F : ModuleEnd ℂ C M) :
    unitaryModuleEnd C M F ↔ IsDaggerFunctor F.toFunctor := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun c m => ?_⟩⟩
  obtain rfl := hC c
  have h0 (m : M) : dagger (λₗ[C] m).inv = (λₗ m).hom := by rw [← hM, dagger_dagger]
  have h1 := congrArg dagger (μₗ_unitality_inv F.toFunctor (C := C) m)
  rw [dagger_comp, h0, ← h, h0] at h1
  rw [← cancel_mono (λₗ (F.toFunctor.obj m)).hom, h1, δₗ_unitality_hom]

end General

section Regular

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [∀ X : C, Limits.PreservesFiniteColimits (tensorRight X)]
  [TensorCat.DaggerCategory C]
  (hC : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
  (hα : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv)

include hC hα in
/-- Example. When `C` acts on itself the tensor product with an object on the right is unitary. -/
theorem unitaryModuleEnd_rightMul (X : C) : unitaryModuleEnd C C (rightMul ℂ C X) :=
  ⟨fun Y Z f => by
    change dagger f ▷ X = dagger (f ▷ X)
    rw [← tensorHom_id, ← tensorHom_id, hC, dagger_id],
  fun c m => by
    change dagger (α_ c m X).inv = (α_ c m X).hom
    rw [← hα, dagger_dagger]⟩

end Regular

section GradedVectorSpaces

open groupCohomology

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ) (χ : G →* ℂˣ)

/-- Example and counterexample. For graded vector spaces acting on themselves the identity functor
with the module structure twisted by a character is unitary if and only if the character has
absolute value one. -/
theorem unitaryModuleEnd_twistedIdentity_iff :
    unitaryModuleEnd (VecG ℂ ω) (VecG ℂ ω) (twistedIdentity ω χ) ↔ ∀ g, ‖(χ g : ℂ)‖ = 1 := by
  rw [← UnitaryModuleEquivalenceSanity.isUnitaryModuleEquivalence_twist_iff ω χ _ rfl]
  exact ⟨fun h => ⟨inferInstance, inferInstance, inferInstance, h⟩, fun h => h.2.2.2⟩

/-- Counterexample. The identity functor from the graded vector spaces with the conjugate transpose
to those with the adjoint for other inner products has unitary module structure and is not a dagger
functor. -/
theorem not_isUnitaryModuleFunctor_id_weighted :
    ∀ d : TensorCat.DaggerCategory (VecG ℂ ω), d = VecG.weightedDaggerCategory ω →
      ¬ @IsUnitaryModuleFunctor (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ VecG.instDaggerCategory _
        (VecG ℂ ω) _ _ _ d _ (𝟭 (VecG ℂ ω)) leftLinearId := by
  rintro _ rfl
  exact fun h => VecG.weightedAdjoint_unitDiag_ne (h.1 (VecG.unitDiag (ω := ω))).symm

end GradedVectorSpaces

end Published2.UnitaryDualSanity
