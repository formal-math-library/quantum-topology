import Canon.Lemmas.Pivotal.Ribbon
import Canon.TensorCat.Unitary
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The trace form of a ribbon category with a dagger

In a complex linear ribbon category with a dagger the trace gives a Hermitian form on every morphism
space. The category is unitary when these forms are positive definite.

## Main definitions

* `Published2.TraceForm.traceForm hu θ X Y`: the form `(f, g) ↦ tr (f ∘ g†)` on the morphisms
  `X ⟶ Y`, where `tr` is the trace of the ribbon structure `θ`.
-/

universe v u

namespace Published2.TraceForm

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [DaggerCategory C]

/-- The **trace form** `(f, g) ↦ tr (f ∘ g†)` on the morphisms from `X` to `Y` in a ribbon category
over `ℂ` with a dagger. Here `tr` is the trace of the ribbon structure `θ`, a number because the
endomorphisms of the unit object are numbers. The form is linear in `f` and antilinear in `g`.

See more: rowell-quantum-groups-unitary p.5
Convention: the form is written down for every automorphism `θ` of the identity functor and every dagger; it is Hermitian when the dagger respects the ribbon structure, as in the source. -/
noncomputable def traceForm (hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C)
    (X Y : C) : (X ⟶ Y) →ₗ[ℂ] (X ⟶ Y) →ₛₗ[starRingEnd ℂ] ℂ :=
  let tr : (Y ⟶ Y) →ₗ[ℂ] ℂ :=
    (LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C))) hu).symm ∘ₗ
      { toFun := ribbonTrace θ
        map_add' := ribbonTrace_add θ
        map_smul' := ribbonTrace_smul θ }
  ((Linear.comp Y X Y).flip.compr₂ tr).compl₂ DaggerCategory.dagger

/-- The form is the number of the trace of `f ∘ g†`. -/
theorem traceForm_eq_iff (hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C)
    {X Y : C} {f g : X ⟶ Y} {c : ℂ} :
    traceForm hu θ X Y f g = c ↔
      ribbonTrace θ (DaggerCategory.dagger g ≫ f) = c • 𝟙 (𝟙_ C) := by
  refine (LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C))) hu).symm_apply_eq.trans ?_
  change _ = algebraMap ℂ (End (𝟙_ C)) c ↔ _
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

end Published2.TraceForm
