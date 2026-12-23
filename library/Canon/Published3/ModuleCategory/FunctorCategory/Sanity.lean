/-
Tests of the category of cocontinuous module functors.
-/
import Canon.Lemmas.Links3.ModuleCategory.RegularModule
import Canon.Lemmas.Links3.ModuleCategory.TrivialAction
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Published3.ModuleCategory.FunctorCategory

/-!
# Tests for the category of cocontinuous module functors
-/

namespace Published3.FunctorCategorySanity

open CategoryTheory MonoidalCategory MonoidalLeftAction PrTensor TensorCat Opposite

universe u

variable {k : Type u} [Field k]

/-- Example: for an object `x` of a tensor category `C` in the presentable setting `- ⊗ x` is a
cocontinuous module functor from `C` to `C`. -/
theorem exists_tensorRight {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (h : IsPrTensor k C) (x : C) :
    ∃ F : CocontinuousModuleFunctor k C C C, F.obj.toFunctor = tensorRight x :=
  ⟨⟨⟨MonoidalLeftAction.actionRight C x⟩, h.isCocontinuousBilinear_curriedTensor.2 x⟩, rfl⟩

/-- Non-example: for the trivial action of a monoidal category every functor is a module functor,
but the functor `Hom(V, -)` on vector spaces is a cocontinuous one only if `V` is
finite-dimensional. -/
theorem not_exists_linearCoyoneda {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] :
    letI := TrivialAction.leftAction C (ModuleCat.{u} k)
    ¬ ∃ F : CocontinuousModuleFunctor k C (ModuleCat.{u} k) (ModuleCat.{u} k),
      F.obj.toFunctor =
        (linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k (ℕ →₀ k))) := by
  rintro ⟨F, h⟩
  have hF := F.property.2.2
  rw [h] at hF
  exact PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k _ hF)

/-- Property: a morphism of module functors out of `C` is determined by its component at the unit
object. -/
theorem injective_app_unit {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [MonoidalLeftAction C L] (F G : CocontinuousModuleFunctor k C C L) :
    Function.Injective fun η : F ⟶ G => η.hom.natTrans.app (𝟙_ C) := fun _ _ h =>
  ObjectProperty.hom_ext _ (moduleNatTrans_ext_unit h)

end Published3.FunctorCategorySanity
