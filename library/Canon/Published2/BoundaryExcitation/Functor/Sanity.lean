import Canon.Lemmas.TensorCat.BoundaryStrip.FusionEquivalence
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Published2.BoundaryExcitation.Functor

/-!
# Tests for the functor from module functors to boundary excitations

* The functor is full and faithful.
* Example: when `C` acts on itself, the morphisms from the excitation of `- ⊗ X` to that of `- ⊗ Y`
  are the morphisms `X ⟶ Y`.
* Over a finite semisimple category it is an equivalence: every boundary excitation is that of a
  module functor.
-/

namespace Published2.BoundaryExcitation.FunctorTest

open CategoryTheory MonoidalCategory TensorCat

universe w v u v₂ u₂

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Different morphisms of module functors give different morphisms of excitations. -/
theorem faithful [IsLocallyFinite k M] : (ofModuleEnd k C M).Faithful :=
  inferInstanceAs (BoundaryStrip.excitationFunctor k C M).Faithful

/-- Every morphism of the excitations of two module functors is that of a morphism of module
functors. -/
theorem full [IsLocallyFinite k M] : (ofModuleEnd k C M).Full :=
  inferInstanceAs (BoundaryStrip.excitationFunctor k C M).Full

/-- A morphism `τ : F ⟶ G` of module functors sends a state `a ⟶ F b` to its composite with
`τ_b`. -/
theorem map_app [IsLocallyFinite k M] {F G : oppositeDualCat k C M} (τ : F ⟶ G) {a b : M}
    (e : a ⟶ F.unmop.toFunctor.obj b) :
    ((ofModuleEnd k C M).map τ).app a b e = e ≫ (ModuleEnd.natTrans τ.unmop).app b :=
  rfl

/-- Example: when `C` acts on itself, every morphism `f : X ⟶ Y` gives one from the excitation of
`- ⊗ X` to that of `- ⊗ Y`, and these are all of them. -/
theorem bijective_map_rightMulFunctor [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsLocallyFinite k C] [∀ X : C, Limits.PreservesFiniteColimits (tensorRight X)] (X Y : C) :
    Function.Bijective fun f : X ⟶ Y => (ofModuleEnd k C C).map ((rightMulFunctor k C).map f) :=
  ⟨(faithful.map_injective).comp (rightMulFunctor k C).map_injective,
    full.map_surjective.comp (rightMulFunctor k C).map_surjective⟩

/-- Over a finite semisimple category every excitation is that of a module functor. -/
theorem isEquivalence [IsAlgClosed k] [RightRigidCategory C] [IsFiniteAbelian k M]
    [IsSemisimple M] : (ofModuleEnd k C M).IsEquivalence where
  faithful := faithful
  full := full
  essSurj := inferInstanceAs (BoundaryStrip.excitationFunctor k C M).EssSurj

end Published2.BoundaryExcitation.FunctorTest
