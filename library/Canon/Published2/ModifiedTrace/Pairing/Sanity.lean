import Canon.Published2.ModifiedTrace.Pairing
import Canon.StateSum.Spherical
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the pairing of a modified trace
-/

namespace Published2.ModifiedTrace.PairingSanity

open CategoryTheory

universe w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {I : ObjectProperty C} (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)

/-- Property: a morphism between the objects in the middle moves from one side to the other. -/
theorem pairing_comp (P : I.FullSubcategory) {V W : C} (f : V ⟶ W) (g : W ⟶ P.obj)
    (h : P.obj ⟶ V) : pairing t P V (f ≫ g) h = pairing t P W g (h ≫ f) :=
  congrArg (t P) (Category.assoc h f g).symm

/-- Property: when both objects belong to the ideal, the pairing of a trace does not depend on
which of them carries the endomorphism. -/
theorem pairing_comm [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (ht : _root_.ModifiedTrace.IsRightTrace θ I t) (P V : I.FullSubcategory)
    (g : V.obj ⟶ P.obj) (h : P.obj ⟶ V.obj) :
    pairing t P V.obj g h = pairing t V P.obj h g :=
  ht.2.2.1 P V h g

/-- Comparison: with a trace on all objects it is the trace pairing of the state sums. -/
theorem pairing_eq_tracePairing {K : Type w} [Field K] [Linear K C]
    (tr : ∀ X : C, (X ⟶ X) →ₗ[K] K) (P : I.FullSubcategory) (V : C) (g : V ⟶ P.obj)
    (h : P.obj ⟶ V) :
    pairing (fun P : I.FullSubcategory => tr P.obj) P V g h =
      StateSum.tracePairing tr P.obj V h g :=
  rfl

/-- Example: for vector spaces of finite dimension and the trace of linear algebra, a vector `x`
and a linear form `z` pair to `z x`. -/
theorem pairing_linearMap_trace
    (P : ObjectProperty.FullSubcategory fun V : ModuleCat.{0} ℚ => Module.Finite ℚ V)
    (x : P.obj) (z : P.obj →ₗ[ℚ] ℚ) :
    pairing (I := fun V : ModuleCat.{0} ℚ => Module.Finite ℚ V)
      (fun P => LinearMap.trace ℚ P.obj ∘ₗ (ModuleCat.homLinearEquiv (S := ℚ)).toLinearMap) P
      (ModuleCat.of ℚ ℚ) (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x))
      (ModuleCat.ofHom z) = z x := by
  have := P.property
  change LinearMap.trace ℚ P.obj (LinearMap.toSpanSingleton ℚ _ x ∘ₗ z) = z x
  have h : z ∘ₗ LinearMap.toSpanSingleton ℚ _ x = z x • LinearMap.id := by
    ext
    simp
  rw [LinearMap.trace_comp_comm', h, map_smul, LinearMap.trace_id]
  simp

end Published2.ModifiedTrace.PairingSanity
