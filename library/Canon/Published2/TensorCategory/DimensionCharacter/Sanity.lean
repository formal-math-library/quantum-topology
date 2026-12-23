import Canon.Published2.TensorCategory.DimensionCharacter
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal

/-!
# Tests of the dimension character of a quasi-fibre functor
-/

namespace Published2.TensorCategory.DimensionCharacterSanity

open CategoryTheory MonoidalCategory Limits TensorCat.GrothendieckRing

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The value at the class of an object. -/
theorem dimensionCharacter_mk (F : QuasiTensorFunctor k C (FGModuleCat.{w} k)) (X : C) :
    dimensionCharacter F (mk X) = Module.finrank k (F.toFunctor.obj X) := by
  rw [dimensionCharacter, liftRingHom_mk, skeletonDimension_toSkeleton]

/-- A ring homomorphism that sends the class of each object `X` to the dimension of `F(X)` is the
dimension character. -/
theorem eq_dimensionCharacter (F : QuasiTensorFunctor k C (FGModuleCat.{w} k))
    (φ : TensorCat.GrothendieckRing C →+* ℤ)
    (hφ : ∀ X, φ (mk X) = Module.finrank k (F.toFunctor.obj X)) : φ = dimensionCharacter F :=
  ringHom_ext fun X => (hφ X).trans (dimensionCharacter_mk F X).symm

/-- For the identity functor on the vector spaces, the class of `ℚ²` goes to `2`. -/
theorem dimensionCharacter_fin_two
    {F : QuasiTensorFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)} (hF : F.toFunctor = 𝟭 _) :
    dimensionCharacter F (mk (FGModuleCat.of ℚ (Fin 2 → ℚ))) = 2 := by
  rw [dimensionCharacter_mk, hF]
  exact congrArg Nat.cast (Module.finrank_fin_fun ℚ)

/-- The forgetful functor on the finite-dimensional representations of a monoid. -/
noncomputable def forget (k G : Type w) [Field k] [Monoid G] :
    QuasiTensorFunctor k (Action (FGModuleCat.{w} k) G) (FGModuleCat.{w} k) where
  toFunctor := Action.forget (FGModuleCat.{w} k) G
  tensorIso := NatIso.ofComponents
    (fun X => Functor.Monoidal.μIso (Action.forget (FGModuleCat.{w} k) _) X.1 X.2)
    (fun f => by
      simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Functor.comp_map,
        Functor.prod_map, tensor_map, Functor.Monoidal.μIso_hom]
      exact Functor.LaxMonoidal.μ_natural _ _ _)
  unitIso := Functor.Monoidal.εIso _

/-- The class of a representation goes to its dimension. -/
theorem dimensionCharacter_forget {k G : Type w} [Field k] [Monoid G]
    (V : Action (FGModuleCat.{w} k) G) :
    dimensionCharacter (forget k G) (mk V) = Module.finrank k V.V :=
  dimensionCharacter_mk _ V

end Published2.TensorCategory.DimensionCharacterSanity
