/-
Tests for the module categories of 1-morphisms.
-/
import Canon.Lemmas.Links2.HomModule.Vect
import Canon.Published2.HomModule.Action

/-!
# Tests for the module categories `Hom(a, b)`

In the 2-category with one object and the vector spaces as 1-morphisms the module category has one
simple object, and dimensions multiply.
-/

namespace Published2.HomModule.ActionSanity

open CategoryTheory MonoidalOpposite Bicategory

universe w' v u

/-- The identity is sent to `f` by the action of `f`. -/
theorem nonempty_iso_act {B : Type u} [Bicategory.{w', v} B] (a : B) (f : a ⟶ a) :
    Nonempty ((precomp a a).actionObj (𝟙 a) (mop f) ≅ f) :=
  ⟨ρ_ f⟩

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  DeloopVect.locallyLinear isFiniteAbelian_hom isSemisimple_hom

variable (K : Type) [Field K]

/-- Dimensions multiply when vector spaces act by composition. -/
theorem dim_act (V W : pt K ⟶ pt K) :
    dim K ((precomp (pt K) (pt K)).actionObj V (mop W)) = dim K V * dim K W :=
  (dim_comp K W V).trans (mul_comm _ _)

/-- The module category of vector spaces has one simple object. -/
theorem exists_simple : ∃ S : (homModule K (pt K) (pt K)).carrier, Simple S ∧
    ∀ T : (homModule K (pt K) (pt K)).carrier, Simple T → Nonempty (T ≅ S) :=
  ⟨(FGModuleCat.of K K : FGModuleCat.{0} K), FinSemisimpleLinCat.simple_fgModuleCat_self K,
    fun (T : FGModuleCat.{0} K) (_ : Simple T) =>
      FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self K T⟩

end Published2.HomModule.ActionSanity
