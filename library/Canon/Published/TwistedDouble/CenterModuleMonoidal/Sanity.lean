/-
Tests for the monoidal structure of the functor from the centre to modules over the twisted double.
-/
import Canon.Lemmas.Links.TwistedDouble.CenterModule
import Canon.Published.TwistedDouble.CenterModuleMonoidal
import Mathlib

/-!
# Tests for the monoidal structure of the functor from the centre to modules

* The functor with this structure is braided.
* Tensor products of functions in coordinates.
-/

namespace Published.TwistedDouble

namespace CenterModuleMonoidalSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology TensorProduct Opposite

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- Property. With this monoidal structure the functor respects the braidings. -/
theorem braided (X Y : (DrinfeldCenter (VecG k ω))ᵒᵖ) :
    ((centerModuleMonoidal hω).μIso X Y).hom ≫ (centerModuleFunctor hω).map (β_ X Y).hom =
      (β_ ((centerModuleFunctor hω).obj X) ((centerModuleFunctor hω).obj Y)).hom ≫
        ((centerModuleMonoidal hω).μIso Y X).hom :=
  braided_centerModuleFunctor hω X Y

/-- Value. The tensor product of two functions is the function of two variables given by their
products. -/
theorem centerModuleTensorIso_tmul (X Y : DrinfeldCenter (VecG k ω)) (v : (space X).ι → k)
    (w : (space Y).ι → k) : (centerModuleTensorIso hω (op X) (op Y)).hom.1 (v ⊗ₜ w) =
      fun p : (space X).ι × (space Y).ι => v p.1 * w p.2 :=
  funext fun p => funTensor_tmul v w p

end

/-- Value. The tensor product of the function `1` on the unit object with itself is the function
`1`. -/
theorem centerModuleTensorIso_one
    (hω : IsNormalizedMulCocycle₃ fun a b c => (1 : mulCocycles₃ ℤˣ ℚˣ).1 a b c) :
    (centerModuleTensorIso hω (op (𝟙_ _)) (op (𝟙_ _))).hom.1
      ((fun _ : PUnit => (1 : ℚ)) ⊗ₜ (fun _ : PUnit => (1 : ℚ))) =
        fun _ : PUnit × PUnit => (1 : ℚ) :=
  (centerModuleTensorIso_tmul hω _ _ _ _).trans (funext fun _ => mul_one _)

/-- Value. The constant `1` is the function `1` on the unit object. -/
theorem centerModuleMonoidal_one
    (hω : IsNormalizedMulCocycle₃ fun a b c => (1 : mulCocycles₃ ℤˣ ℚˣ).1 a b c) :
    (centerModuleMonoidal hω).εIso.hom.1 (1 : ℚ) = fun _ : PUnit => (1 : ℚ) :=
  rfl

end CenterModuleMonoidalSanity

end Published.TwistedDouble
