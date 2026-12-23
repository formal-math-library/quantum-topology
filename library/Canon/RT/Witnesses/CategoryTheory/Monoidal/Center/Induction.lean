import Canon.CategoryTheory.Monoidal.Center.Induction
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.ZMod.Basic

open CategoryTheory

namespace RT.Witnesses.CategoryTheory.Monoidal.Center.Induction

/-- The sign `ℤˣ`-structure on `ℤ`-modules: `u ∈ ℤˣ` acts on the identity functor by `u • 𝟙`. -/
noncomputable def signAction : ℤˣ →* End (𝟭 (ModuleCat.{0} ℤ)) :=
  (Int.castRingHom (End (𝟭 (ModuleCat.{0} ℤ)))).toMonoidHom.comp (Units.coeHom ℤ)

/-- The inclusion of abelian groups `ℤˣ → ℚˣ`. -/
def unitsIncl : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom

/-- The `ℤˣ`-structure is non-trivial: `-1` does not act as the identity on `ℤ/3`. -/
theorem signAction_neg_one_ne :
    (signAction (-1)).app (ModuleCat.of ℤ (ZMod 3)) ≠ 𝟙 _ := by
  intro h
  have h1 := congrArg (fun f => (ModuleCat.Hom.hom f) (1 : ZMod 3)) h
  simp [signAction] at h1
  revert h1
  decide

/-- The object `ℤ/3` of the induced `ℚˣ`-category `Ab ⊗_{ℤˣ} ℚˣ`.
Catalogue: rt-con-induced-z-category-c-tensor-z-universal-property. -/
noncomputable def model : ExtendCentralAction signAction unitsIncl :=
  ⟨ModuleCat.of ℤ (ZMod 3)⟩

end RT.Witnesses.CategoryTheory.Monoidal.Center.Induction
