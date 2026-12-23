import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Factorizable
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Polynomial.AlgebraMap

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Factorizable

section General

variable (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A]

/-- A commutative `k`-algebra `A` as a monoid object of `ModuleCat k`. -/
abbrev algMon : Mon (ModuleCat.{0} k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k A)

/-- The forgetful functor `A-mod ⥤ k-mod`. -/
abbrev oblv : ModuleCat.{0} A ⥤ ModuleCat.{0} k :=
  ModuleCat.restrictScalars (algebraMap k A)

variable {k A}

/-- The action `A ⊗_k N → N` of `A` on an `A`-module `N`, viewed as a `k`-module. -/
def act (N : ModuleCat.{0} A) : (algMon k A).X ⊗ (oblv k A).obj N ⟶ (oblv k A).obj N :=
  ModuleCat.MonoidalCategory.tensorLift (M₁ := (algMon k A).X) (M₂ := (oblv k A).obj N)
    (M₃ := (oblv k A).obj N)
    (fun a n => (show A from a) • (show N from n))
    (fun a b n => add_smul (show A from a) (show A from b) (show N from n))
    (fun r a n => by
      change (r • show A from a) • (show N from n) =
        algebraMap k A r • (show A from a) • (show N from n)
      rw [Algebra.smul_def, mul_smul])
    (fun a m n => smul_add (show A from a) (show N from m) (show N from n))
    (fun r a n => by
      change (show A from a) • algebraMap k A r • (show N from n) =
        algebraMap k A r • (show A from a) • (show N from n)
      rw [smul_comm])

/-- An `A`-module is a module object over `A` in `ModuleCat k`. -/
instance modObj (N : ModuleCat.{0} A) : ModObj (algMon k A).X ((oblv k A).obj N) where
  smul := act N
  one_smul := ModuleCat.MonoidalCategory.tensor_ext fun r n => by
    change algebraMap k A r • (show N from n) = _
    rfl
  mul_smul := ModuleCat.MonoidalCategory.tensor_ext₃' fun a b n => by
    change ((show A from a) * (show A from b)) • (show N from n) =
      (show A from a) • (show A from b) • (show N from n)
    exact mul_smul (show A from a) (show A from b) (show N from n)

/-- The upgrade of the forgetful functor `A-mod ⥤ k-mod` to `A`-module objects. -/
def upgradeFunctor : ModuleCat.{0} A ⥤ Mod (ModuleCat.{0} k) (algMon k A).X where
  obj N := ⟨(oblv k A).obj N⟩
  map {N N'} f := Mod.Hom.mk' ((oblv k A).map f) (ModuleCat.MonoidalCategory.tensor_ext
    fun a n => by
      change f ((show A from a) • (show N from n)) = (show A from a) • f (show N from n)
      exact map_smul f.hom (show A from a) (show N from n))

/-- The forgetful functor `A-mod ⥤ k-mod` upgrades to `A`-module objects of `k-mod`. -/
def moduleUpgradeOblv : ModuleUpgrade (algMon k A).X (oblv k A) where
  functor := upgradeFunctor
  forgetIso := Iso.refl _

end General

open Polynomial

/-- The functor (E.3) for `Rep(M̌) = Vect_ℚ` (`M̌` the trivial group) and the commutative algebra
`Ω = ℚ[X] = 𝒪(𝔸¹)`: (E.1) is the forgetful functor `Φ : ℚ[X]-mod ⥤ Vect_ℚ`, and its upgrade sends
`N` to the `Ω`-module object `N`, `a ⊗ n ↦ a • n`; forgetting the action gives back `Φ`. -/
def polynomialModuleUpgrade : ModuleUpgrade (algMon ℚ ℚ[X]).X (oblv ℚ ℚ[X]) :=
  moduleUpgradeOblv

/-- The `Ω`-action is not the trivial one: on the regular module `ℚ[X]`, `X ⊗ 1 ↦ X`. -/
theorem polynomialModuleUpgrade_smul_X :
    (ModObj.smul (M := (algMon ℚ ℚ[X]).X)
      (X := (polynomialModuleUpgrade.functor.obj (ModuleCat.of ℚ[X] ℚ[X])).X)).hom
      ((X : ℚ[X]) ⊗ₜ (1 : ℚ[X])) = (X : ℚ[X]) :=
  mul_one X

/-- The polynomial module upgrade: a `ModuleUpgrade` of `oblv ℚ ℚ[X]` over the monoid
`(algMon ℚ ℚ[X]).X`, given by `polynomialModuleUpgrade`. -/
def model : ModuleUpgrade (algMon ℚ ℚ[X]).X (oblv ℚ ℚ[X]) :=
  polynomialModuleUpgrade

end RT.Witnesses.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Factorizable
