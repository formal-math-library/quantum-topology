import Canon.ClassicalLanglands.AffineDModule
import Canon.DerivedGeometry.DG.ConstantForms
import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.Localization
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.SemifreeComplex

/-!
# The forgetful functor from D-modules on affine space to modules over the functions

A left D-module on affine space is a left module over the Weyl algebra; forgetting the action of
the derivations leaves a module over the polynomials.  On the derived infinity-category of
D-modules this takes values in the infinity-category of modules over the polynomial algebra, whose
objects are the semifree dg modules.

## Main definitions

* `SatakeTheory.IsForgetfulFunctor F`: `F` is the forgetful functor.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry

namespace SatakeTheory

/-- A functor `T` from chain complexes of `k[x₁, …, xₙ]`-modules to the infinity-category of
modules over the polynomial algebra *takes a complex to the module that it is* if it is the
localisation at the quasi-isomorphisms and takes the complex of a semifree module to that module,
naturally. -/
def IsModuleOfComplex {k : Type u} [CommRing k] {n : ℕ}
    (T : nerve (ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ) ⟶
      moduleCategory (polynomialDGAlgebra k n)) : Prop :=
  IsLocalization T {e | QuasiIso (show ComposableArrows (ChainComplex _ ℤ) 1 from e).hom} ∧
    AreNaturallyEquivalentOver (modProj _)
      (nerveMap (semifreeComplex k _) ≫ T ≫ (underlying (modProj _)).ι)
      (nerveMap (semifreeSingle _) ≫ constantForms (polynomialDGAlgebra k n))

/-- A functor `F` from the derived infinity-category of left modules over the Weyl algebra
`k⟨x₁, …, xₙ, ∂₁, …, ∂ₙ⟩`, the left D-modules on affine space, to the modules over
`k[x₁, …, xₙ]` is the *forgetful functor* if it takes a complex of Weyl modules, naturally, to the
same complex with the action of the polynomials alone.

See more: standard textbooks
Convention: the functor is determined up to natural equivalence, so it is given as a condition; modules over the polynomials are those over the polynomial dg algebra in degree zero. -/
def IsForgetfulFunctor {k : Type u} [Field k] [CharZero k] {n : ℕ}
    (F : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⟶
      moduleCategory (polynomialDGAlgebra k n)) : Prop :=
  ∃ T, IsModuleOfComplex T ∧
    AreNaturallyEquivalent (derivedOfFibrant _ ≫ F)
      (nerveMap ((IsFibrantComplex _).ι ⋙ (ModuleCat.restrictScalars
        (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)).toRingHom).mapHomologicalComplex
          (ComplexShape.down ℤ)) ≫ T)

end SatakeTheory
