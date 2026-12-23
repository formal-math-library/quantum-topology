import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Reduced singular cohomology of a based space

The singular cochain complex with integer coefficients is the dual of Mathlib's singular chain
complex. Reduced cohomology of a based space is the cohomology of the cochains that restrict to
zero on the base point.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Limits

namespace Canon

namespace LinkHomology

/-- The integral singular cochains as a contravariant functor: `Hom(-, ℤ)` applied degreewise
to the singular chain complex with coefficients `ℤ`.

-/
def singularCochainFunctor : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).op ⋙
    HomologicalComplex.opFunctor _ _ ⋙
      ((linearYoneda ℤ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).mapHomologicalComplex _

/-- The reduced singular cohomology `H̃^m(X; ℤ)` of a space with base point `x₀`, that is the
cohomology of `X` relative to `x₀`: the cohomology in degree `m` of the kernel of restricting
cochains to the base point. It is `0` for negative `m`.

-/
def reducedCohomology (X : Type) [TopologicalSpace X] (x₀ : X) : ℤ → ModuleCat.{0} ℤ
  | .ofNat m => (kernel (singularCochainFunctor.map
      (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀)).op)).homology m
  | .negSucc _ => ModuleCat.of ℤ PUnit

end LinkHomology

end Canon

end
