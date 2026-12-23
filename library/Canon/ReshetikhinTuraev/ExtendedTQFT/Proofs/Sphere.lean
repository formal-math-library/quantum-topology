/-
The value of the extended Reshetikhin–Turaev theory on the 3-sphere.
-/
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.Lemmas.TensorCat.LocallyFinite
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The 3-sphere in a modular category over the complex numbers

Over an algebraically closed field the simple objects of a fusion category have only the
scalars as endomorphisms, so the 3-sphere has the invariant `D⁻¹` for every modular category
over `ℂ` and every square root `D` of its dimension.

## Main statements

* `BordismPresentation.SignatureTheory.isSimpleObject_of_simple_of_isLocallyFinite`: a simple
  object of a locally finite category over an algebraically closed field has only the scalars as
  endomorphisms.
* `BordismPresentation.SignatureTheory.isInvariant_sphere_of_isModular`: the 3-sphere has the
  invariant `D⁻¹`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace BordismPresentation.SignatureTheory

open ReshetikhinTuraev

/-- A simple object of a locally finite category over an algebraically closed field has only
the scalars as endomorphisms. -/
theorem isSimpleObject_of_simple_of_isLocallyFinite (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C] (X : C)
    [Simple X] :
    IsSimpleObject k X := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.finite_hom (k := k) X X
  have : Nontrivial (End X) := ⟨⟨𝟙 X, 0, id_nonzero X⟩⟩
  refine ⟨(algebraMap k (End X)).injective, fun f => ?_⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

/-- For a modular category over `ℂ` and a square root `D` of its dimension the 3-sphere with
its standard orientation has the invariant `D⁻¹`. -/
theorem isInvariant_sphere_of_isModular {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (D : ℂ)
    (hC : TensorCat.IsModular ℂ θ) (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) :
    IsInvariant ℂ θ D (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) D⁻¹ :=
  have := hC.1.1
  isInvariant_sphere_inv ℂ θ D hC 
    (fun X _ => isSimpleObject_of_simple_of_isLocallyFinite ℂ X) hD

end BordismPresentation.SignatureTheory
