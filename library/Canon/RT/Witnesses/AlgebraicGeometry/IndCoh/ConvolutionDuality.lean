import Canon.AlgebraicGeometry.IndCoh.ConvolutionDuality
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Pi

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.ConvolutionDuality

variable (k : Type u) [CommRing k] (S : Type u) [Fintype S] [DecidableEq S]

/-- The module `k^S` of functions on a finite set `S`. -/
abbrev funAlg : ModuleCat.{u} k := ModuleCat.of k (S → k)

/-- `k^S` with the pointwise product, a monoid object of `ModuleCat k`. -/
noncomputable instance : MonObj (funAlg k S) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k (S → k))

/-- The diagonal `Σ_s δ_s ⊗ δ_s ∈ k^S ⊗ k^S` (`Δ_* O_S = mult^R(𝟙)`). -/
noncomputable def diagUnit : 𝟙_ (ModuleCat.{u} k) ⟶ funAlg k S ⊗ funAlg k S :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _
    (∑ s : S, (Pi.single s 1 : S → k) ⊗ₜ[k] (Pi.single s 1 : S → k)))

/-- The sum over `S`, `f ↦ Σ_s f(s)` (global sections, `𝟙^R = Γ(S, -)`). -/
noncomputable def sumCounit : funAlg k S ⟶ 𝟙_ (ModuleCat.{u} k) :=
  ModuleCat.ofHom (∑ s : S, LinearMap.proj s)

lemma sum_eval_mul_single (f : S → k) (x : S) :
    ∑ s, Function.eval s (f * Pi.single x (1 : k) : S → k) = f x := by
  simp [Pi.single_apply]

lemma sum_eval_single_mul (f : S → k) (x : S) :
    ∑ s, Function.eval s (Pi.single x (1 : k) * f : S → k) = f x := by
  simp [Pi.single_apply]

lemma sum_apply_tmul_single (f : S → k) :
    ∑ x : S, f x ⊗ₜ[k] (Pi.single x 1 : S → k) = (1 : k) ⊗ₜ[k] f := by
  conv_rhs => rw [← Finset.univ_sum_single f]
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_one (f x), ← smul_eq_mul, smul_tmul, ← Pi.single_smul, smul_eq_mul, mul_one]

lemma sum_single_tmul_apply (f : S → k) :
    ∑ x : S, (Pi.single x 1 : S → k) ⊗ₜ[k] f x = f ⊗ₜ[k] (1 : k) := by
  conv_rhs => rw [← Finset.univ_sum_single f]
  rw [sum_tmul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_one (f x), ← smul_eq_mul, ← smul_tmul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The canonical self-duality of the function algebra `k^S` of a finite set `S`: unit the
diagonal `Σ_s δ_s ⊗ δ_s`, counit the sum over `S`, pairing `(f, g) ↦ Σ_s f(s) g(s)`. -/
noncomputable def funAlgSelfDuality : MonObj.FrobeniusSelfDuality (funAlg k S) where
  unit := diagUnit k S
  counit := sumCounit k S
  coevaluation_evaluation := by
    ext1
    simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerRight,
      ModuleCat.hom_inv_associator, ModuleCat.hom_hom_rightUnitor, ModuleCat.hom_inv_leftUnitor,
      diagUnit, sumCounit, MonObj.counitPairing, ModuleCat.hom_ofHom]
    refine TensorProduct.ext' fun f r => ?_
    change (LinearMap.rTensor (S → k) ((∑ s, LinearMap.proj s) ∘ₗ LinearMap.mul' k (S → k)))
        ((TensorProduct.assoc k (S → k) (S → k) (S → k)).symm
          (f ⊗ₜ[k] (r • ∑ x : S, (Pi.single x 1 : S → k) ⊗ₜ[k] (Pi.single x 1 : S → k)))) =
      (1 : k) ⊗ₜ[k] ((r : k) • f)
    simp only [tmul_sum, map_sum, tmul_smul, map_smul, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.sum_apply,
      LinearMap.coe_proj, sum_eval_mul_single, sum_apply_tmul_single]
  evaluation_coevaluation := by
    ext1
    simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerRight,
      ModuleCat.hom_hom_associator, ModuleCat.hom_hom_leftUnitor, ModuleCat.hom_inv_rightUnitor,
      diagUnit, sumCounit, MonObj.counitPairing, ModuleCat.hom_ofHom]
    refine TensorProduct.ext' fun r f => ?_
    change (LinearMap.lTensor (S → k) ((∑ s, LinearMap.proj s) ∘ₗ LinearMap.mul' k (S → k)))
        (TensorProduct.assoc k (S → k) (S → k) (S → k)
          ((r • ∑ x : S, (Pi.single x 1 : S → k) ⊗ₜ[k] (Pi.single x 1 : S → k)) ⊗ₜ[k] f)) =
      ((r : k) • f) ⊗ₜ[k] (1 : k)
    rw [← smul_tmul', map_smul, map_smul, sum_tmul]
    simp only [map_sum, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.sum_apply,
      LinearMap.coe_proj, sum_eval_single_mul, sum_single_tmul_apply]
    rw [smul_tmul']

/-- The canonical self-duality of the rigid monoidal `ℚ^{Fin 2}`, functions on the two-point
scheme `Spec ℚ ⊔ Spec ℚ` (`QCoh(pt ⊔ pt)_ptw` decategorified): unit `δ₀ ⊗ δ₀ + δ₁ ⊗ δ₁`, counit
`f ↦ f 0 + f 1`. -/
noncomputable def ratFinTwoSelfDuality : MonObj.FrobeniusSelfDuality (funAlg ℚ (Fin 2)) :=
  funAlgSelfDuality ℚ (Fin 2)

end RT.Witnesses.AlgebraicGeometry.IndCoh.ConvolutionDuality
