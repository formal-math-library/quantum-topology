/-
Two steps towards Teleman's classification of semisimple cohomological field theories: proofs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Numbers
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Uniqueness
import Canon.StableMappingClass.CohFTSteps.Statements

/-!
# Steps towards the classification of semisimple cohomological field theories: proofs

The spaces of stable curves form intersection data of the Deligne–Mumford spaces, and on all such
data the linear term of the `R`-matrix is read off from integrals over four small spaces.

## Main results

* `StableMappingClass.rMatrix_coeff_one_eq_of_isSemisimple_proved`.
-/

namespace StableMappingClass

open PowerSeries ModuliIntersectionData

/-- **Uniqueness of the linear term of the `R`-matrix.**

Route: the Deligne–Mumford data are built on the spaces of stable curves with orbifold charts from
branched covers of the sphere with moving poles, compactness from limits of such covers, and
integration over the fundamental cycle of the atlas
(`Moduli.exists_moduliIntersectionData_isDeligneMumford`).  Two `R`-matrices are compared in the
frame of idempotents: the integrals over `M(0, 4)` give the entries of the linear term off the
diagonal and those over `M(1, 1)` and `M(1, 2)` the diagonal, the degree-zero classes on these
spaces being topological because every component meets the boundary
(`Moduli.coeff_one_eq_of_isDeligneMumford`); the diagonal uses `∫ ψ₂² = ∫ ψ₁`
(`Moduli.integral_psiClass_sq_eq_of_isDeligneMumford`).  Departure: freeness of the tautological
classes in the stable range, which gives the whole `R`-matrix, is not used for the linear term. -/
theorem rMatrix_coeff_one_eq_of_isSemisimple_proved :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → F.IsEven → ∀ (R R' : RMatrix F.pairing)
          (Θ Θ' : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ →
          M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) →
          M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ' →
          M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n)) →
          PowerSeries.coeff 1 R.series = PowerSeries.coeff 1 R'.series :=
  ⟨Moduli.exists_moduliIntersectionData_isDeligneMumford, fun M hM V _ _ _ F hF _ R R' Θ Θ' =>
    Moduli.coeff_one_eq_of_isDeligneMumford hM
      (Moduli.integral_psiClass_sq_eq_of_isDeligneMumford hM) V F hF R R' Θ Θ'⟩

end StableMappingClass
