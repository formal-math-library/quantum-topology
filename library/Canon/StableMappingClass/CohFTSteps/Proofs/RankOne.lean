/-
Reconstruction of cohomological field theories of rank one: proof.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Proofs.Classification
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.StableMappingClass.CohFTSteps.Statements

/-!
# Reconstruction in rank one: proof

## Main results

* `StableMappingClass.exists_rMatrix_exp_of_finrank_eq_one_proved`.
-/

namespace StableMappingClass

open PowerSeries ModuliIntersectionData Recon

/-- **Reconstruction in rank one.**

Route: departure from the direct induction on the additive classes: this is the case of a line of
reconstruction in every rank (`exists_rMatrix_of_gluingCalculus` with
`forgetFacts_of_isDeligneMumford`, `gluingBaseChange_of_isDeligneMumford` and
`gluingCalculus_of_isDeligneMumford`; freeness in large genus is
`exists_isFreeUpTo_of_isDeligneMumford`).  A symplectic scalar series is the exponential of an
odd one (`exists_odd_series_eq`), and a theory on a line spanned by its unit is semisimple with
degree-zero values `θ ^ (1 - g)` (`exists_rMatrix_exp_of_exists_rMatrix`). -/
theorem exists_rMatrix_exp_of_finrank_eq_one_proved :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V)
        (θ : ℂ), Module.finrank ℂ V = 1 → Submodule.span ℂ {F.unit} = ⊤ →
        F.pairing F.unit F.unit = θ → θ ≠ 0 →
        F.IsSemisimple ∧
        (∀ g n, 2 < 2 * g + n →
          F.degreeZero.omega g n (fun _ => F.unit) = θ ^ (1 - (g : ℤ)) • 1) ∧
        ∃ (a : ℕ → ℂ) (R : RMatrix F.pairing)
          (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          (∀ k, Even k → a k = 0) ∧
          R.series = PowerSeries.map (algebraMap ℂ (Module.End ℂ V))
            ((PowerSeries.exp ℂ).subst (PowerSeries.mk a)) ∧
          (∀ k, R.translationCoeff F.unit k = PowerSeries.coeff k
            (PowerSeries.X * (1 - (PowerSeries.exp ℂ).subst (-PowerSeries.mk a))) • F.unit) ∧
          (∀ k < 2, R.translationCoeff F.unit k = 0) ∧
          M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
          M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) :=
  exists_rMatrix_exp_of_gluingCalculus (fun _ => forgetFacts_of_isDeligneMumford)
    (fun _ => gluingBaseChange_of_isDeligneMumford) fun _ => gluingCalculus_of_isDeligneMumford

end StableMappingClass
