/-
Two steps towards Teleman's classification of semisimple cohomological field theories: statements.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Steps towards the classification of semisimple cohomological field theories

As in the classification itself, `M` ranges over the intersection data of the Deligne–Mumford
spaces, each statement also asserts that these spaces form such data, and a theory carries its
pairing and its flat unit.

## Main statements

* `StableMappingClass.rMatrix_coeff_one_eq_of_isSemisimple`: the linear term of the `R`-matrix
  of a semisimple theory is unique.
* `StableMappingClass.exists_rMatrix_exp_of_finrank_eq_one`: a theory of rank one is obtained
  from its degree-zero part by a scalar `R`-matrix `exp (∑ a_k z^k)` with odd `k` alone.
-/

namespace StableMappingClass

open PowerSeries ModuliIntersectionData

/-- **Uniqueness of the linear term of the `R`-matrix.**  Let `Ω` be a semisimple cohomological
field theory with flat unit and even classes, with degree-zero part `ω`.  If `Ω = R(T_R ω)` and
`Ω = R'(T_{R'} ω)` for `R`-matrices `R` and `R'`, then `R` and `R'` have the same coefficient of
`z`.

Catalogue: qt-thm-w-step-rmatrix-first-coefficient-unique -/
theorem rMatrix_coeff_one_eq_of_isSemisimple :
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
  sorry

/-- **Reconstruction in rank one.**  Let `V` be the line spanned by the flat unit `1`, with
`η(1, 1) = θ ≠ 0`.  A cohomological field theory `Ω` on it is semisimple, its degree-zero part is
`ω_{g,n}(1, …, 1) = θ^{1-g}`, and it is `R(Tω)` for a scalar `R`-matrix
`R(z) = exp (∑ a_k z^k)`, where `a_k = 0` for even `k`, and
`T(z) = z(1 - R⁻¹(z))1 = z(1 - exp (-∑ a_k z^k))1`, which starts in degree two.

Catalogue: qt-thm-w-step-rank-one-cohft-reconstruction -/
theorem exists_rMatrix_exp_of_finrank_eq_one :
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
  sorry

end StableMappingClass
