import Canon.Lemmas.Links2.SymmetricFunction.Families
import Canon.Published2.SymmetricFunction.IntegralForm.Sanity
import Canon.Published2.SymmetricFunction.IntegralSeries

/-!
# Tests for the symmetric series with coefficients in a subring

They are the sums `∑ c_A ∏ s_(A i)(xⁱ)` with coefficients `c_A` in the subring.  A symmetric
function is such a series if and only if it has coefficients in the subring.  So `p₁² / 2` is not
one over the integers.
-/

namespace Published2.SymmetricFunction.IntegralSeriesTests

open MvPolynomial _root_.SymmetricFunction

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ} (O : Subring K)

/-- The series are the sums of products of Schur functions with coefficients in the subring; in each
monomial only finitely many terms are not zero. -/
theorem mem_iff_exists {G : MvPowerSeries (Fin k × ℕ) K} : G ∈ integralSeries O ↔
    ∃ c : (Fin k → YoungDiagram) → O, ∀ n, MvPowerSeries.coeff n G = ∑ᶠ A : Fin k → YoungDiagram,
      (c A : K) * (∏ i, specializePowerSum (fun j => X (i, j - 1)) (schur ℚ (A i)) :
        MvPolynomial (Fin k × ℕ) K).coeff n :=
  mem_integralSeries_iff_exists O

/-- A symmetric function is such a series if and only if it has coefficients in the subring. -/
theorem coe_mem_iff {F : MvPolynomial (Fin k × ℕ) K} :
    (F : MvPowerSeries (Fin k × ℕ) K) ∈ integralSeries O ↔ F ∈ integralForm O :=
  (mem_integralSeries_iff O).trans (mem_integralForm_iff O).symm

/-- The series `p₁² / 2` does not have integral coefficients. -/
theorem half_sq_notMem :
    ((C (1 / 2) * X (0, 0) ^ 2 : MvPolynomial (Fin 1 × ℕ) ℚ) : MvPowerSeries (Fin 1 × ℕ) ℚ) ∉
      integralSeries ⊥ :=
  fun h => IntegralFormTests.half_sq_notMem 0 ((coe_mem_iff ⊥).1 h)

end Published2.SymmetricFunction.IntegralSeriesTests
