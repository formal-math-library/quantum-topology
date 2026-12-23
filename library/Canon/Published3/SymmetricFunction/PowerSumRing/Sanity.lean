/-
Tests for the symmetric functions as polynomials in the power sums.
-/
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Published3.SymmetricFunction.PowerSumRing
import Canon.SymmetricFunction.Character.Sanity
import Canon.SymmetricFunction.Ring.Sanity
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Tests for `Published3.powerSumEquiv` and `Published3.schurPowerSumBasis`

* In finitely many variables the images of the generators are the sums of powers, and the power sums
  are algebraically independent.
* `h₂ = (p₁² + p₂) / 2`.
* The Schur functions of at most three boxes as polynomials in the power sums, and the characters of
  the symmetric groups as the coefficients of the members of the basis.
-/

namespace Published3
namespace PowerSumRingSanity

open SymmetricFunction MvPolynomial YoungDiagram

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Property: in finitely many variables the generators go to the sums of powers. -/
theorem proj_powerSumEquiv_X (N m : ℕ) :
    SymmetricFunctionRing.proj N (SymmetricFunctionRing.ofComplete K (powerSumEquiv K (X m))) =
      ∑ i : Fin N, X i ^ (m + 1) := by
  rw [← SymmetricFunctionRing.Sanity.proj_ofComplete_powerSum_succ]
  exact congrArg _ (congrArg _ (aeval_X _ m))

/-- Property: the power sums satisfy no algebraic relation, and every symmetric function is a
polynomial in them. -/
theorem algebraicIndependent_powerSum :
    AlgebraicIndependent K (fun m => powerSum K (m + 1)) ∧
      Algebra.adjoin K (Set.range fun m => powerSum K (m + 1)) = ⊤ := by
  refine ⟨(powerSumEquiv K).injective, ?_⟩
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact (AlgHom.range_eq_top _).2 (powerSumEquiv K).surjective

/-- Value: `h₂ = (p₁² + p₂) / 2`. -/
theorem powerSumEquiv_symm_complete_two :
    (powerSumEquiv ℚ).symm (complete ℚ 2) = C (1 / 2) * X 0 ^ 2 + C (1 / 2) * X 1 := by
  have h : (powerSumEquiv ℚ).symm (complete ℚ 2) =
      completeOfPowerSum (fun k => (X (k - 1) : MvPolynomial ℕ ℚ)) 2 := aeval_X _ 1
  rw [h]
  refine MvPolynomial.funext fun x => ?_
  simp [completeOfPowerSum, Fin.sum_univ_succ]
  ring

/-- Property: the members of the basis are the expansions of the Schur functions, whose coefficients
are rational numbers. -/
theorem schurPowerSumBasis_eq (A : YoungDiagram) :
    schurPowerSumBasis K A = map (algebraMap ℚ K) (powerSumExpansion A) := by
  let h : ℕ → MvPolynomial ℕ K := completeOfPowerSum fun k => X (k - 1)
  have h0 : h 0 = 1 := completeOfPowerSum.eq_1 _
  rw [schurPowerSumBasis, Module.Basis.map_apply, schurBasis_apply]
  refine (JacobiTrudi.map_schur (powerSumEquiv K).symm.toRingEquiv.toRingHom h0
    (fun m => aeval_X _ m) A le_rfl).trans (JacobiTrudi.map_schur ((map (algebraMap ℚ K)).comp
      (specializePowerSum fun k => (X (k - 1) : MvPolynomial ℕ ℚ)).toRingHom) h0 (fun m => ?_) A
        le_rfl).symm
  let f : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ K := mapAlgHom (Algebra.ofId ℚ K)
  have h1 : specializePowerSum (fun k => (X (k - 1) : MvPolynomial ℕ ℚ)) (X m) =
    completeOfPowerSum (fun k => X (k - 1)) (m + 1) := aeval_X _ m
  exact (congrArg f h1).trans ((map_completeOfPowerSum f _ _).trans
    (congrArg (completeOfPowerSum · (m + 1)) (funext fun k => map_X _ _)))

/-- Value: the Schur functions of the diagrams with two boxes and of the hook with three. -/
theorem schurPowerSumBasis_values :
    schurPowerSumBasis ℚ (ofRowLens [2] (by decide)) = C (1 / 2) * X 0 ^ 2 + C (1 / 2) * X 1 ∧
      schurPowerSumBasis ℚ (ofRowLens [1, 1] (by decide)) =
        C (1 / 2) * X 0 ^ 2 - C (1 / 2) * X 1 ∧
      schurPowerSumBasis ℚ (ofRowLens [2, 1] (by decide)) =
        C (1 / 3) * X 0 ^ 3 - C (1 / 3) * X 2 := by
  have h (A : YoungDiagram) : schurPowerSumBasis ℚ A = powerSumExpansion A :=
    (schurPowerSumBasis_eq ℚ A).trans (map_id _)
  rw [h, h, h]
  exact ⟨CharacterSanity.powerSumExpansion_values.2.1, CharacterSanity.powerSumExpansion_values.2.2.1,
    CharacterSanity.powerSumExpansion_values.2.2.2.2.1⟩

end PowerSumRingSanity
end Published3
