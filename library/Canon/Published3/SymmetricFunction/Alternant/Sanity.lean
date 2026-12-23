/-
Tests for symmetric functions in finitely many variables and the exponents of alternants.
-/
import Canon.Published3.SymmetricFunction.Alternant
import Canon.SymmetricFunction.Ring.Sanity
import Canon.SymmetricFunction.Schur.Sanity
import Canon.Lemmas.SymmetricFunction.TwoBoxes

/-!
# Tests for `Published3.toVariables` and `Published3.addStaircase`

* Complete functions and power sums in `n` variables, and the image of all symmetric functions: the
  symmetric polynomials.
* In one variable `h₁² - h₂`, the second elementary function, vanishes.
* The sequence `(3, 1, 1)` has the exponents `(5, 2, 1)`.
* A Schur function in `n` variables is the quotient of the alternants with the exponents `λ + δ` and
  `δ`.
* `λ ↦ λ + δ` is a bijection from decreasing to strictly decreasing sequences.
-/

noncomputable section

namespace Published3
namespace AlternantSanity

open MvPolynomial SymmetricFunction

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Property: the complete functions and the power sums in `n` variables. -/
theorem toVariables_X_and_powerSum (m : ℕ) :
    toVariables R n (X m) = hsymm (Fin n) R (m + 1) ∧
      toVariables R n (powerSum R (m + 1)) = ∑ i : Fin n, X i ^ (m + 1) :=
  ⟨(FurtherTheory.SymmetricLimit.proj_ofComplete_X R n m).trans
      (FurtherTheory.SymmetricLimit.completeHom_X n (m + 1)),
    SymmetricFunctionRing.Sanity.proj_ofComplete_powerSum_succ n m⟩

/-- Property: the polynomials in `n` variables that come from symmetric functions are the symmetric
ones. -/
theorem range_toVariables : (toVariables R n).range = symmetricSubalgebra (Fin n) R := by
  rw [toVariables, AlgHom.range_comp, (AlgHom.range_eq_top _).2
    (SymmetricFunctionRing.Sanity.ofComplete_bijective (R := R)).surjective, Algebra.map_top,
    SymmetricFunctionRing.Sanity.range_proj]

/-- Value: in one variable `h₁² - h₂` vanishes. -/
theorem toVariables_one : toVariables ℤ 1 (X 0 * X 0 - X 1) = 0 := by
  rw [← SymmetricFunction.Sanity.schur_column_two]
  exact FurtherTheory.SymmetricLimit.proj_ofComplete_schur_eq_zero 1 _
    (by rw [TwoBoxes.column_values.1]; decide)

/-- Value: the exponents of the partition `(3, 1, 1)`. -/
theorem addStaircase_three : addStaircase ![3, 1, 1] = ![5, 2, 1] := by decide

/-- Property: a Schur function in `n` variables, at least as many as its diagram has rows, is the
quotient of the alternants with the exponents `μ + δ` and `δ`. -/
theorem toVariables_schur_mul (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) :
    toVariables R n (schur R μ) *
        Matrix.det (Matrix.of fun i j : Fin n =>
          (X j : MvPolynomial (Fin n) R) ^ addStaircase (fun _ => 0) i) =
      Matrix.det (Matrix.of fun i j : Fin n =>
        (X j : MvPolynomial (Fin n) R) ^ addStaircase (fun i => μ.rowLen i) i) := by
  simp only [addStaircase, zero_add]
  exact SymmetricFunctionRing.Sanity.proj_ofComplete_schur_mul_alternant n μ h

/-- Property: adding `δ` is a bijection from the decreasing to the strictly decreasing sequences. -/
theorem addStaircase_bijOn :
    Set.BijOn (addStaircase (n := n)) {b | Antitone b} {b | StrictAnti b} := by
  refine ⟨fun b hb i j hij => ?_, fun b _ c _ h => funext fun i => ?_, fun c hc => ?_⟩
  · have := hb hij.le
    simp only [addStaircase]
    omega
  · exact Nat.add_right_cancel (congrFun h i)
  · have key : ∀ (k : ℕ) (i j : Fin n), j.val = i.val + k → c j + k ≤ c i := fun k => by
      induction k with
      | zero => exact fun i j h => (congrArg c (Fin.ext h)).le
      | succ k ih =>
        intro i j h
        have h1 := ih i ⟨i + k, by omega⟩ rfl
        have h2 : c j < c ⟨i + k, by omega⟩ := hc (Fin.lt_def.2 (by simp only; omega))
        omega
    have hc0 : ∀ i : Fin n, n - 1 - i ≤ c i := fun i =>
      (Nat.le_add_left _ _).trans
        (key (n - 1 - i) i ⟨n - 1, by have := i.2; omega⟩ (by have := i.2; simp only; omega))
    refine ⟨fun i => c i - (n - 1 - i), fun i j hij => ?_, funext fun i => ?_⟩
    · have := key (j.val - i.val) i j (by have := Fin.le_def.1 hij; omega)
      have := Fin.le_def.1 hij
      simp only
      omega
    · exact Nat.sub_add_cancel (hc0 i)

end AlternantSanity
end Published3

end
