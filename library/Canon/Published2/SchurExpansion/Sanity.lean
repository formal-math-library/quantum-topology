import Canon.Published2.SchurExpansion
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Canon.Lemmas.SymmetricFunction.SchurSmall
import Canon.SymmetricFunction.Character.Sanity

/-!
# Tests for the expansion of Schur functions in power sums

A polynomial in the power sums is the Schur function `s_A` exactly when its coefficients are those
of the definition. They vanish for partitions of another size. The expansions of the Schur functions
with two boxes and of the hook with three boxes are computed.
-/

namespace Published2.SchurExpansionTests

open SchurExpansion SymmetricFunction MvPolynomial YoungDiagram

/-- The coefficient, read off from the polynomial in the power sums. -/
private lemma powerSumCoeff_eq (A : YoungDiagram) (μ : ℕ →₀ ℕ) :
    powerSumCoeff A μ = (powerSumExpansion A).coeff μ := by
  rw [powerSumCoeff, symmetricCharacter, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.2 (CharacterSanity.cycleTypeCentralizer_ne_zero μ))]

/-- The polynomial `P` in the power sums `p₁, p₂, …` is the Schur function `s_A` if and only if its
coefficients are those of the definition. -/
theorem aeval_powerSum_eq_schur_iff (A : YoungDiagram) (P : MvPolynomial ℕ ℚ) :
    aeval (fun m => powerSum ℚ (m + 1)) P = schur ℚ A ↔ ∀ μ, P.coeff μ = powerSumCoeff A μ := by
  simp_rw [powerSumCoeff_eq, ← MvPolynomial.ext_iff]
  exact powerSumEquiv.symm_apply_eq (x := P) (y := schur ℚ A)

/-- The coefficient vanishes unless the partition has the size of the diagram. -/
theorem sum_eq_card {A : YoungDiagram} {μ : ℕ →₀ ℕ} (h : powerSumCoeff A μ ≠ 0) :
    μ.sum (fun m e => e * (m + 1)) = A.card := by
  rw [powerSumCoeff_eq] at h
  simpa [Finsupp.weight_apply, partWeight] using weight_eq_card_of_coeff_ne_zero h

/-- The two monomials of degree two in the power sums differ. -/
private lemma single_ne : Finsupp.single (0 : ℕ) 2 ≠ Finsupp.single 1 1 := by
  rw [Ne, Finsupp.single_eq_single_iff]; omega

/-- `s₂ = (p₁² + p₂) / 2`. -/
theorem powerSumCoeff_row :
    powerSumCoeff (ofRowLens [2] (by decide)) (Finsupp.single 0 2) = 1 / 2 ∧
      powerSumCoeff (ofRowLens [2] (by decide)) (Finsupp.single 1 1) = 1 / 2 := by
  simp only [powerSumCoeff_eq, powerSumExpansion, specializePowerSum_schur_row, X_pow_eq_monomial,
    coeff_add, coeff_C_mul]
  simp [X, coeff_monomial, single_ne, single_ne.symm]

/-- `s₁₁ = (p₁² - p₂) / 2`. -/
theorem powerSumCoeff_column :
    powerSumCoeff (ofRowLens [1, 1] (by decide)) (Finsupp.single 0 2) = 1 / 2 ∧
      powerSumCoeff (ofRowLens [1, 1] (by decide)) (Finsupp.single 1 1) = -1 / 2 := by
  simp only [powerSumCoeff_eq, powerSumExpansion, specializePowerSum_schur_column,
    X_pow_eq_monomial, coeff_sub, coeff_C_mul]
  simp [X, coeff_monomial, single_ne, single_ne.symm, neg_div]

/-- `s₂₁ = (p₁³ - p₃) / 3`. -/
theorem powerSumCoeff_hook :
    powerSumCoeff (ofRowLens [2, 1] (by decide)) (Finsupp.single 0 3) = 1 / 3 ∧
      powerSumCoeff (ofRowLens [2, 1] (by decide)) (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 ∧
      powerSumCoeff (ofRowLens [2, 1] (by decide)) (Finsupp.single 2 1) = -1 / 3 := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, -⟩ := CharacterSanity.symmetricCharacter_tables
  obtain ⟨-, -, z1, z2, z3⟩ := CharacterSanity.cycleTypeCentralizer_values
  simp only [CharacterSanity.cycleType, Finsupp.single_zero, add_zero, zero_add] at *
  simp only [powerSumCoeff, h1, h2, h3, z1, z2, z3]
  norm_num

end Published2.SchurExpansionTests
