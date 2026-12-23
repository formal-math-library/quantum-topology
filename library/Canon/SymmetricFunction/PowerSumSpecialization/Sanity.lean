/-
Tests for the specialisation by power sums.
-/
import Canon.Lemmas.Checks.LMOV.TransitionCoefficient
import Canon.Lemmas.SymmetricFunction.CauchyPairing
import Canon.SymmetricFunction.PowerSumSpecialization
import Canon.SymmetricFunction.PowerSum.Sanity
import Canon.SymmetricFunction.Schur.Sanity

/-!
# Tests for the specialisation by power sums

* it sends `p_k` to the given value, and it is the only homomorphism that does; the value `p 0`
  plays no part;
* `h₂ = (p₁² + p₂) / 2`, and the Schur functions of the diagrams `(1, 1)`, `(1, 1, 1)`, `(2, 1)` go
  to `(p₁² - p₂) / 2`, `(p₁³ - 3 p₁ p₂ + 2 p₃) / 6`, `(p₁³ - p₃) / 3`;
* the Schur function of any diagram goes to the sum of `χ(μ) / z_μ p_μ` over the cycle types, with
  the irreducible character `χ` of the diagram;
* at the power sums of finitely many numbers it evaluates in those variables.
-/

namespace SymmetricFunction.SpecializationSanity

open MvPolynomial Finset SymmetricFunction.Sanity Checks.TransitionCoefficient

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The complete functions go to the solution of Newton's recursion. -/
theorem specializePowerSum_complete (p : ℕ → K) (j : ℕ) :
    specializePowerSum p (complete ℚ (j : ℤ)) = completeOfPowerSum p j := by
  cases j with
  | zero => simp [complete, completeOfPowerSum]
  | succ j => rw [complete_succ, specializePowerSum, aeval_X]

/-- The solution satisfies Newton's identity. -/
theorem completeOfPowerSum_newton (p : ℕ → K) (k : ℕ) :
    ((k + 1 : ℕ) : K) * completeOfPowerSum p (k + 1) =
      ∑ i ∈ range (k + 1), p (i + 1) * completeOfPowerSum p (k - i) := by
  rw [completeOfPowerSum, ← Fin.sum_univ_eq_sum_range
    (fun i => p (i + 1) * completeOfPowerSum p (k - i)), ← map_natCast (algebraMap ℚ K),
    ← Algebra.smul_def, smul_smul]
  have h : ((k + 1 : ℕ) : ℚ) * ((k : ℚ) + 1)⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  rw [h, one_smul]

/-- The power sum of degree `k ≥ 1` goes to the given value. -/
theorem specializePowerSum_powerSum (p : ℕ → K) (k : ℕ) :
    specializePowerSum p (powerSum ℚ (k + 1)) = p (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := congrArg (specializePowerSum p) (powerSum_newton ℚ k)
    rw [map_mul, map_natCast, map_sum] at h
    have hX : specializePowerSum p (X k) = completeOfPowerSum p (k + 1) := by
      rw [specializePowerSum, aeval_X]
    rw [hX, completeOfPowerSum_newton, sum_range_succ, sum_range_succ] at h
    simp only [map_mul, specializePowerSum_complete] at h
    rw [sum_congr rfl (fun i hi => congrArg (· * completeOfPowerSum p (k - i))
      (ih i (mem_range.1 hi)).symm), add_right_inj] at h
    simpa [completeOfPowerSum] using h.symm

/-- A homomorphism with these values on the power sums is the specialisation. -/
theorem specializePowerSum_unique (p : ℕ → K) (φ : MvPolynomial ℕ ℚ →ₐ[ℚ] K)
    (h : ∀ k, φ (powerSum ℚ (k + 1)) = p (k + 1)) : φ = specializePowerSum p := by
  refine algHom_ext fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hc : ∀ j, j ≤ m → φ (complete ℚ j) = specializePowerSum p (complete ℚ j) := fun j hj => by
      cases j with
      | zero => simp [complete]
      | succ j => rw [complete_succ, ih j (by omega)]
    have e := congrArg φ (powerSum_newton ℚ m)
    have e' := congrArg (specializePowerSum p) (powerSum_newton ℚ m)
    simp only [map_mul, map_natCast, map_sum, h, specializePowerSum_powerSum] at e e'
    rw [sum_congr rfl fun i _ => by rw [hc (m - i) (Nat.sub_le _ _)], ← e'] at e
    have hu : IsUnit ((m + 1 : ℕ) : K) := by
      rw [← map_natCast (algebraMap ℚ K)]
      exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 m.succ_ne_zero)).map _
    exact hu.mul_left_cancel e

/-- The value `p 0` plays no part. -/
theorem specializePowerSum_congr {p q : ℕ → K} (h : ∀ k, p (k + 1) = q (k + 1)) :
    specializePowerSum p = specializePowerSum q :=
  specializePowerSum_unique q _ fun k => (specializePowerSum_powerSum p k).trans (h k)

/-- `h₂` goes to `(p₁² + p₂) / 2`. -/
theorem specializePowerSum_two (p : ℕ → K) :
    specializePowerSum p (X 1) = (2 : ℚ)⁻¹ • (p 1 * p 1 + p 2) := by
  simp [specializePowerSum, completeOfPowerSum, Fin.sum_univ_two]
  norm_num

/-- The elementary functions of degree two and three and the Schur function of the hook go to
their expansions in the values of the power sums, with the signs of Newton's identities. -/
theorem specializePowerSum_schur (p : ℕ → K) :
    specializePowerSum p (schur ℚ (YoungDiagram.ofRowLens [1, 1] (by decide))) =
        (2 : ℚ)⁻¹ • (p 1 * p 1 - p 2) ∧
      specializePowerSum p (schur ℚ (YoungDiagram.ofRowLens [1, 1, 1] (by decide))) =
        (6 : ℚ)⁻¹ • (p 1 * p 1 * p 1 - 3 * (p 1 * p 2) + 2 * p 3) ∧
      specializePowerSum p (schur ℚ (YoungDiagram.ofRowLens [2, 1] (by decide))) =
        (3 : ℚ)⁻¹ • (p 1 * p 1 * p 1 - p 3) := by
  have hdiv : ∀ (n : ℕ) (x y : K), n ≠ 0 → (n : K) * x = y → x = (n : ℚ)⁻¹ • y :=
    fun n x y hn h => by
      rw [← h, ← map_natCast (algebraMap ℚ K), ← Algebra.smul_def, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
  have h1 := completeOfPowerSum_newton p 0
  have h2 := completeOfPowerSum_newton p 1
  have h3 := completeOfPowerSum_newton p 2
  have h0 : completeOfPowerSum p 0 = 1 := by rw [completeOfPowerSum]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceAdd, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, one_mul, h0, mul_one] at h1 h2 h3
  rw [h1] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [SymmetricFunction.Sanity.schur_column_two]
    refine hdiv 2 _ _ two_ne_zero ?_
    simp only [map_sub, map_mul, specializePowerSum, aeval_X, Nat.reduceAdd, h1, Nat.cast_ofNat]
    linear_combination -h2
  · rw [SymmetricFunction.Sanity.schur_column_three]
    refine hdiv 6 _ _ (by norm_num) ?_
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, specializePowerSum, aeval_X,
      Nat.reduceAdd, h1, Nat.cast_ofNat]
    linear_combination 2 * h3 - 5 * p 1 * h2
  · rw [SymmetricFunction.Sanity.schur_hook]
    refine hdiv 3 _ _ three_ne_zero ?_
    simp only [map_sub, map_mul, specializePowerSum, aeval_X, Nat.reduceAdd, h1, Nat.cast_ofNat]
    linear_combination p 1 * h2 - h3

/-- The formula of Frobenius: the Schur function of a diagram `A` goes to the average, over the
permutations `σ` of the cells, of the trace of `σ` on the irreducible representation that belongs
to `A`, its Specht module, times the product of the values `p k` over the lengths `k` of the cycles
of `σ`. A permutation of cycle type `μ` has `n ! / z_μ` conjugates, so this is the sum of the
products `χ_A(μ) / z_μ p_μ` over the partitions `μ` of the number `n` of cells. -/
theorem specializePowerSum_schur_eq_average (p : ℕ → K) (A : YoungDiagram) :
    specializePowerSum p (schur ℚ A) = (A.cells.card.factorial : ℚ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin A.cells.card),
        (A.spechtSubrep ℚ).toRepresentation.character σ • (σ.partition.parts.map p).prod := by
  classical
  set G : (ℕ →₀ ℕ) → K := fun μ => symmetricCharacter A μ • μ.prod fun m e => p (m + 1) ^ e
  have hn : (A.cells.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [sum_congr rfl (g := fun σ => G (cycleCounts σ)) fun σ _ => ?_, Finset.sum_comp G,
    eq_inv_smul_iff₀ hn, specializePowerSum_eq_aeval_powerSumExpansion, aeval_def, eval₂_eq,
    smul_sum]
  · have hsub : (powerSumExpansion A).support ⊆
        univ.image (cycleCounts (n := A.cells.card)) := fun μ hμ => by
      obtain ⟨σ, hσ⟩ :=
        exists_cycleCounts_eq (weight_eq_card_of_coeff_ne_zero (mem_support_iff.1 hμ))
      exact mem_image.2 ⟨σ, mem_univ σ, hσ⟩
    rw [sum_subset hsub fun μ _ hμ => by rw [notMem_support_iff.1 hμ]; simp]
    refine sum_congr rfl fun μ hμ => ?_
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hμ
    have hw : Finsupp.weight partWeight (cycleCounts σ) = A.cells.card :=
      (Checks.SymmetricCharacter.weight_eq_card fun _ => rfl).trans (Fintype.card_fin _)
    rw [← card_filter_mul hw]
    simp only [G, symmetricCharacter]
    rw [← Algebra.smul_def, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul,
      mul_assoc]
    rfl
  · rw [← Checks.SymmetricCharacter.symmetricCharacter_eq_character A σ (μ := cycleCounts σ)
      fun _ => rfl, ← Checks.SymmetricCharacter.cycleWeight_eq_prod_parts,
      Checks.SymmetricCharacter.cycleWeight_eq_prod (μ := cycleCounts σ) fun _ => rfl]

/-- At the power sums of finitely many numbers the generators go to the complete functions of
these numbers. -/
theorem specializePowerSum_finite {N : ℕ} (x : Fin N → ℚ) (m : ℕ) :
    specializePowerSum (fun k => ∑ a, x a ^ k) (X m) = JacobiTrudi.completeHom x (m + 1) := by
  have h : (aeval fun j => JacobiTrudi.completeHom x (j + 1) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ) =
      specializePowerSum fun k => ∑ a, x a ^ k :=
    specializePowerSum_unique _ _ fun k =>
      Sanity.map_powerSum x (RingHomClass.toRingHom
        (aeval fun j => JacobiTrudi.completeHom x (j + 1) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ))
        (fun j => aeval_X _ _) k
  rw [← h, aeval_X]

end SymmetricFunction.SpecializationSanity
