/-
Tests of the characters of symmetric groups.
-/
import Canon.Lemmas.Checks.CentralizerOrder
import Canon.Lemmas.Checks.SymmetricCharacter
import Canon.SymmetricFunction.Character
import Canon.SymmetricFunction.Schur.Sanity
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Tests of the characters

* the numbers `z_μ` of the partitions of `2` and `3`, and the class sizes of `S_3`;
* `z_μ` is the order of the centraliser of every permutation of cycle type `μ`, whose class has
  `n ! / z_μ` elements;
* the formula of Frobenius: specialised at any power sums `s_A` is `∑ χ_A(μ) / z_μ p_μ`;
* the values are the traces of permutations on the Specht modules;
* the character tables of `S_1`, `S_2` and `S_3`;
* the value is `0` at a cycle type of another size.
-/

noncomputable section

namespace SymmetricFunction.CharacterSanity

open MvPolynomial YoungDiagram

/-- The cycle type with `a` parts `1`, `b` parts `2` and `c` parts `3`. -/
def cycleType (a b c : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- The numbers `z_μ` of the partitions of `2` and `3`. -/
theorem cycleTypeCentralizer_values :
    cycleTypeCentralizer (cycleType 2 0 0) = 2 ∧ cycleTypeCentralizer (cycleType 0 1 0) = 2 ∧
      cycleTypeCentralizer (cycleType 3 0 0) = 6 ∧ cycleTypeCentralizer (cycleType 1 1 0) = 2 ∧
      cycleTypeCentralizer (cycleType 0 0 1) = 3 := by
  have key : ∀ a b c, cycleTypeCentralizer (cycleType a b c) =
      1 ^ a * a.factorial * (2 ^ b * b.factorial) * (3 ^ c * c.factorial) := fun a b c => by
    rw [cycleTypeCentralizer, Finsupp.prod_of_support_subset _ (s := {0, 1, 2})]
    · simp [cycleType, mul_assoc]
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      simp only [not_or] at hne
      exact Finsupp.mem_support_iff.1 hx (by simp [cycleType, hne.1, hne.2.1, hne.2.2])
    · simp
  simp [key, Nat.factorial]

/-- The classes of `S_3` have `6 / z_μ` elements, six in all. -/
theorem class_sizes_three :
    (6 : ℚ) / cycleTypeCentralizer (cycleType 3 0 0) +
        6 / cycleTypeCentralizer (cycleType 1 1 0) +
        6 / cycleTypeCentralizer (cycleType 0 0 1) = 6 := by
  obtain ⟨-, -, h1, h2, h3⟩ := cycleTypeCentralizer_values
  rw [h1, h2, h3]
  norm_num

/-- The number `z_μ` is the order of the centraliser of every permutation with `μ m` cycles of
length `m + 1`, fixed points being cycles of length one. -/
theorem natCard_centralizer {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    {μ : ℕ →₀ ℕ} (hμ : ∀ m, μ m = σ.partition.parts.count (m + 1)) :
    Nat.card (Subgroup.centralizer {σ}) = cycleTypeCentralizer μ :=
  Checks.CentralizerOrder.natCard_centralizer σ hμ

/-- The class of such a permutation of `n` points has `n ! / z_μ` elements. -/
theorem natCard_isConj_mul {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    {μ : ℕ →₀ ℕ} (hμ : ∀ m, μ m = σ.partition.parts.count (m + 1)) :
    Nat.card {τ : Equiv.Perm α | IsConj σ τ} * cycleTypeCentralizer μ =
      (Fintype.card α).factorial :=
  Checks.CentralizerOrder.natCard_isConj_mul σ hμ

/-- The number `z_μ` is not `0`. -/
theorem cycleTypeCentralizer_ne_zero (μ : ℕ →₀ ℕ) : cycleTypeCentralizer μ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ =>
    mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero m)) (Nat.factorial_ne_zero _)

/-- The formula of Frobenius. -/
theorem specializePowerSum_schur {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ → K)
    (A : YoungDiagram) :
    specializePowerSum p (schur ℚ A) = ∑ μ ∈ (powerSumExpansion A).support,
      algebraMap ℚ K (symmetricCharacter A μ / cycleTypeCentralizer μ) *
        μ.prod fun m e => p (m + 1) ^ e := by
  have h : (aeval fun m => p (m + 1)).comp
      (specializePowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ))) = specializePowerSum p := by
    refine algHom_ext fun m => ?_
    simp only [AlgHom.comp_apply, specializePowerSum, aeval_X]
    generalize m + 1 = k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => simp [completeOfPowerSum]
      | succ k =>
        rw [completeOfPowerSum, completeOfPowerSum, map_smul, map_sum]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_mul, ih _ (by omega), aeval_X]
        simp
  rw [← h, AlgHom.comp_apply, ← powerSumExpansion, aeval_def, eval₂_eq]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [symmetricCharacter, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.2 (cycleTypeCentralizer_ne_zero μ))]
  rfl

/-- The expansions of the Schur functions of at most three boxes. -/
theorem powerSumExpansion_values :
    powerSumExpansion (ofRowLens [1] (by decide)) = X 0 ∧
      powerSumExpansion (ofRowLens [2] (by decide)) = C (1 / 2) * X 0 ^ 2 + C (1 / 2) * X 1 ∧
      powerSumExpansion (ofRowLens [1, 1] (by decide)) =
        C (1 / 2) * X 0 ^ 2 - C (1 / 2) * X 1 ∧
      powerSumExpansion (ofRowLens [3] (by decide)) =
        C (1 / 6) * X 0 ^ 3 + C (1 / 2) * (X 0 * X 1) + C (1 / 3) * X 2 ∧
      powerSumExpansion (ofRowLens [2, 1] (by decide)) = C (1 / 3) * X 0 ^ 3 - C (1 / 3) * X 2 ∧
      powerSumExpansion (ofRowLens [1, 1, 1] (by decide)) =
        C (1 / 6) * X 0 ^ 3 - C (1 / 2) * (X 0 * X 1) + C (1 / 3) * X 2 := by
  have key : ∀ m, specializePowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) (X m) =
      completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) (m + 1) := fun m => by
    rw [specializePowerSum, aeval_X]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine MvPolynomial.funext fun x => ?_
  · rw [powerSumExpansion, Sanity.schur_row 0, key]
    simp [completeOfPowerSum]
  · rw [powerSumExpansion, Sanity.schur_row 1, key]
    simp [completeOfPowerSum, Fin.sum_univ_succ]
    ring
  · rw [powerSumExpansion, Sanity.schur_column_two, map_sub, map_mul, key, key]
    simp [completeOfPowerSum, Fin.sum_univ_succ]
    ring
  · rw [powerSumExpansion, Sanity.schur_row 2, key]
    simp [completeOfPowerSum, Fin.sum_univ_succ]
    ring
  · rw [powerSumExpansion, Sanity.schur_hook, map_sub, map_mul, key, key, key]
    simp [completeOfPowerSum, Fin.sum_univ_succ]
    ring
  · rw [powerSumExpansion, Sanity.schur_column_three]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, key]
    simp [completeOfPowerSum, Fin.sum_univ_succ]
    ring

/-- **The values are characters**: at the cycle type of a permutation the value of a Young diagram is
the trace of the permutation on the Specht module of the diagram, its irreducible representation. -/
theorem symmetricCharacter_eq_character (A : YoungDiagram) (σ : Equiv.Perm (Fin A.cells.card))
    {μ : ℕ →₀ ℕ} (hμ : ∀ m, μ m = σ.partition.parts.count (m + 1)) :
    symmetricCharacter A μ = (A.spechtSubrep ℚ).toRepresentation.character σ :=
  Checks.SymmetricCharacter.symmetricCharacter_eq_character A σ hμ

/-- The character tables of `S_1`, `S_2` and `S_3`. -/
theorem symmetricCharacter_tables :
    symmetricCharacter (ofRowLens [1] (by decide)) (cycleType 1 0 0) = 1 ∧
      symmetricCharacter (ofRowLens [2] (by decide)) (cycleType 0 1 0) = 1 ∧
      symmetricCharacter (ofRowLens [1, 1] (by decide)) (cycleType 2 0 0) = 1 ∧
      symmetricCharacter (ofRowLens [1, 1] (by decide)) (cycleType 0 1 0) = -1 ∧
      symmetricCharacter (ofRowLens [3] (by decide)) (cycleType 0 0 1) = 1 ∧
      symmetricCharacter (ofRowLens [2, 1] (by decide)) (cycleType 3 0 0) = 2 ∧
      symmetricCharacter (ofRowLens [2, 1] (by decide)) (cycleType 1 1 0) = 0 ∧
      symmetricCharacter (ofRowLens [2, 1] (by decide)) (cycleType 0 0 1) = -1 ∧
      symmetricCharacter (ofRowLens [1, 1, 1] (by decide)) (cycleType 1 1 0) = -1 := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := cycleTypeCentralizer_values
  obtain ⟨e1, e2, e11, e3, e21, e111⟩ := powerSumExpansion_values
  have hne : ∀ {a b c a' b' c' : ℕ}, (a, b, c) ≠ (a', b', c') →
      cycleType a b c ≠ cycleType a' b' c' := fun h e => h (by
    simpa [cycleType] using And.intro (DFunLike.congr_fun e 0)
      (And.intro (DFunLike.congr_fun e 1) (DFunLike.congr_fun e 2)))
  have hX0 : ∀ k, (X 0 : MvPolynomial ℕ ℚ) ^ k = monomial (cycleType k 0 0) 1 := fun k => by
    simp [X_pow_eq_monomial, cycleType]
  have hX01 : (X 0 * X 1 : MvPolynomial ℕ ℚ) = monomial (cycleType 1 1 0) 1 := by
    simp [X, monomial_mul, cycleType]
  have hX1 : (X 1 : MvPolynomial ℕ ℚ) = monomial (cycleType 0 1 0) 1 := by simp [X, cycleType]
  have hX2 : (X 2 : MvPolynomial ℕ ℚ) = monomial (cycleType 0 0 1) 1 := by simp [X, cycleType]
  have hc : cycleType 1 0 0 = Finsupp.single 0 1 := by simp [cycleType]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [symmetricCharacter, e1, hc]
    simp [cycleTypeCentralizer, Finsupp.prod_single_index, X]
  all_goals
    simp only [symmetricCharacter, e2, e11, e3, e21, e111, z1, z2, z3, z4, z5]
    try simp only [hX01]
    simp only [hX0, hX1, hX2, coeff_add, coeff_sub, coeff_C_mul, coeff_monomial]
    simp [hne]
  norm_num

/-- A cycle type of another size has the value `0`. -/
theorem symmetricCharacter_other_size :
    symmetricCharacter (ofRowLens [1] (by decide)) (cycleType 2 0 0) = 0 := by
  rw [symmetricCharacter, powerSumExpansion_values.1, X, coeff_monomial, if_neg, mul_zero]
  intro h
  simpa [cycleType] using DFunLike.congr_fun h 0

end SymmetricFunction.CharacterSanity

end
