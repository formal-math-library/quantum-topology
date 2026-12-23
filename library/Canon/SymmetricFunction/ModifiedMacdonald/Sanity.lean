/-
Tests of the modified Macdonald functions.
-/
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.SymmetricFunction.Macdonald.Sanity
import Canon.SymmetricFunction.ModifiedMacdonald
import Canon.SymmetricFunction.Schur.Sanity

/-!
# Tests of the scaling of power sums and of the modified Macdonald functions

* the scaling multiplies `p_k` by `c k`, is the only such homomorphism, composes, and is the
  identity for `c = 1`;
* `H̃_∅ = 1` and `H̃_(1) = p₁`;
* `H̃_(1,1) = s_(2) + t s_(1,1)` for all `q`, `t`, `H̃_(2) = s_(2) + 2 s_(1,1)` at `q = 2`,
  `t = 1/3`, and `H̃_(2,1) = s_(3) + (q + t) s_(2,1) + s_(1,1,1)` at `q t = 1`, the values of Garsia
  and Haiman;
* the Macdonald function of the column is not its modified function, the function of the column is
  not that of the row, and none exists at `t = 1`.
-/

noncomputable section

namespace SymmetricFunction.ModifiedMacdonaldTests

open MvPolynomial SymmetricFunction.MacdonaldSanity

variable {K : Type*} [Field K] [CharZero K]

/-- Value: the scaling multiplies the power sum `p_k` by `c k`. -/
theorem powerSumScaling_powerSum (c : ℕ → K) (k : ℕ) (hk : 0 < k) :
    powerSumScaling c (powerSum K k) = c k • powerSum K k := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [← SkeinStructure.map_powerSum_ringHom (algebraMap ℚ K) (k + 1), powerSumScaling,
    aeval_map_algebraMap]
  exact specializePowerSum_apply_powerSum (fun k => c k • powerSum K k) k |>.trans
    (by rw [SkeinStructure.map_powerSum_ringHom])

/-- The scaling is the only homomorphism with these values. -/
theorem eq_powerSumScaling (c : ℕ → K) (ψ : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K)
    (h : ∀ k, 0 < k → ψ (powerSum K k) = c k • powerSum K k) : ψ = powerSumScaling c := by
  refine AlgHom.ext_of_adjoin_eq_top SkeinStructure.adjoin_powerSum_eq_top ?_
  rintro _ ⟨k, rfl⟩
  exact (h _ k.succ_pos).trans (powerSumScaling_powerSum c _ k.succ_pos).symm

/-- Value: the scalings compose by the product of the factors. -/
theorem powerSumScaling_comp (c d : ℕ → K) :
    (powerSumScaling c).comp (powerSumScaling d) = powerSumScaling fun k => c k * d k :=
  eq_powerSumScaling _ _ fun k hk => by
    rw [AlgHom.comp_apply, powerSumScaling_powerSum d k hk, map_smul,
      powerSumScaling_powerSum c k hk, smul_smul, mul_comm]

/-- Value: the scaling by `1` is the identity. -/
theorem powerSumScaling_one : powerSumScaling (fun _ => (1 : K)) = AlgHom.id K _ :=
  (eq_powerSumScaling _ _ fun k _ => by simp).symm

/-- The images of `h₁` and `h₂`. -/
theorem powerSumScaling_X (c : ℕ → K) :
    powerSumScaling c (X 0) = c 1 • (X 0 : MvPolynomial ℕ K) ∧
      2 * powerSumScaling c (X 1) =
        (c 1 • (X 0 : MvPolynomial ℕ K)) ^ 2 + c 2 • (2 * X 1 - X 0 ^ 2) := by
  have h1 : powerSum K 1 = X 0 := by rw [powerSum]; simp [complete]
  have h2 : powerSum K 2 = 2 * X 1 - X 0 ^ 2 := by
    rw [powerSum]
    simp [complete, h1]
    ring
  have e0 : powerSumScaling c (X 0) = c 1 • (X 0 : MvPolynomial ℕ K) := by
    rw [← h1, powerSumScaling_powerSum c 1 one_pos]
  refine ⟨e0, ?_⟩
  have e := powerSumScaling_powerSum c 2 two_pos
  rw [h2, map_sub, map_mul, map_pow, map_ofNat, e0] at e
  linear_combination e

/-- Example: `H̃_∅ = 1`. -/
theorem isModifiedMacdonald_bot (q t : K) (ht : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1) :
    IsModifiedMacdonald q t ⊥ 1 :=
  ⟨1, MacdonaldSanity.bot q t⁻¹ ht, by simp [integralFormFactor]⟩

/-- Example: `H̃_(1) = p₁`. -/
theorem isModifiedMacdonald_box (q t : K) (ht : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1) :
    IsModifiedMacdonald q t box (X 0) := by
  refine ⟨X 0, isMacdonaldFunction_box q t⁻¹ ht, ?_⟩
  have hc : box.cells = {(0, 0)} := by decide
  have h : 1 - t⁻¹ ≠ 0 := sub_ne_zero.2 fun e => ht 0 (by simpa using e.symm)
  rw [(powerSumScaling_X _).1, smul_smul]
  simp [integralFormFactor, hc, row_lens, mul_inv_cancel₀ h]

/-- Value: `H̃_(1,1) = s_(2) + t s_(1,1)`. -/
theorem isModifiedMacdonald_column (q t : K) (ht : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1) (ht0 : t ≠ 0) :
    IsModifiedMacdonald q t column (X 1 + t • (X 0 * X 0 - X 1)) := by
  refine ⟨_, isMacdonaldFunction_column q t⁻¹ ht, ?_⟩
  have hc : column.cells = {(0, 0), (1, 0)} := by decide
  obtain ⟨h0, h1⟩ := powerSumScaling_X (K := K) fun k => (1 - t⁻¹ ^ k)⁻¹
  have a1 : 1 - t⁻¹ ≠ 0 := sub_ne_zero.2 fun e => ht 0 (by simpa using e.symm)
  have a2 : 1 - t⁻¹ ^ 2 ≠ 0 := sub_ne_zero.2 fun e => ht 1 e.symm
  have hF : t ^ (∑ b ∈ column.cells, b.1) * integralFormFactor q t⁻¹ column =
      t * ((1 - t⁻¹ ^ 2) * (1 - t⁻¹)) := by
    simp [integralFormFactor, hc, row_lens]
  rw [hF, TwoBoxes.schur_column, map_sub, map_mul, h0]
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun x => ?_
  have e1 := congrArg (eval x) h1
  simp only [pow_one, smul_eq_C_mul, map_mul, map_pow, map_sub, map_add, map_ofNat, eval_C,
    eval_X] at e1 ⊢
  generalize eval x (powerSumScaling _ (X 1)) = y at e1 ⊢
  have ha := inv_mul_cancel₀ a1
  have hb := inv_mul_cancel₀ a2
  have hT := mul_inv_cancel₀ ht0
  generalize (1 - t⁻¹)⁻¹ = a, (1 - t⁻¹ ^ 2)⁻¹ = b at e1 ha hb ⊢
  generalize t⁻¹ = T at ha hb hT ⊢
  linear_combination -(x 0 ^ 2 + (2 * x 1 - x 0 ^ 2)) / 2 * hT -
    t * (1 + T) * x 0 ^ 2 / 2 * (a * (1 - T) + 1) * ha +
    t * (1 - T) * (2 * x 1 - x 0 ^ 2) / 2 * hb + t * (1 - T ^ 2) * (1 - T) / 2 * e1

/-- Value: `H̃_(2) = s_(2) + q s_(1,1)` at `q = 2`, `t = 1/3`. -/
theorem isModifiedMacdonald_row :
    IsModifiedMacdonald (2 : ℚ) (1 / 3) row (X 1 + (2 : ℚ) • (X 0 * X 0 - X 1)) := by
  have ht : ((1 : ℚ) / 3)⁻¹ = 3 := by norm_num
  refine ⟨_, ht.symm ▸ isMacdonaldFunction_row, ?_⟩
  have hc : row.cells = {(0, 0), (0, 1)} := by decide
  have hr : row.colLen 1 = 1 := SmallDiagrams.colLen_eq fun i => by
    rcases i with _ | i <;> simp [YoungDiagram.mem_ofRowLens]
  obtain ⟨h0, h1⟩ := powerSumScaling_X (K := ℚ) fun k => (1 - ((1 : ℚ) / 3)⁻¹ ^ k)⁻¹
  have hF : ((1 : ℚ) / 3) ^ (∑ b ∈ row.cells, b.1) *
      integralFormFactor (2 : ℚ) ((1 : ℚ) / 3)⁻¹ row = 10 := by
    simp [integralFormFactor, hc, hr, row_lens]
    norm_num
  rw [hF, map_add, map_smul,
    SmallDiagrams.schur_row_eq_X ℚ (n := 1) row_lens.2.2.1 row_lens.2.2.2.1, TwoBoxes.schur_column,
    map_sub, map_mul, h0]
  refine MvPolynomial.funext fun x => ?_
  have e1 := congrArg (eval x) h1
  simp [smul_eq_C_mul] at e1 ⊢
  norm_num at e1 ⊢
  linear_combination (-4 : ℚ) * e1

/-- The diagram of a row of two boxes and one of one box. -/
abbrev hook : YoungDiagram := .ofRowLens [2, 1] (by decide)

/-- The image of `h₃`. -/
theorem powerSumScaling_X_two (c : ℕ → K) :
    6 * powerSumScaling c (X 2) =
      (c 1 • (X 0 : MvPolynomial ℕ K)) ^ 3 +
        3 * (c 1 • X 0) * (c 2 • (2 * X 1 - X 0 ^ 2)) +
          2 * (c 3 • (3 * X 2 - 3 * (X 0 * X 1) + X 0 ^ 3)) := by
  have h1 : powerSum K 1 = X 0 := by rw [powerSum]; simp [complete]
  have h2 : powerSum K 2 = 2 * X 1 - X 0 ^ 2 := by
    rw [powerSum]
    simp [complete, h1]
    ring
  have h3 : powerSum K 3 = 3 * X 2 - 3 * (X 0 * X 1) + X 0 ^ 3 := by
    rw [powerSum]
    simp [complete, h1, h2, Fin.sum_univ_two]
    ring
  obtain ⟨e0, e1⟩ := powerSumScaling_X c
  have e := powerSumScaling_powerSum c 3 three_pos
  rw [h3] at e
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, e0] at e
  linear_combination 2 * e + 3 * (c 1 • (X 0 : MvPolynomial ℕ K)) * e1

/-- Value: `H̃_(2,1) = s_(3) + (q + t) s_(2,1) + q t s_(1,1,1)`, here for `q t = 1`. -/
theorem isModifiedMacdonald_hook {q : K} (hq : ∀ k : ℕ, q ^ (k + 1) ≠ 1) (hq0 : q ≠ 0) :
    IsModifiedMacdonald q q⁻¹ hook
      (X 2 + (q + q⁻¹) • (X 1 * X 0 - X 2) + (X 0 ^ 3 - 2 * (X 0 * X 1) + X 2)) := by
  refine ⟨schur K hook, by rw [inv_inv]; exact isMacdonaldFunction_diagonal hq hook, ?_⟩
  have hc : hook.cells = {(0, 0), (0, 1), (1, 0)} := by decide
  have hl : hook.rowLen 0 = 2 ∧ hook.rowLen 1 = 1 ∧ hook.colLen 0 = 2 ∧ hook.colLen 1 = 1 := by
    refine ⟨SmallDiagrams.rowLen_eq fun j => ?_, SmallDiagrams.rowLen_eq fun j => ?_,
      SmallDiagrams.colLen_eq fun i => ?_, SmallDiagrams.colLen_eq fun i => ?_⟩
    · rcases j with _ | _ | j <;> simp [YoungDiagram.mem_ofRowLens]
    · rcases j with _ | j <;> simp [YoungDiagram.mem_ofRowLens]
    · rcases i with _ | _ | i <;> simp [YoungDiagram.mem_ofRowLens]
    · rcases i with _ | _ | i <;> simp [YoungDiagram.mem_ofRowLens]
  have hF : q⁻¹ ^ (∑ b ∈ hook.cells, b.1) * integralFormFactor q q⁻¹⁻¹ hook =
      q⁻¹ * ((1 - q ^ 3) * ((1 - q) * (1 - q))) := by
    simp [integralFormFactor, hc, hl, ← pow_succ', -mul_eq_mul_left_iff]
  have a1 : 1 - q ≠ 0 := sub_ne_zero.2 fun e => hq 0 (by simpa using e.symm)
  have a2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.2 fun e => hq 1 e.symm
  have a3 : 1 - q ^ 3 ≠ 0 := sub_ne_zero.2 fun e => hq 2 e.symm
  rw [hF, Sanity.schur_hook, inv_inv, map_sub, map_mul]
  obtain ⟨h0, h1⟩ := powerSumScaling_X (K := K) fun k => (1 - q ^ k)⁻¹
  have h2 := powerSumScaling_X_two (K := K) fun k => (1 - q ^ k)⁻¹
  rw [h0]
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun x => ?_
  have e1 := congrArg (eval x) h1
  have e2 := congrArg (eval x) h2
  simp only [pow_one, smul_eq_C_mul, map_mul, map_pow, map_sub, map_add, map_ofNat, eval_C,
    eval_X] at e1 e2 ⊢
  generalize eval x (powerSumScaling _ (X 1)) = y at e1 ⊢
  generalize eval x (powerSumScaling _ (X 2)) = z at e2 ⊢
  obtain rfl : y = _ := (eq_div_iff two_ne_zero).2 ((mul_comm _ _).trans e1)
  obtain rfl : z = _ := (eq_div_iff (by norm_num : (6 : K) ≠ 0)).2 ((mul_comm _ _).trans e2)
  field_simp
  ring

/-- Failing example: a Macdonald function is not its modified function. -/
theorem not_isModifiedMacdonald_schur_column (q : ℚ) :
    ¬ IsModifiedMacdonald q (1 / 3) column (schur ℚ column) := by
  intro h
  have ht : ∀ k : ℕ, ((1 : ℚ) / 3)⁻¹ ^ (k + 1) ≠ 1 := fun k => by
    norm_num; exact three_pow_ne_one k
  obtain ⟨P, ⟨_, -, c, hc, hP, huniq⟩, hH⟩ := h
  obtain ⟨P', ⟨_, -, c', hc', hP', -⟩, hH'⟩ :=
    isModifiedMacdonald_column q (1 / 3 : ℚ) ht (by norm_num)
  rw [huniq c' hc'] at hP'
  rw [hP'.trans hP.symm, ← hH, TwoBoxes.schur_column] at hH'
  have e := congrArg (eval fun m => if m = 0 then (0 : ℚ) else 1) hH'
  simp [smul_eq_C_mul] at e
  norm_num at e

/-- Failing example: there is no modified function at `t = 1`. -/
theorem not_isModifiedMacdonald_one (q : ℚ) (μ : YoungDiagram) (H : MvPolynomial ℕ ℚ) :
    ¬ IsModifiedMacdonald q 1 μ H := fun ⟨_, ⟨_, ht, _⟩, _⟩ => ht 0 (by simp)

end SymmetricFunction.ModifiedMacdonaldTests

end
