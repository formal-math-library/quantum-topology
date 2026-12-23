/-
Tests for the irreducible representations of `SL(2, ℂ)` by matrices.
-/
import Canon.Ptolemy.SymPower
import Canon.Ptolemy.BoundaryUnipotent.Sanity
import Canon.Lemmas.Ptolemy.SymPowerUnipotentMatrix
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Tests for `Ptolemy.symPowerRep`

Its entries are the coefficients of the substituted basis polynomials; for `n = 2` it is the
identity; a diagonal matrix goes to the diagonal of powers `a ^ (n - 1 - 2j)`; upper unitriangular
matrices go to upper unitriangular ones, in dimension three with the entries `1, x, x², 2x`; an
arbitrary unipotent matrix goes to a unipotent one, and `-1` to `(-1) ^ (n - 1)`.  The `(n - 1)`st
power of a vector `v` goes to that of `g v`, and the representation is irreducible.
-/

namespace Ptolemy.SymPowerSanity

open MvPolynomial Matrix

noncomputable section

/-- The entries are the coefficients of the substituted basis polynomials. -/
theorem symPowerRep_apply (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ) (i j : Fin n) :
    (symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) i j =
      coeff (Finsupp.single (0 : Fin 2) (n - 1 - i) + Finsupp.single 1 (i : ℕ))
        ((C (g 0 0) * (X 0 : MvPolynomial (Fin 2) ℂ) + C (g 1 0) * X 1) ^ (n - 1 - j : ℕ) *
          (C (g 0 1) * X 0 + C (g 1 1) * X 1) ^ (j : ℕ)) := by
  change coeff (symExponent n i) (aeval _ (monomial (symExponent n j) (1 : ℂ))) = _
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp [symExponent, Fin.sum_univ_two, smul_eq_C_mul]

/-- In dimension two it is the identity. -/
theorem symPowerRep_two (g : SpecialLinearGroup (Fin 2) ℂ) : symPowerRep 2 g = g := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [symPowerRep_apply]
  fin_cases i <;> fin_cases j <;> simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]

/-- A diagonal matrix goes to the diagonal matrix of the powers `a ^ (n - 1 - j) * a⁻¹ ^ j`. -/
theorem symPowerRep_diagonal (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ) (h₀ : g 0 1 = 0)
    (h₁ : g 1 0 = 0) :
    (symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal fun j : Fin n => g 0 0 ^ (n - 1 - j : ℕ) * g 1 1 ^ (j : ℕ) := by
  refine Matrix.ext fun i j => ?_
  rw [symPowerRep_apply, h₀, h₁]
  simp only [map_zero, zero_mul, add_zero, zero_add, mul_pow, ← map_pow]
  rw [mul_mul_mul_comm, ← map_mul, coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul, one_mul, coeff_monomial, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    split_ifs with e
    · exact absurd (Fin.ext (by simpa using DFunLike.congr_fun e 1)) (Ne.symm h)
    · exact mul_zero _

/-- Upper unitriangular matrices go to upper unitriangular matrices. -/
theorem symPowerRep_mem_unipotentSubgroup (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ)
    (hg : g ∈ unipotentSubgroup 2) : symPowerRep n g ∈ unipotentSubgroup n := by
  rw [Sanity.mem_unipotentSubgroup_iff] at hg ⊢
  have key : ∀ i j : Fin n, j ≤ i →
      (symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) i j = if i = j then 1 else 0 := by
    intro i j hij
    rw [symPowerRep_apply, hg.2 0, hg.2 1, hg.1 1 0 (by decide)]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul]
    rw [add_pow, Finset.mul_sum, coeff_sum, Finset.sum_eq_single 0]
    · simp only [one_mul, pow_zero, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, X_pow_eq_monomial, monomial_mul,
        coeff_monomial]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h]
        split_ifs with e
        · exact absurd (Fin.ext (by simpa using DFunLike.congr_fun e 1)) (Ne.symm h)
        · rfl
    · intro k hk hk0
      simp only [mul_pow, ← map_pow, ← map_natCast
        (C : ℂ →+* MvPolynomial (Fin 2) ℂ)]
      have hk' : k ≤ (j : ℕ) := by simpa [Nat.lt_succ_iff] using hk
      have hi := i.isLt
      have hj : (j : ℕ) ≤ i := hij
      rw [show (X 0 : MvPolynomial (Fin 2) ℂ) ^ (n - 1 - j : ℕ) *
          (C (g 0 1 ^ k) * X 0 ^ k * X 1 ^ ((j : ℕ) - k) * C (((j : ℕ).choose k : ℂ))) =
          C (g 0 1 ^ k) * C (((j : ℕ).choose k : ℂ)) *
            (X 0 ^ (n - 1 - j : ℕ) * X 0 ^ k * X 1 ^ ((j : ℕ) - k)) by ring,
        ← map_mul, coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul, monomial_mul, coeff_monomial, if_neg, mul_zero]
      intro e
      have e1 := DFunLike.congr_fun e 1
      simp at e1
      omega
    · simp
  exact ⟨fun i j hij => by rw [key i j hij.le, if_neg hij.ne'],
    fun i => by rw [key i i le_rfl, if_pos rfl]⟩

/-- In dimension three the shear by `x` goes to the matrix with rows `(1, x, x²)`, `(0, 1, 2x)`,
`(0, 0, 1)`. -/
theorem symPowerRep_three (g : SpecialLinearGroup (Fin 2) ℂ) (x : ℂ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, x; 0, 1]) :
    (symPowerRep 3 g : Matrix (Fin 3) (Fin 3) ℂ) = !![1, x, x ^ 2; 0, 1, 2 * x; 0, 0, 1] := by
  refine Matrix.ext fun i j => ?_
  rw [symPowerRep_apply, hg]
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, mul_add, add_mul, X, monomial_mul, C_mul_monomial, coeff_monomial,
      two_mul, coeff_add, Finsupp.ext_iff, Fin.forall_fin_two]

/-- `σₙ` preserves unipotent elements, triangular or not. -/
theorem symPowerRep_isNilpotent_sub_one (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ)
    (hg : IsNilpotent ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1)) :
    IsNilpotent ((symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) - 1) :=
  isNilpotent_symPowerRep_sub_one hg n

/-- An element of trace `2` goes to a conjugate of an upper unitriangular matrix. -/
theorem symPowerRep_exists_conj (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ).trace = 2) :
    ∃ P : SpecialLinearGroup (Fin n) ℂ, P⁻¹ * symPowerRep n g * P ∈ unipotentSubgroup n :=
  exists_conj_symPowerRep_mem_unipotentSubgroup hg n

/-- The centre: `-1` goes to the scalar `(-1) ^ (n - 1)`. -/
theorem symPowerRep_neg_one (n : ℕ) :
    (symPowerRep n (-1) : Matrix (Fin n) (Fin n) ℂ) = ((-1 : ℂ) ^ (n - 1)) • 1 := by
  rw [symPowerRep_diagonal n (-1) (by simp) (by simp), smul_one_eq_diagonal]
  refine congrArg Matrix.diagonal (funext fun j => ?_)
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply,
    Matrix.one_apply_eq, ← pow_add]
  congr 1
  omega

/-- A coefficient of a power of a linear form in two variables. -/
theorem coeff_linear_pow (a b : ℂ) {N i : ℕ} (hi : i ≤ N) :
    coeff (Finsupp.single (0 : Fin 2) (N - i) + Finsupp.single 1 i)
      ((C a * X 0 + C b * X 1) ^ N) = (N.choose i : ℂ) * (a ^ (N - i) * b ^ i) := by
  have h := coeff_linearCombination_X_pow_of_fintype ![a, b]
    (Finsupp.single (0 : Fin 2) (N - i) + Finsupp.single 1 i) N
  rw [Fin.sum_univ_two, smul_eq_C_mul, smul_eq_C_mul] at h
  refine h.trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.sum_univ_two, Fin.prod_univ_two, Finsupp.multinomial_eq_of_support_subset
      (Finset.subset_univ _), Finset.univ_fin2, Nat.binomial_eq_choose Fin.zero_ne_one]
  simp [Nat.sub_add_cancel hi, Nat.choose_symm hi]

/-- It is the natural action on the symmetric power: the `(n - 1)`st power of the vector `v`, with
the coordinates `(n - 1).choose i * v₀ ^ (n - 1 - i) * v₁ ^ i`, goes to that of `g v`. -/
theorem symPowerRep_mulVec_pow (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) *ᵥ
        (fun i : Fin n => ((n - 1).choose i : ℂ) * (v 0 ^ (n - 1 - i : ℕ) * v 1 ^ (i : ℕ))) =
      fun i : Fin n => ((n - 1).choose i : ℂ) *
        (((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 0 ^ (n - 1 - i : ℕ) *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 1 ^ (i : ℕ)) := by
  funext i
  have hn : n - 1 + 1 = n := by have := i.isLt; omega
  have hlin : C (((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 0) * (X 0 : MvPolynomial (Fin 2) ℂ) +
      C (((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 1) * X 1 =
      C (v 1) * (C (g 0 1) * X 0 + C (g 1 1) * X 1) +
        C (v 0) * (C (g 0 0) * X 0 + C (g 1 0) * X 1) := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
    ring
  rw [← coeff_linear_pow _ _ (by have := i.isLt; omega), hlin, add_pow, hn, coeff_sum,
    Finset.sum_range, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symPowerRep_apply]
  have : (C (v 1) * (C (g 0 1) * X 0 + C (g 1 1) * X 1) : MvPolynomial (Fin 2) ℂ) ^ (j : ℕ) *
      (C (v 0) * (C (g 0 0) * X 0 + C (g 1 0) * X 1)) ^ (n - 1 - j : ℕ) *
        ((n - 1).choose j : MvPolynomial (Fin 2) ℂ) =
      C (((n - 1).choose j : ℂ) * (v 0 ^ (n - 1 - j : ℕ) * v 1 ^ (j : ℕ))) *
        ((C (g 0 0) * (X 0 : MvPolynomial (Fin 2) ℂ) + C (g 1 0) * X 1) ^ (n - 1 - j : ℕ) *
          (C (g 0 1) * X 0 + C (g 1 1) * X 1) ^ (j : ℕ)) := by
    simp only [map_mul, map_pow, map_natCast, mul_pow]
    ring
  rw [this, coeff_C_mul, mul_comm]

/-- A subspace that the diagonal matrices preserve has the basis vectors in the support of each of
its elements. -/
theorem single_mem_of_diagonal_mulVec_mem {n : ℕ} {W : Submodule ℂ (Fin n → ℂ)} {d : Fin n → ℂ}
    (hd : Function.Injective d) (hW : ∀ w ∈ W, Matrix.diagonal d *ᵥ w ∈ W) {w : Fin n → ℂ}
    (hw : w ∈ W) {j : Fin n} (hj : w j ≠ 0) : Pi.single j 1 ∈ W := by
  have key (S : Finset (Fin n)) : (fun i => (∏ s ∈ S, (d i - d s)) * w i) ∈ W := by
    induction S using Finset.induction_on with
    | empty => simpa using hw
    | insert a S ha ih =>
      have h := W.sub_mem (hW _ ih) (W.smul_mem (d a) ih)
      convert h using 1
      funext i
      simp only [Finset.prod_insert ha, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
      ring
  have h := W.smul_mem ((∏ s ∈ Finset.univ.erase j, (d j - d s)) * w j)⁻¹
    (key (Finset.univ.erase j))
  convert h using 1
  funext i
  by_cases hi : i = j
  · subst hi
    have h0 : (∏ s ∈ Finset.univ.erase i, (d i - d s)) * w i ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s hs =>
        sub_ne_zero.2 fun e => (Finset.mem_erase.1 hs).1 (hd e).symm) hj
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    exact (inv_mul_cancel₀ h0).symm
  · have h0 : ∏ s ∈ Finset.univ.erase j, (d i - d s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) (sub_self _)
    rw [Pi.single_eq_of_ne hi, Pi.smul_apply, h0, zero_mul, smul_zero]

/-- It is irreducible: a subspace of `ℂⁿ` that all its matrices preserve is `0` or `ℂⁿ`. -/
theorem symPowerRep_irreducible (n : ℕ) (W : Submodule ℂ (Fin n → ℂ))
    (hW : ∀ (g : SpecialLinearGroup (Fin 2) ℂ), ∀ w ∈ W,
      (symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
  have hn : 0 < n := j.pos
  let two : SpecialLinearGroup (Fin 2) ℂ := ⟨!![2, 0; 0, 2⁻¹], by simp⟩
  have hd : Function.Injective fun j : Fin n => two 0 0 ^ (n - 1 - j : ℕ) * two 1 1 ^ (j : ℕ) := by
    intro i j h
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have key (j : Fin n) : two 0 0 ^ (n - 1 - j : ℕ) * two 1 1 ^ (j : ℕ) =
        2 ^ (n - 1 : ℕ) * ((2 : ℂ)⁻¹ ^ 2) ^ (j : ℕ) := by
      change (2 : ℂ) ^ (n - 1 - j : ℕ) * 2⁻¹ ^ (j : ℕ) = _
      rw [pow_sub₀ _ h2 (by have := j.isLt; omega), ← inv_pow, pow_two, mul_pow, mul_assoc]
    simp only [key] at h
    have h3 := mul_left_cancel₀ (pow_ne_zero _ h2) h
    have h4 : (2⁻¹ ^ 2 : ℝ) ^ (i : ℕ) = (2⁻¹ ^ 2) ^ (j : ℕ) :=
      Complex.ofReal_injective (by push_cast; exact h3)
    exact Fin.ext (pow_right_injective₀ (by norm_num) (by norm_num) h4)
  have hmem {w : Fin n → ℂ} (hw : w ∈ W) {j : Fin n} (hj : w j ≠ 0) : Pi.single j 1 ∈ W :=
    single_mem_of_diagonal_mulVec_mem hd
      (fun w hw => symPowerRep_diagonal n two rfl rfl ▸ hW two w hw) hw hj
  let up : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp⟩
  let down : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 0; 1, 1], by simp⟩
  have h1 : Pi.single (⟨0, hn⟩ : Fin n) 1 ∈ W := by
    refine hmem (hW up _ (hmem hw hj)) ?_
    have e : (Finsupp.single (0 : Fin 2) (n - 1 - (0 : ℕ)) + Finsupp.single 1 (0 : ℕ) :
        Fin 2 →₀ ℕ) = Finsupp.single 0 (n - 1 - j) + Finsupp.single 0 (j : ℕ) := by
      rw [← Finsupp.single_add, Finsupp.single_zero, add_zero]
      congr 1
      have := j.isLt
      omega
    rw [mulVec_single_one, Matrix.col_apply, symPowerRep_apply]
    change coeff (Finsupp.single (0 : Fin 2) (n - 1 - (0 : ℕ)) + Finsupp.single 1 (0 : ℕ))
      ((C (1 : ℂ) * X 0 + C 0 * X 1) ^ (n - 1 - j : ℕ) * (C 1 * X 0 + C 1 * X 1) ^ (j : ℕ)) ≠ 0
    rw [e, C_1, C_0, one_mul, one_mul, zero_mul, add_zero, X_pow_eq_monomial, coeff_monomial_mul,
      one_mul, coeff_add_pow]
    simp
  have h2 (i : Fin n) : Pi.single i 1 ∈ W := by
    refine hmem (hW down _ h1) ?_
    rw [mulVec_single_one, Matrix.col_apply, symPowerRep_apply]
    change coeff (Finsupp.single (0 : Fin 2) (n - 1 - i : ℕ) + Finsupp.single 1 (i : ℕ))
      ((C (1 : ℂ) * X 0 + C 1 * X 1) ^ (n - 1 - 0 : ℕ) * (C 0 * X 0 + C 1 * X 1) ^ 0) ≠ 0
    rw [C_1, one_mul, one_mul, pow_zero, mul_one, coeff_add_pow]
    have h3 : n - 1 - (i : ℕ) + i = n - 1 := by have := i.isLt; omega
    simp [h3, (Nat.choose_pos (Nat.sub_le (n - 1) i)).ne']
  refine eq_top_iff.2 fun w _ => ?_
  rw [pi_eq_sum_univ' w]
  exact W.sum_mem fun i _ => W.smul_mem _ (h2 i)

end

end Ptolemy.SymPowerSanity
