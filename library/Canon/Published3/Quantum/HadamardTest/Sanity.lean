/-
Tests for the Hadamard test.
-/
import Canon.Published3.Quantum.HadamardTest

/-!
# Tests for `Published3.hadamardTest`

* The circuit is unitary when the matrix is.
* The measurement of the qubit has the expectation `Re ⟨α, Q α⟩`.
* For `Q = 1` nothing happens, and for `Q = -1` the qubit is flipped.
-/

namespace Published3

namespace HadamardTestSanity

open Matrix Kronecker QuantumComputing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The circuit as a sum of two tensor products. -/
theorem hadamardTest_eq (Q : Matrix ι ι ℂ) : hadamardTest Q =
    !![1 / 2, 1 / 2; 1 / 2, 1 / 2] ⊗ₖ 1 + !![1 / 2, -1 / 2; -1 / 2, 1 / 2] ⊗ₖ Q := by
  have hr : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH : (unitaryReindex (Equiv.funUnique (Fin 1) (Fin 2)) hadamard).1 =
      !![((√2 : ℝ) : ℂ)⁻¹, ((√2 : ℝ) : ℂ)⁻¹; ((√2 : ℝ) : ℂ)⁻¹, -((√2 : ℝ) : ℂ)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitaryReindex, hadamard]
  rw [hadamardTest]
  simp only [hH, mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one]
  congr 2 <;> simp only [mul_fin_two] <;> congr! 3 <;> simp [hr, neg_div]

/-- The circuit of a unitary matrix is unitary. -/
theorem hadamardTest_mem_unitaryGroup (Q : Matrix ι ι ℂ) (hQ : Q ∈ unitaryGroup ι ℂ) :
    hadamardTest Q ∈ unitaryGroup (Fin 2 × ι) ℂ := by
  have h1 : (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 : (!![1 / 2, -1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      !![1 / 2, -1 / 2; -1 / 2, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hQ ⊢
  rw [hadamardTest_eq, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, h1, h2,
    conjTranspose_one]
  have h3 : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one, hQ, mul_fin_two]
  norm_num [h3, ← add_kronecker]
  rw [← one_kronecker_one, one_fin_two]

/-- **The outcome of the test**: when the qubit starts as `0` and is measured afterwards, the
outcome `1` for `|0⟩` and `-1` for `|1⟩` has the expectation `Re ⟨α, Q α⟩`. -/
theorem expectation_hadamardTest (Q : Matrix ι ι ℂ) (α : ι → ℂ) :
    ∑ i, ‖(hadamardTest Q *ᵥ fun x => if x.1 = 0 then α x.2 else 0) (0, i)‖ ^ 2 -
      ∑ i, ‖(hadamardTest Q *ᵥ fun x => if x.1 = 0 then α x.2 else 0) (1, i)‖ ^ 2 =
        (star α ⬝ᵥ Q *ᵥ α).re := by
  have key (a : Fin 2) (i : ι) :
      (hadamardTest Q *ᵥ fun x => if x.1 = 0 then α x.2 else 0) (a, i) =
        (α i + (if a = 0 then 1 else -1) * (Q *ᵥ α) i) / 2 := by
    rw [hadamardTest_eq]
    fin_cases a <;> simp [mulVec, dotProduct, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib,
      one_apply, mul_assoc, ← Finset.mul_sum] <;> ring
  simp only [key]
  rw [← Finset.sum_sub_distrib, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (Q *ᵥ α) i = z
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [if_true, if_neg one_ne_zero, one_mul, neg_mul, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Pi.star_apply, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- For the identity nothing happens. -/
theorem hadamardTest_one : hadamardTest (1 : Matrix ι ι ℂ) = 1 := by
  rw [hadamardTest_eq, ← add_kronecker, ← one_kronecker_one, one_fin_two]
  norm_num

/-- For the sign `-1` the qubit is flipped: the test tells `1` from `-1` with certainty. -/
theorem hadamardTest_neg_one :
    hadamardTest (-1 : Matrix ι ι ℂ) = !![0, 1; 1, 0] ⊗ₖ 1 := by
  rw [hadamardTest_eq, ← neg_one_smul ℂ (1 : Matrix ι ι ℂ), kronecker_smul, ← smul_kronecker,
    ← add_kronecker]
  norm_num

end HadamardTestSanity

end Published3
