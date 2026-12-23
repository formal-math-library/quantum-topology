import Canon.Lemmas.Quantum.ProductOperator
import Canon.Published.Quantum.HadamardOn

/-!
# Tests for Hadamard gates on some of the qubits of a register

The tests compute the operator on the basis states, show that it is unitary and an involution, and
that it exchanges the Pauli operators `σˣ` and `σᶻ` on the chosen qubits and on no others.
-/

namespace Published.Quantum.HadamardOnTests

open _root_.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix that the operator applies to a chosen qubit. -/
noncomputable def bitMatrix : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (QuantumComputing.hadamard : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ).submatrix
    (fun b _ => b) fun b _ => b

/-- This matrix is `(σˣ + σᶻ) / √2`. -/
theorem bitMatrix_eq : bitMatrix = ((√2)⁻¹ : ℝ) • (sigmaX + sigmaZ) := by
  ext b c
  fin_cases b <;> fin_cases c
  · show (((√2)⁻¹ : ℝ) : ℂ) = ((√2)⁻¹ : ℝ) • ((0 : ℂ) + 1)
    simp
  · show (((√2)⁻¹ : ℝ) : ℂ) = ((√2)⁻¹ : ℝ) • ((1 : ℂ) + 0)
    simp
  · show (((√2)⁻¹ : ℝ) : ℂ) = ((√2)⁻¹ : ℝ) • ((1 : ℂ) + 0)
    simp
  · show -(((√2)⁻¹ : ℝ) : ℂ) = ((√2)⁻¹ : ℝ) • ((0 : ℂ) + -1)
    simp

/-- A sum over the two bits. -/
theorem sum_bit (f : ZMod 2 → ℂ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-- The matrix is its own inverse. -/
theorem bitMatrix_mul_self : bitMatrix * bitMatrix = 1 := by
  have h : (sigmaX + sigmaZ) * (sigmaX + sigmaZ) = (2 : ℝ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    ext b c
    rw [Matrix.mul_apply, sum_bit]
    rcases bit_eq_zero_or_one b with rfl | rfl <;> rcases bit_eq_zero_or_one c with rfl | rfl <;>
      simp +decide [sigmaX_apply, sigmaZ_apply, one_add_one_eq_two]
  rw [bitMatrix_eq, smul_mul_smul_comm, h, smul_smul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The matrix is Hermitian. -/
theorem star_bitMatrix : star bitMatrix = bitMatrix := by
  rw [bitMatrix_eq, star_smul, star_trivial]
  congr 1
  ext b c
  rw [Matrix.star_apply]
  rcases bit_eq_zero_or_one b with rfl | rfl <;> rcases bit_eq_zero_or_one c with rfl | rfl <;>
    simp +decide [sigmaX_apply, sigmaZ_apply]

/-- The matrix exchanges `σˣ` and `σᶻ`. -/
theorem bitMatrix_mul_sigmaX : bitMatrix * sigmaX = sigmaZ * bitMatrix := by
  rw [bitMatrix_eq, smul_mul_assoc, mul_smul_comm]
  congr 1
  ext b c
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_bit, sum_bit]
  rcases bit_eq_zero_or_one b with rfl | rfl <;> rcases bit_eq_zero_or_one c with rfl | rfl <;>
    simp +decide [sigmaX_apply, sigmaZ_apply]

/-- The operator is the product operator of this matrix on the chosen qubits. -/
theorem hadamardOn_eq (S : Finset ι) :
    hadamardOn S = tensorOp fun i => if i ∈ S then bitMatrix else 1 := rfl

/-- **The bitwise Hadamard operation.** On all the qubits the basis state `|y⟩` goes to the
superposition of all basis states `|x⟩` with the amplitudes `(-1) ^ (x · y) / √(2ⁿ)`. -/
theorem hadamardOn_univ_single (x y : ι → ZMod 2) :
    hadamardOn Finset.univ (EuclideanSpace.single y 1) x =
      ((√2)⁻¹ : ℝ) ^ Fintype.card ι * (-1) ^ ∑ i, (x i).val * (y i).val := by
  have h : ∀ b c : ZMod 2, bitMatrix b c = ((√2)⁻¹ : ℝ) * (-1) ^ (b.val * c.val) := by
    intro b c
    rw [bitMatrix_eq]
    rcases bit_eq_zero_or_one b with rfl | rfl <;> rcases bit_eq_zero_or_one c with rfl | rfl <;>
      simp +decide [sigmaX_apply, sigmaZ_apply]
  have h1 : hadamardOn Finset.univ (EuclideanSpace.single y 1) x = ∏ i, bitMatrix (x i) (y i) := by
    rw [hadamardOn_eq, tensorOp, toEuclideanCLM_single_apply]
    simp
  rw [h1, Finset.prod_congr rfl fun i _ => h (x i) (y i), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum]

/-- The operator on no qubits is the identity. -/
theorem hadamardOn_empty : hadamardOn (∅ : Finset ι) = 1 := tensorOp_one

/-- The operators on disjoint sets of qubits multiply to the operator on the union. -/
theorem hadamardOn_union {S T : Finset ι} (h : Disjoint S T) :
    hadamardOn (S ∪ T) = hadamardOn S * hadamardOn T := by
  rw [hadamardOn_eq, hadamardOn_eq, hadamardOn_eq, tensorOp_mul]
  congr 1
  funext i
  by_cases hS : i ∈ S
  · simp [hS, Finset.disjoint_left.1 h hS]
  · simp [hS]

/-- The operator is an involution. -/
theorem hadamardOn_mul_self (S : Finset ι) : hadamardOn S * hadamardOn S = 1 := by
  rw [hadamardOn_eq, tensorOp_mul, ← tensorOp_one]
  congr 1
  funext i
  by_cases hS : i ∈ S
  · simpa only [hS, if_true] using bitMatrix_mul_self
  · simp [hS]

/-- The operator is unitary. -/
theorem hadamardOn_mem_unitary (S : Finset ι) :
    hadamardOn S ∈ unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := by
  have h : star (hadamardOn S) = hadamardOn S := by
    rw [hadamardOn_eq, star_tensorOp]
    congr 1
    funext i
    by_cases hS : i ∈ S
    · simpa only [hS, if_true] using star_bitMatrix
    · simp [hS]
  rw [Unitary.mem_iff, h]
  exact ⟨hadamardOn_mul_self S, hadamardOn_mul_self S⟩

/-- On one qubit the operator is `(σˣ + σᶻ) / √2`. -/
theorem hadamardOn_singleton (e : ι) :
    hadamardOn {e} = ((√2)⁻¹ : ℝ) • (pauliX e + pauliZ e) := by
  have h : hadamardOn {e} = siteOp e bitMatrix := by
    rw [hadamardOn_eq, siteOp]
    congr 1
    funext i
    by_cases hi : i = e
    · subst hi
      simp
    · simp [hi]
  rw [h, pauliX_eq_siteOp, pauliZ_eq_siteOp]
  refine ext_single fun x => PiLp.ext fun y => ?_
  simp only [siteOp, tensorOp_eq_toEuclideanCLM, _root_.smul_apply,
    _root_.add_apply, PiLp.smul_apply, PiLp.add_apply, toEuclideanCLM_single_apply,
    tensorMatrix_update_one_apply, bitMatrix_eq, Matrix.smul_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- On a chosen qubit the operator turns `σˣ` into `σᶻ`. -/
theorem hadamardOn_mul_pauliX {S : Finset ι} {e : ι} (he : e ∈ S) :
    hadamardOn S * pauliX e = pauliZ e * hadamardOn S := by
  rw [pauliX_eq_siteOp, pauliZ_eq_siteOp, hadamardOn_eq, siteOp, siteOp, tensorOp_mul, tensorOp_mul]
  congr 1
  funext i
  by_cases hi : i = e
  · subst hi
    simpa only [he, if_true, Function.update_self] using bitMatrix_mul_sigmaX
  · simp [hi]

/-- On the other qubits the operator leaves `σˣ` alone. -/
theorem hadamardOn_mul_pauliX_of_notMem {S : Finset ι} {e : ι} (he : e ∉ S) :
    hadamardOn S * pauliX e = pauliX e * hadamardOn S := by
  rw [pauliX_eq_siteOp, hadamardOn_eq, siteOp, tensorOp_mul, tensorOp_mul]
  congr 1
  funext i
  by_cases hi : i = e
  · subst hi
    simp [he]
  · simp [hi]

end Published.Quantum.HadamardOnTests
