/-
Tests for the gates on qudits.
-/
import Canon.Published3.Quantum.QuditGate
import Canon.Quantum.Pauli
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Matrix.Reflection
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

namespace Published3.Quantum.QuditGateSanity

variable {d : ℕ}

/-! ### One qudit -/

/-- The shift matrix of dimension three. -/
theorem shiftMatrix_three :
    ∀ p : ZMod 3 × ZMod 3, shiftMatrix 3 ℤ p.1 p.2 =
      (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ) p.1 p.2 := by
  decide

/-- The clock matrix of dimension three for the third root of unity `2` modulo seven. -/
theorem clockMatrix_three :
    ∀ p : ZMod 3 × ZMod 3, clockMatrix (AddChar.zmodChar 3 (show (2 : ZMod 7) ^ 3 = 1 by decide))
      p.1 p.2 = (!![1, 0, 0; 0, 2, 0; 0, 0, 4] : Matrix (Fin 3) (Fin 3) (ZMod 7)) p.1 p.2 := by
  decide

/-- For the standard character the clock matrix multiplies `|j⟩` by `e^(2πij/d)`. -/
theorem clock_stdAddChar [NeZero d] (j : ℤ) :
    clockMatrix (ZMod.stdAddChar (N := d)) j j = Complex.exp (2 * Real.pi * Complex.I * j / d) := by
  rw [clockMatrix, Matrix.diagonal_apply_eq, ZMod.stdAddChar_coe]

/-- For the standard character the entries of the generalised Hadamard gate are
`e^(2πijk/d) / √d`. -/
theorem hadamard_stdAddChar [NeZero d] (j k : ℤ) :
    quditHadamard (ZMod.stdAddChar (N := d)) j k =
      Complex.exp (2 * Real.pi * Complex.I * (j * k) / d) / (√(d : ℝ) : ℂ) := by
  rw [quditHadamard, Matrix.of_apply, ← Int.cast_mul, ZMod.stdAddChar_coe, Int.cast_mul]

/-- The clock and shift matrices commute up to the root of unity: `Z X = ω X Z`. -/
theorem clock_mul_shift {R : Type*} [CommRing R] [NeZero d] (ψ : AddChar (ZMod d) R) :
    clockMatrix ψ * shiftMatrix d R = ψ 1 • (shiftMatrix d R * clockMatrix ψ) := by
  ext i j
  simp only [clockMatrix, shiftMatrix, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, AddChar.map_add_eq_mul]
    ring
  · simp

/-- The generalised Hadamard gate exchanges the two: `H X = Z H`. -/
theorem hadamard_mul_shift [NeZero d] (ψ : AddChar (ZMod d) ℂ) :
    quditHadamard ψ * shiftMatrix d ℂ = clockMatrix ψ * quditHadamard ψ := by
  ext i j
  rw [clockMatrix, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [shiftMatrix, quditHadamard, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_add, mul_one, AddChar.map_add_eq_mul]
  ring

/-- The entry of the generalised Hadamard gate between the first basis state and itself is `1 / 2`
in dimension four. -/
theorem hadamard_four : quditHadamard (1 : AddChar (ZMod 4) ℂ) 0 0 = 1 / 2 := by
  have h : √((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self zero_le_two]
  rw [quditHadamard, Matrix.of_apply, h]
  simp

/-- The generalised Hadamard gate of a primitive character is unitary. -/
theorem hadamard_unitary [NeZero d] {ψ : AddChar (ZMod d) ℂ} (hψ : ψ.IsPrimitive) :
    quditHadamard ψ * (quditHadamard ψ).conjTranspose = 1 := by
  have hd : (√(d : ℝ) : ℂ) * (√(d : ℝ) : ℂ) = d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  ext i k
  have h (j : ZMod d) : quditHadamard ψ i j * (quditHadamard ψ).conjTranspose j k =
      ψ (j * (i - k)) / d := by
    rw [Matrix.conjTranspose_apply, quditHadamard, Matrix.of_apply, Matrix.of_apply, star_div₀,
      Complex.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, div_mul_div_comm, hd,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_div,
    AddChar.sum_mulShift _ hψ, ZMod.card, Matrix.one_apply]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  by_cases hik : i = k
  · simp [hik, hd']
  · simp [hik, sub_eq_zero]

/-! ### Registers -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A register of one qudit has the gates on one qudit only. -/
theorem gate_of_one_qudit : ∀ g : HZXSumGate (Fin 1),
    g = .hadamard 0 ∨ g = .clock 0 ∨ g = .shift 0 := by
  intro g
  cases g with
  | sum i j h => exact (h (Subsingleton.elim i j)).elim
  | _ i => simp [Subsingleton.elim i 0]

/-- The gate `X` on the first of two qutrits does not change the second one. -/
theorem shift_qutrits :
    (HZXSumGate.shift (0 : Fin 2)).matrix (1 : AddChar (ZMod 3) ℂ) ![1, 1] ![0, 0] = 0 := by
  rw [HZXSumGate.matrix, onQudit, Matrix.of_apply, if_neg (by decide)]

/-- The gate `SUM` sends the basis state `|1, 1⟩` of two qutrits to `|1, 2⟩`. -/
theorem sum_qutrits :
    (HZXSumGate.sum (0 : Fin 2) 1 (by decide)).matrix (1 : AddChar (ZMod 3) ℂ) ![1, 2] ![1, 1] =
      1 := by
  rw [HZXSumGate.matrix, Matrix.of_apply, if_pos (by decide)]

/-- For the standard character the gate `H` on the qudit `e` of a register has the entry
`e^(2πijk/d) / √d` between the values `j` and `k` of this qudit. -/
theorem hadamard_matrix_stdAddChar [NeZero d] (e : ι) (x : ι → ZMod d) (j k : ℤ) :
    (HZXSumGate.hadamard e).matrix (ZMod.stdAddChar (N := d)) (Function.update x e j)
        (Function.update x e k) =
      Complex.exp (2 * Real.pi * Complex.I * (j * k) / d) / (√(d : ℝ) : ℂ) := by
  rw [HZXSumGate.matrix, onQudit, Matrix.of_apply, if_pos fun i hi => by simp [hi],
    Function.update_self, Function.update_self, hadamard_stdAddChar]

/-- For the standard character the gate `Z` on the qudit `e` of a register multiplies a basis state
in which this qudit has the value `j` by `e^(2πij/d)`. -/
theorem clock_matrix_stdAddChar [NeZero d] (e : ι) (x y : ι → ZMod d) {j : ℤ} (hj : x e = j) :
    (HZXSumGate.clock e).matrix (ZMod.stdAddChar (N := d)) y x =
      if y = x then Complex.exp (2 * Real.pi * Complex.I * j / d) else 0 := by
  have h : y = x ↔ (∀ i, i ≠ e → y i = x i) ∧ y e = x e := by
    refine ⟨fun h => by simp [h], fun h => funext fun i => ?_⟩
    by_cases hi : i = e
    · exact hi ▸ h.2
    · exact h.1 i hi
  simp only [HZXSumGate.matrix, onQudit, Matrix.of_apply, h, ite_and]
  by_cases h' : y e = x e
  · rw [h', hj, clock_stdAddChar, if_pos rfl]
  · rw [clockMatrix, Matrix.diagonal_apply_ne _ h', if_neg h', ite_self]

/-- The generalised gate `X` adds one to the value of its qudit. -/
theorem shift_matrix_apply (ψ : AddChar (ZMod d) ℂ) (e : ι) (y x : ι → ZMod d) :
    (HZXSumGate.shift e).matrix ψ y x = if y = Function.update x e (x e + 1) then 1 else 0 := by
  have h : y = Function.update x e (x e + 1) ↔ (∀ j, j ≠ e → y j = x j) ∧ y e = x e + 1 := by
    rw [Function.eq_update_iff, and_comm]
  simp only [HZXSumGate.matrix, onQudit, shiftMatrix, Matrix.of_apply, h, ite_and]

/-- For qubits the generalised gate `X` is the Pauli operator `σˣ`. -/
theorem shift_qubits (ψ : AddChar (ZMod 2) ℂ) (e : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) ((HZXSumGate.shift e).matrix ψ) = _root_.Quantum.pauliX e := by
  rw [_root_.Quantum.pauliX]
  congr 1
  ext x y
  have h : Function.update y e (y e + 1) = y + Pi.single e 1 := by
    funext j
    by_cases hj : j = e
    · subst hj; simp
    · simp [hj]
  rw [shift_matrix_apply, h, Matrix.of_apply]

/-- For qubits, and the character with the value `-1` at `1`, the generalised gate `Z` is the Pauli
operator `σᶻ`. -/
theorem clock_qubits {ψ : AddChar (ZMod 2) ℂ} (hψ : ψ 1 = -1) (e : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) ((HZXSumGate.clock e).matrix ψ) = _root_.Quantum.pauliZ e := by
  rw [_root_.Quantum.pauliZ]
  congr 1
  ext x y
  have h : x = y ↔ (∀ j, j ≠ e → x j = y j) ∧ x e = y e := by
    refine ⟨fun h => by simp [h], fun h => funext fun j => ?_⟩
    by_cases hj : j = e
    · exact hj ▸ h.2
    · exact h.1 j hj
  have h' : ∀ a : ZMod 2, ψ a = if a = 0 then 1 else -1 := by
    intro a
    obtain rfl | rfl : a = 0 ∨ a = 1 := by decide +revert
    · simp
    · simp [hψ]
  simp only [HZXSumGate.matrix, onQudit, clockMatrix, Matrix.of_apply, Matrix.diagonal_apply, h', h,
    ite_and]

/-- The gate `SUM` carries the gate `X` on its first qudit to the gates `X` on both. -/
theorem sum_mul_shift [NeZero d] (ψ : AddChar (ZMod d) ℂ) {i j : ι} (h : i ≠ j) :
    (HZXSumGate.sum i j h).matrix ψ * (HZXSumGate.shift i).matrix ψ =
      (HZXSumGate.shift i).matrix ψ *
        ((HZXSumGate.shift j).matrix ψ * (HZXSumGate.sum i j h).matrix ψ) := by
  have hs (y x : ι → ZMod d) : (HZXSumGate.sum i j h).matrix ψ y x =
      if y = Function.update x j (x i + x j) then 1 else 0 := rfl
  ext y x
  simp only [Matrix.mul_apply, shift_matrix_apply, hs, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 2
  funext k
  by_cases hi : k = i
  · subst hi; simp [h]
  · by_cases hj : k = j
    · subst hj; simp [h, h.symm]; ring
    · simp [hi, hj]

end Published3.Quantum.QuditGateSanity
