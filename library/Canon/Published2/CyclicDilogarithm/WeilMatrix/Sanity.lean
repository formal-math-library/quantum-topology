/-
Tests for the Weil matrices of the cyclic quantum dilogarithm.
-/
import Canon.Lemmas.Links2.CyclicDilogarithm.ValueAtOne
import Canon.Published2.CyclicDilogarithm.WeilMatrix
import Canon.QuantumHyperbolic.MatrixDilogarithm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Weil matrices of the cyclic quantum dilogarithm

The scalar `ν` in closed form; the half in the exponents of `T` is a half; the inverse of `T`; the
square of `S` is the permutation matrix of `m ↦ -m`, and it is `(S T)³` up to a root of unity, so
that both matrices satisfy the relations of the generators of `SL(2, ℤ)` up to scalars.
-/

namespace Published2.WeilMatrixSanity

open CyclicDilogarithm Finset ZMod

variable {N : ℕ} [NeZero N]

/-- Link. The cyclic dilogarithm in the scalar `ν` is the function `g` of the matrix quantum
dilogarithms. -/
theorem dilogG_eq_cyclicDilog (x : ℂ) :
    QuantumHyperbolic.dilogG N x = Complex.cyclicDilog N x (stdAddChar (1 : ZMod N)) := by
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_one, mul_comm x]

/-- Value. The scalar `ν`, the entry of `T` at `(0, 0)`, is `exp (πi (N - 1) (N - 2) / (12 N))`. -/
theorem matrixT_zero_zero (N : ℕ) [NeZero N] :
    matrixT N 0 0 = Complex.exp ((Real.pi * (N - 1) * (N - 2) / (12 * N) : ℝ) * Complex.I) := by
  rw [← cyclicDilog_one_div_norm]
  simp [matrixT]

/-- Value. The entries of `T`, in terms of the one at `(0, 0)`. -/
theorem matrixT_apply (m n : ZMod N) :
    matrixT N m n =
      if m + n = 0 then matrixT N 0 0 * stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * m ^ 2) else 0 := by
  simp [matrixT]

omit [NeZero N] in
/-- Twice the half is one. -/
theorem two_mul_half (hN : Odd N) : (2 : ZMod N) * ((N / 2 + 1 : ℕ) : ZMod N) = 1 := by
  obtain ⟨p, hp⟩ := hN
  have h1 : 2 * (N / 2 + 1) = N + 1 := by omega
  have h2 : ((2 * (N / 2 + 1) : ℕ) : ZMod N) = ((N + 1 : ℕ) : ZMod N) := by rw [h1]
  push_cast at h2 ⊢
  rw [h2, ZMod.natCast_self, zero_add]

/-- Value. For `N = 5` the entry of `T` at `(1, 4)` is `exp (πi / 5) ζ ^ 3 = exp (7πi / 5)`, as `3`
is the half of `1` modulo `5`. -/
theorem matrixT_five : matrixT 5 1 4 = Complex.exp ((7 * Real.pi / 5 : ℝ) * Complex.I) := by
  have h1 : stdAddChar (((5 / 2 + 1 : ℕ) : ZMod 5) * 1 ^ 2) =
      Complex.exp (2 * Real.pi * Complex.I * 3 / 5) := by
    have := ZMod.stdAddChar_coe (N := 5) 3
    push_cast at this
    rw [← this]
    congr 1
  rw [matrixT_apply, if_pos (by decide), matrixT_zero_zero, h1, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Value. For `N = 4` the entry of `S` at `(1, 1)` is `i / 2`. -/
theorem matrixS_four : matrixS 4 1 1 = Complex.I / 2 := by
  have h1 : stdAddChar (1 * 1 : ZMod 4) = Complex.I := by
    have := ZMod.stdAddChar_coe (N := 4) 1
    push_cast at this
    rw [one_mul, this, mul_one, show 2 * Real.pi * Complex.I / 4 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have h2 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [matrixS, h1, h2]
  push_cast
  ring

/-- Property. The half in the exponents of `T` is a half: for odd `N` the square of the entry at
`(m, -m)` is `ν² ζ ^ (m²)`. -/
theorem matrixT_apply_neg_sq (hN : Odd N) (m : ZMod N) :
    matrixT N m (-m) ^ 2 = matrixT N 0 0 ^ 2 * stdAddChar (m ^ 2) := by
  rw [matrixT_apply, if_pos (add_neg_cancel m), mul_pow, pow_two (stdAddChar _),
    ← AddChar.map_add_eq_mul]
  congr 2
  linear_combination (m ^ 2) * two_mul_half hN

/-- The sum of the values of the additive character on the multiples of `a`. -/
theorem sum_stdAddChar_mul (a : ZMod N) :
    ∑ k, (stdAddChar (k * a) : ℂ) = if a = 0 then (N : ℂ) else 0 := by
  have := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)
  rw [this, ZMod.card]
  split_ifs <;> simp

/-- Property. The square of `S` is the permutation matrix of `m ↦ -m`. -/
theorem matrixS_sq_apply (m n : ZMod N) :
    (matrixS N ^ 2) m n = if m + n = 0 then 1 else 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [pow_two, Matrix.mul_apply]
  have h1 : ∀ k : ZMod N, matrixS N m k * matrixS N k n =
      ((N : ℂ)⁻¹) * stdAddChar (k * (m + n)) := fun k => by
    have h2 : (((√N)⁻¹ : ℝ) : ℂ) * (((√N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN.le]
      simp
    rw [matrixS, matrixS, mul_mul_mul_comm, h2, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum, sum_stdAddChar_mul]
  split_ifs
  · exact inv_mul_cancel₀ (by exact_mod_cast hN.ne')
  · simp

/-- Property. The fourth power of `S` is the identity. -/
theorem matrixS_pow_four : matrixS N ^ 4 = 1 := by
  ext m n
  rw [show 4 = 2 + 2 from rfl, pow_add, Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single (-m)]
  · rw [matrixS_sq_apply, matrixS_sq_apply, if_pos (add_neg_cancel m), one_mul]
    simp only [neg_add_eq_zero]
  · intro k _ hk
    rw [matrixS_sq_apply, if_neg, zero_mul]
    exact fun h => hk (eq_neg_of_add_eq_zero_right h)
  · simp

/-- The scalar `ν` is not zero. -/
theorem matrixT_ne_zero : matrixT N 0 0 ≠ 0 := by
  rw [matrixT_zero_zero]
  exact Complex.exp_ne_zero _

/-- Property. The inverse of `T` has the inverse Gaussian entries on the same antidiagonal. -/
theorem inv_matrixT_apply (m n : ZMod N) :
    (matrixT N)⁻¹ m n =
      if m + n = 0 then
        (matrixT N 0 0)⁻¹ * stdAddChar (-(((N / 2 + 1 : ℕ) : ZMod N) * m ^ 2))
      else 0 := by
  let T' : Matrix (ZMod N) (ZMod N) ℂ := fun m n =>
    if m + n = 0 then (matrixT N 0 0)⁻¹ * stdAddChar (-(((N / 2 + 1 : ℕ) : ZMod N) * m ^ 2)) else 0
  have h : matrixT N * T' = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (-a)]
    · rw [matrixT_apply, if_pos (add_neg_cancel a)]
      simp only [T', neg_add_eq_zero]
      split_ifs with hab
      · rw [mul_mul_mul_comm, mul_inv_cancel₀ matrixT_ne_zero, one_mul, ← AddChar.map_add_eq_mul]
        simp
      · simp
    · intro k _ hk
      rw [matrixT_apply, if_neg, zero_mul]
      exact fun h => hk (eq_neg_of_add_eq_zero_right h)
    · simp
  rw [Matrix.inv_eq_right_inv h]

/-- The entries of `S T`. -/
theorem matrixS_mul_matrixT_apply (a b : ZMod N) :
    (matrixS N * matrixT N) a b = ((√N)⁻¹ : ℝ) * matrixT N 0 0 *
      stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * b ^ 2 - a * b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-b)]
  · rw [matrixT_apply, if_pos (neg_add_cancel b), matrixS, sub_eq_add_neg, AddChar.map_add_eq_mul,
      neg_sq, mul_neg]
    ring
  · intro k _ hk
    rw [matrixT_apply, if_neg, mul_zero]
    exact fun h => hk (eq_neg_of_add_eq_zero_left h)
  · simp

/-- The third power of `S T` is a multiple of the square of `S`. -/
theorem matrixS_mul_matrixT_pow_three (hN : Odd N) :
    (matrixS N * matrixT N) ^ 3 = (((√N)⁻¹ : ℝ) * matrixT N 0 0 ^ 3 *
      ∑ k, (stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * k ^ 2) : ℂ)) • matrixS N ^ 2 := by
  have h := two_mul_half hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hr : (((√N)⁻¹ : ℝ) : ℂ) ^ 2 * N = 1 := by
    have : ((√N)⁻¹ : ℝ) ^ 2 * N = 1 := by
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    exact_mod_cast this
  have hsq : ∀ a c : ZMod N, ((matrixS N * matrixT N) ^ 2) a c = ((((√N)⁻¹ : ℝ) : ℂ) ^ 2 *
      matrixT N 0 0 ^ 2 * ∑ k, (stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * k ^ 2) : ℂ)) *
        stdAddChar (-(((N / 2 + 1 : ℕ) : ZMod N) * a ^ 2) - a * c) := fun a c => by
    rw [pow_two, Matrix.mul_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum,
      ← Equiv.sum_comp (Equiv.addRight (a + c))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [matrixS_mul_matrixT_apply, matrixS_mul_matrixT_apply, ← AddChar.map_add_eq_mul]
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← pow_two, mul_pow]
    congr 2
    simp only [Equiv.coe_addRight]
    linear_combination (b * (a + c) + a ^ 2 + c ^ 2 + a * c) * h
  ext a d
  rw [pow_succ, Matrix.mul_apply, Matrix.smul_apply, matrixS_sq_apply, smul_eq_mul]
  have h3 : ∀ c : ZMod N, ((matrixS N * matrixT N) ^ 2) a c * (matrixS N * matrixT N) c d =
      ((((√N)⁻¹ : ℝ) : ℂ) ^ 3 * matrixT N 0 0 ^ 3 *
        (∑ k, (stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * k ^ 2) : ℂ)) *
        stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * (d ^ 2 - a ^ 2))) *
          stdAddChar (c * (-(a + d))) := fun c => by
    rw [hsq, matrixS_mul_matrixT_apply, mul_mul_mul_comm, ← AddChar.map_add_eq_mul, mul_assoc _
      (stdAddChar _ : ℂ) (stdAddChar _), ← AddChar.map_add_eq_mul]
    congr 1
    · ring
    · congr 1
      ring
  rw [Finset.sum_congr rfl fun c _ => h3 c, ← Finset.mul_sum, sum_stdAddChar_mul]
  simp only [neg_eq_zero]
  split_ifs with had
  · have : d ^ 2 - a ^ 2 = 0 := by linear_combination (d - a) * had
    rw [this, mul_zero, AddChar.map_zero_eq_one]
    linear_combination ((((√N)⁻¹ : ℝ) : ℂ) * matrixT N 0 0 ^ 3 *
      ∑ k, (stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * k ^ 2) : ℂ)) * hr
  · simp

/-- The determinant of `T` is a root of unity. -/
theorem isOfFinOrder_det_matrixT (N : ℕ) [NeZero N] : IsOfFinOrder (matrixT N).det := by
  have hν : matrixT N 0 0 ^ (24 * N) = 1 := by
    rw [matrixT_zero_zero, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨(N - 1) * (N - 2), ?_⟩
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    push_cast
    field_simp
    ring
  have hsq : matrixT N ^ 2 = Matrix.diagonal fun m => matrixT N m (-m) * matrixT N (-m) m := by
    ext m n
    rw [pow_two, Matrix.mul_apply, Finset.sum_eq_single (-m), Matrix.diagonal_apply]
    · split_ifs with h
      · rw [h]
      · rw [matrixT_apply (-m), if_neg, mul_zero]
        exact fun h' => h (neg_add_eq_zero.1 h')
    · intro k _ hk
      rw [matrixT_apply, if_neg, zero_mul]
      exact fun h => hk (eq_neg_of_add_eq_zero_right h)
    · simp
  have h1 : matrixT N ^ (24 * N) = 1 := by
    rw [show 24 * N = 2 * (12 * N) by ring, pow_mul, hsq, Matrix.diagonal_pow,
      ← Matrix.diagonal_one]
    congr 1
    ext m
    rw [Pi.pow_apply, matrixT_apply, matrixT_apply (-m), if_pos (add_neg_cancel m),
      if_pos (neg_add_cancel m), mul_mul_mul_comm, ← pow_two, ← AddChar.map_add_eq_mul, mul_pow,
      ← pow_mul, show 2 * (12 * N) = 24 * N by ring, hν, one_mul, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul]
    simp
  rw [isOfFinOrder_iff_pow_eq_one]
  exact ⟨24 * N, by have := NeZero.pos N; omega, by rw [← Matrix.det_pow, h1, Matrix.det_one]⟩

/-- Property. For odd `N` the matrices satisfy the relation `(S T)³ = S²` of the generators of
`SL(2, ℤ)` up to a root of unity. -/
theorem exists_matrixS_mul_matrixT_pow_three (hN : Odd N) :
    ∃ c : ℂ, IsOfFinOrder c ∧ (matrixS N * matrixT N) ^ 3 = c • matrixS N ^ 2 := by
  refine ⟨_, ?_, matrixS_mul_matrixT_pow_three hN⟩
  generalize hc : (((√N)⁻¹ : ℝ) : ℂ) * matrixT N 0 0 ^ 3 *
      ∑ k, (stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * k ^ 2) : ℂ) = c
  have h1 := congrArg Matrix.det (matrixS_mul_matrixT_pow_three hN)
  rw [hc, Matrix.det_smul, Matrix.det_pow, Matrix.det_mul, Matrix.det_pow, ZMod.card] at h1
  have hS : (matrixS N).det ^ 4 = 1 := by rw [← Matrix.det_pow, matrixS_pow_four, Matrix.det_one]
  have hS0 : (matrixS N).det ≠ 0 := fun h => by simp [h] at hS
  have h2 : c ^ N = (matrixS N).det * (matrixT N).det ^ 3 := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hS0) ?_
    rw [← h1]
    ring
  refine IsOfFinOrder.of_pow (n := N) ?_ (NeZero.ne N)
  rw [h2]
  exact (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, hS⟩).mul (isOfFinOrder_det_matrixT N).pow

end Published2.WeilMatrixSanity
