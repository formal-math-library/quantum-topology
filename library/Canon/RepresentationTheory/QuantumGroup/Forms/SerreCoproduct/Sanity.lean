import Canon.RepresentationTheory.QuantumGroup.Forms.SerreCoproduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

namespace QBinomialFormula.Sanity

open QBinomialFormula

/-- The unit `2` of `ℚ`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

/-- The diagonal matrix `diag(1, 2)`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def xTwo : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2]

/-- The matrix unit `E₁₂`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def eOneTwo : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- `E₁₂ diag(1, 2) = 2 • (diag(1, 2) E₁₂)`: the two matrices `2`-commute.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem eOneTwo_mul_xTwo : eOneTwo * xTwo = ((two : ℚˣ) : ℚ) • (xTwo * eOneTwo) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eOneTwo, xTwo, two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `diag(1, 2)` and `E₁₂` do not commute.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem eOneTwo_mul_xTwo_ne : eOneTwo * xTwo ≠ xTwo * eOneTwo := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [eOneTwo, xTwo, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The Gaussian binomial `[2 choose 1]_2 = 1 + 2 = 3`, computed from the q-Pascal rule.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem qBinomialNat_two_two_one : qBinomialNat two 2 1 = 3 := by
  rw [qBinomialNat_succ_succ, qBinomialNat_zero_right, qBinomialNat_succ_succ,
    qBinomialNat_zero_right, qBinomialNat_eq_zero_of_lt two (by norm_num : 0 < 1)]
  simp [two]
  norm_num

/-- The q-binomial formula applied at `x = diag(1, 2)`, `y = E₁₂`, `q = 2`, `n = 2`:
`(x + y)^2 = x^2 + [2 choose 1]_2 x y + y^2 = !![1, 3; 0, 4]`. The ordinary binomial theorem
would give the off-diagonal entry `2`, the Gaussian binomial at `q⁻¹` the entry `3/2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem add_pow_two_at_two : (xTwo + eOneTwo) ^ 2 = !![1, 3; 0, 4] := by
  rw [add_pow_of_mul_eq_smul two eOneTwo_mul_xTwo 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, qBinomialNat_zero_right,
    qBinomialNat_two_two_one, one_smul, pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self]
  rw [show qBinomialNat two 2 2 = 1 by
    rw [qBinomialNat_succ_succ, qBinomialNat_succ_succ, qBinomialNat_zero_right,
      qBinomialNat_eq_zero_of_lt two (by norm_num : 0 < 1),
      qBinomialNat_eq_zero_of_lt two (by norm_num : 1 < 2)]
    simp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eOneTwo, xTwo, sq] <;> norm_num

/-- The direct product agrees: `!![1, 1; 0, 2]^2 = !![1, 3; 0, 4]`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem add_pow_two_at_two_direct : (xTwo + eOneTwo) ^ 2 = !![1, 3; 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eOneTwo, xTwo, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> norm_num

/-- The diagonal matrix `diag(1, 4)`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def xFour : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 4]

/-- `E₁₂ diag(1, 4) = 2² • (diag(1, 4) E₁₂)`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem eOneTwo_mul_xFour : eOneTwo * xFour = ((two ^ 2 : ℚˣ) : ℚ) • (xFour * eOneTwo) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eOneTwo, xFour, two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The balanced binomial `[2 choose 1]` at `v = 2` is `v + v⁻¹ = 5/2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem balancedBinomial_two_two_one : balancedBinomial two 2 1 = 5 / 2 := by
  rw [balancedBinomial, show qBinomial (two ^ 2) 2 1 = qBinomialNat (two ^ 2) 2 1 from rfl,
    qBinomialNat_succ_succ, qBinomialNat_zero_right, qBinomialNat_succ_succ,
    qBinomialNat_zero_right, qBinomialNat_eq_zero_of_lt _ (by norm_num : 0 < 1)]
  simp [two]
  norm_num

/-- The balanced q-binomial formula applied at `x = diag(1, 4)`, `y = E₁₂`, `v = 2`, `n = 2`:
`(x + y)^2 = x^2 + v [2 choose 1] x y + y^2 = !![1, 5; 0, 16]`, the middle coefficient being
`2 · 5/2 = 5 = 1 + v²`. Dropping the power `v^{i(n-i)}` would give the entry `5/2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2 and §3.1.4, pdf pp. 36–37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem add_pow_two_balanced : (xFour + eOneTwo) ^ 2 = !![1, 5; 0, 16] := by
  rw [add_pow_of_mul_eq_sq_smul two eOneTwo_mul_xFour 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one,
    balancedBinomial_two_two_one]
  have h0 : balancedBinomial two 2 0 = 1 := by
    rw [balancedBinomial, show qBinomial (two ^ 2) 2 0 = qBinomialNat (two ^ 2) 2 0 from rfl,
      qBinomialNat_zero_right]
    simp
  have h2 : balancedBinomial two 2 2 = 1 := by
    rw [balancedBinomial, show qBinomial (two ^ 2) 2 2 = qBinomialNat (two ^ 2) 2 2 from rfl,
      qBinomialNat_succ_succ, qBinomialNat_succ_succ, qBinomialNat_zero_right,
      qBinomialNat_eq_zero_of_lt _ (by norm_num : 0 < 1),
      qBinomialNat_eq_zero_of_lt _ (by norm_num : 1 < 2)]
    simp
  rw [h0, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eOneTwo, xFour, two, sq] <;> norm_num

/-- The symmetry `v ↔ v⁻¹` of the balanced binomial at `v = 2`: `[2 choose 1]` at `v = 1/2` is
`5/2` too.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem balancedBinomial_half_two_one : balancedBinomial two⁻¹ 2 1 = 5 / 2 := by
  rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, balancedBinomial_inv]
  exact balancedBinomial_two_two_one

/-- `x = E₁₂ + E₂₃`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def xA : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `x' = diag(16, 4, 1, 2)`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def kA : Matrix (Fin 4) (Fin 4) ℚ := !![16, 0, 0, 0; 0, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2]

/-- `y = E₃₄`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def xB : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- `y' = diag(1, 2, 4, 1)`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def kB : Matrix (Fin 4) (Fin 4) ℚ := !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 4, 0; 0, 0, 0, 1]

/-- `x' x = v² • (x x')` at `v = 2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem kA_mul_xA : kA * xA = ((two ^ 2 : ℚˣ) : ℚ) • (xA * kA) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kA, xA, two, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `x' y = v^{-1} • (y x')` at `v = 2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem kA_mul_xB : kA * xB = ((two ^ (-1 : ℤ) : ℚˣ) : ℚ) • (xB * kA) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kA, xB, two, Matrix.mul_apply, Fin.sum_univ_four]

/-- `y' x = v^{-1} • (x y')` at `v = 2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem kB_mul_xA : kB * xA = ((two ^ (-1 : ℤ) : ℚˣ) : ℚ) • (xA * kB) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kB, xA, two, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `x'` and `y'` commute.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem kA_mul_kB : kA * kB = kB * kA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kA, kB, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `[2 choose 0] = 1` at `v = 2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem balancedBinomial_two_two_zero : balancedBinomial two ((2 : ℕ) : ℤ) 0 = 1 := by
  rw [balancedBinomial, show qBinomial (two ^ 2) ((2 : ℕ) : ℤ) 0 =
    qBinomialNat (two ^ 2) 2 0 from rfl, qBinomialNat_zero_right]
  simp

/-- `[2 choose 2] = 1` at `v = 2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem balancedBinomial_two_two_two : balancedBinomial two ((2 : ℕ) : ℤ) 2 = 1 := by
  rw [balancedBinomial, show qBinomial (two ^ 2) ((2 : ℕ) : ℤ) 2 =
    qBinomialNat (two ^ 2) 2 2 from rfl, qBinomialNat_succ_succ, qBinomialNat_succ_succ,
    qBinomialNat_zero_right, qBinomialNat_eq_zero_of_lt _ (by norm_num : 0 < 1),
    qBinomialNat_eq_zero_of_lt _ (by norm_num : 1 < 2)]
  simp

/-- The Serre element at `v = 2`, `a = -1` written out: `X² Y - (5/2) X Y X + Y X²`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_two_neg_one (X Y : Matrix (Fin 4) (Fin 4) ℚ) :
    QuantumGroup.serreSum two (-1) X Y = X ^ 2 * Y - (5 / 2 : ℚ) • (X * Y * X) + Y * X ^ 2 := by
  have hN : (1 - (-1 : ℤ)).toNat = 2 := rfl
  have h1 : balancedBinomial two ((2 : ℕ) : ℤ) 1 = 5 / 2 := balancedBinomial_two_two_one
  simp only [QuantumGroup.serreSum, hN, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    balancedBinomial_two_two_zero, h1, balancedBinomial_two_two_two]
  simp only [pow_zero, pow_one, one_mul, mul_one, one_smul, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 from rfl, neg_one_sq, neg_mul, neg_smul, sub_eq_add_neg]

/-- The instance is not collapsed: `serreSum 2 (-1) x y = x² y - [2] x y x + y x² = E₁₄ ≠ 0`,
computed from `[2 choose 0] = [2 choose 2] = 1`, `[2 choose 1] = 5/2`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_xA_xB :
    QuantumGroup.serreSum two (-1) xA xB =
      !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [serreSum_two_neg_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xA, xB, sq]

/-- `serreSum 2 (-1) x' y' = (2 - 5/2) x'² y' = diag(-128, -16, -2, -2)` for the commuting
diagonal matrices `x'`, `y'`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_kA_kB :
    QuantumGroup.serreSum two (-1) kA kB =
      !![-128, 0, 0, 0; 0, -16, 0, 0; 0, 0, -2, 0; 0, 0, 0, -2] := by
  rw [serreSum_two_neg_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kA, kB, sq] <;> norm_num

/-- The left side of `serreSum_add` at the matrices, computed directly (without the theorem):
`serreSum 2 (-1) (x + x') (y + y') = E₁₄ + diag(-128, -16, -2, -2)`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_sum_direct :
    QuantumGroup.serreSum two (-1) (xA + kA) (xB + kB) =
      !![-128, 0, 0, 1; 0, -16, 0, 0; 0, 0, -2, 0; 0, 0, 0, -2] := by
  rw [serreSum_two_neg_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xA, kA, xB, kB, sq] <;> norm_num

/-- The quantum Serre element of a sum, applied at the matrices above:
`serreSum 2 (-1) (x + x') (y + y') = serreSum 2 (-1) x y + serreSum 2 (-1) x' y'`,
and the first summand is `E₁₄`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_add_at_matrices :
    QuantumGroup.serreSum two (-1) (xA + kA) (xB + kB) =
      !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] +
        QuantumGroup.serreSum two (-1) kA kB := by
  rw [serreSum_add two (-1) kA_mul_xA kA_mul_xB kB_mul_xA, serreSum_xA_xB]

/-- The value that `serreSum_add` predicts, `E₁₄ + serreSum 2 (-1) x' y'`, is the value computed
directly in `serreSum_sum_direct`. A reading of (52) with the ordinary binomial `2` in place of
`[2 choose 1] = 5/2`, or of the hypotheses with `v^{+1}` in place of `v^{-1}`, breaks this match
(not proved here).
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_add_prediction :
    QuantumGroup.serreSum two (-1) (xA + kA) (xB + kB) =
      !![-128, 0, 0, 1; 0, -16, 0, 0; 0, 0, -2, 0; 0, 0, 0, -2] := by
  rw [serreSum_add_at_matrices, serreSum_kA_kB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

open scoped TensorProduct in
/-- The tensor form applied at the same matrices, in `M₄(ℚ) ⊗ M₄(ℚ)`: with
`u = serreSum 2 (-1) x y = E₁₄`,
`serreSum 2 (-1) (x ⊗ 1 + x' ⊗ x) (y ⊗ 1 + y' ⊗ y) = u ⊗ 1 + x'² y' ⊗ u`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_tmul_at_matrices :
    QuantumGroup.serreSum two (-1) (xA ⊗ₜ[ℚ] (1 : Matrix (Fin 4) (Fin 4) ℚ) + kA ⊗ₜ[ℚ] xA)
        (xB ⊗ₜ[ℚ] (1 : Matrix (Fin 4) (Fin 4) ℚ) + kB ⊗ₜ[ℚ] xB) =
      !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ⊗ₜ[ℚ]
          (1 : Matrix (Fin 4) (Fin 4) ℚ) +
        (kA ^ 2 * kB) ⊗ₜ[ℚ] !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [serreSum_tmul two (-1) kA_mul_xA kA_mul_xB kB_mul_xA kA_mul_kB, serreSum_xA_xB]
  rfl

open scoped TensorProduct in
/-- The mirror form applied at the same matrices, with `f_α = x`, `l_α = x'`, `f_β = y`,
`l_β = y'` (the shape of `Δ(F_α) = F_α ⊗ K_α⁻¹ + 1 ⊗ F_α`, `l = K⁻¹`):
`serreSum 2 (-1) (x ⊗ x' + 1 ⊗ x) (y ⊗ y' + 1 ⊗ y) = u ⊗ x'² y' + 1 ⊗ u`, `u = E₁₄`.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_tmul_right_at_matrices :
    QuantumGroup.serreSum two (-1) (xA ⊗ₜ[ℚ] kA + (1 : Matrix (Fin 4) (Fin 4) ℚ) ⊗ₜ[ℚ] xA)
        (xB ⊗ₜ[ℚ] kB + (1 : Matrix (Fin 4) (Fin 4) ℚ) ⊗ₜ[ℚ] xB) =
      !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ⊗ₜ[ℚ] (kA ^ 2 * kB) +
        (1 : Matrix (Fin 4) (Fin 4) ℚ) ⊗ₜ[ℚ]
          !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [serreSum_tmul_right two (-1) kA_mul_xA kA_mul_xB kB_mul_xA kA_mul_kB, serreSum_xA_xB]
  rfl

end QBinomialFormula.Sanity
