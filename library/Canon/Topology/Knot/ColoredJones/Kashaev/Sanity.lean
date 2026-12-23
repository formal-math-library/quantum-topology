import Canon.Topology.Knot.ColoredJones.Kashaev
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.JacobiSum.Basic

noncomputable section

open TensorProduct ColoredJones

open scoped Kronecker

namespace ColoredJones.Kashaev.Sanity

lemma halfRoot_pow_self (N : ℕ) (hN : 1 ≤ N) : (halfRoot N : ℂ) ^ N = -1 := by
  rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
    ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [mul_div_assoc', div_eq_iff h]
  ring

lemma halfRoot_one : (halfRoot 1 : ℂ) = -1 := by
  simp [halfRoot, AkutsuDeguchiOhtsuki.sPow, Complex.exp_pi_mul_I]

lemma matrixW_det_ne_zero (N : ℕ) (hN : 1 ≤ N) : (matrixW N).det ≠ 0 := by
  rw [matrixW, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have key : ∀ k : ℕ, (halfRoot N : ℂ) ^ (2 * k) =
      Complex.exp (k * (2 * Real.pi * Complex.I / N)) := by
    intro k
    rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [key] at hij
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h2 : (((i : ℕ) : ℤ) : ℂ) = (((j : ℕ) : ℤ) + n * N : ℤ) := by
    apply mul_left_cancel₀ hpi
    push_cast
    have hNi : (N : ℂ) * (N : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hN0
    linear_combination (N : ℂ) * hn -
      (2 * (Real.pi : ℂ) * Complex.I * (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ))) * hNi
  have h3 : ((i : ℕ) : ℤ) = (j : ℕ) + n * N := by exact_mod_cast h2
  have hi := i.isLt
  have hj := j.isLt
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst hn0
  exact Fin.ext (by omega)

lemma matrixW_transpose (N : ℕ) : (matrixW N).transpose = matrixW N := by
  ext i j
  simp only [Matrix.transpose_apply, matrixW, Matrix.vandermonde_apply, ← pow_mul]
  ring_nf

lemma matrixW_mul_kashaevEnhancementMatrix (N : ℕ) :
    matrixW N * kashaevEnhancementMatrix N =
      Matrix.diagonal (fun i : Fin N => (halfRoot N : ℂ) ^ (2 * (i : ℤ) - N + 1)) *
        matrixW N := by
  ext x y
  have hN : 1 ≤ N := by have := y.isLt; omega
  have hs := halfRoot_pow_self N hN
  have hs0 : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  set s : ℂ := (halfRoot N : ℂ) with hsdef
  have hm : ((y : ℕ) + 1) % N < N := Nat.mod_lt _ (by omega)
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨((y : ℕ) + 1) % N, hm⟩]
  · rw [Matrix.diagonal_mul]
    simp only [matrixW, Matrix.vandermonde_apply, kashaevEnhancementMatrix, Matrix.of_apply,
      if_true]
    have hz : s ^ ((2 * (x : ℤ)) - N + 1) = s ^ (2 * (x : ℕ) + 1) * (s ^ N)⁻¹ := by
      rw [show (2 * (x : ℤ)) - N + 1 = ((2 * (x : ℕ) + 1 : ℕ) : ℤ) - (N : ℤ) by push_cast; ring,
        zpow_sub₀ hs0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [hz, hs]
    rcases Nat.lt_or_ge ((y : ℕ) + 1) N with h | h
    · rw [Nat.mod_eq_of_lt h]
      ring
    · have hy : N = (y : ℕ) + 1 := by have := y.isLt; omega
      rw [show ((y : ℕ) + 1) % N = 0 by rw [show (y : ℕ) + 1 = N from hy.symm, Nat.mod_self],
        ← hsdef]
      have hs' : s ^ ((y : ℕ) + 1) = -1 := hy ▸ hs
      have h2 : (s ^ (2 * (x : ℕ))) ^ (y : ℕ) * s ^ (2 * (x : ℕ)) = 1 := by
        rw [← pow_succ, ← pow_mul, mul_comm (2 * (x : ℕ)), pow_mul, hs',
          Even.neg_one_pow ⟨x, two_mul _⟩]
      linear_combination s * h2
  · intro j _ hj
    simp only [kashaevEnhancementMatrix, Matrix.of_apply]
    rw [if_neg fun h => hj (Fin.ext h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- At `N = 3`, `μ_K³ = (-s)³ · 1 = 1` (`s³ = -1`): `μ_K` is `-s` times a cyclic shift.
Catches the shift read in `ℕ` rather than modulo `N` (then `μ_K` is nilpotent and `μ_K³ = 0`) and
the scalar `+s` (then `μ_K³ = s³ = -1`).
Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_three_pow : kashaevEnhancementMatrix 3 ^ 3 = 1 := by
  have hs := halfRoot_pow_self 3 (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, kashaevEnhancementMatrix] <;>
    linear_combination -hs

/-- At `N = 3`, `(μ_K)^1_0 = -s` and `(μ_K)^0_1 = 0`: the upper (row) index is the lower
(column) index plus one, `μ_K e_j = -s e_{j+1}`. Catches the transposed shift
`(μ_K)^i_j = -s δ_{i+1,j}` (which at `N = 3` fails Lemma 4.7 with this library's `R_K`).
Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_three_orientation :
    kashaevEnhancementMatrix 3 1 0 = -(halfRoot 3 : ℂ) ∧ kashaevEnhancementMatrix 3 0 1 = 0 := by
  constructor <;> simp [kashaevEnhancementMatrix]

/-- Characterisation: `tr μ_K = 0` for every `N ≥ 2` (the shift has no fixed index), so the closed
invariant `T_{S_K}` vanishes. Catches a diagonal enhancement (`-s · id`, or `μ_J`) in place of the
shift. Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_trace (N : ℕ) (hN : 2 ≤ N) :
    (kashaevEnhancementMatrix N).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, kashaevEnhancementMatrix, Matrix.of_apply]
  refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
  have hi := i.isLt
  rcases Nat.lt_or_ge ((i : ℕ) + 1) N with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h; omega
  · rw [show (i : ℕ) + 1 = N by omega, Nat.mod_self] at h; omega

/-- Degenerate (`N = 1`): `μ_K` is the `1 × 1` matrix `(-s) = (1)`, since `s = exp(π√-1) = -1`.
Catches the scalar `+s` (then `μ_K = (-1)`) and the shift read in `ℕ` (then `(μ_K)^0_0 = 0`, as
`0 ≠ 0 + 1`). Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_one : kashaevEnhancementMatrix 1 = !![1] := by
  ext i j
  fin_cases i; fin_cases j
  simp [kashaevEnhancementMatrix, halfRoot_one]

/-- Dictionary (Lemma 4.6 in this library's product): `μ_K = W⁻¹ D⁻¹ μ_J D W` for every `N`, with
`W = matrixW N`, `D = matrixD N` and `μ_J = diag(s^{2i-N+1})`. The source prints
`W D μ_J D⁻¹ W⁻¹ = μ_K` with its products contracting the upper index of the left factor with the
lower index of the right, `(AB)^i_j = Σ_a A^a_j B^i_a`; read with row = upper index, as here, the
printed product is transcribed in reverse. At `N = 0` both sides
are the empty matrix. Catches the transposed shift (it is `W D μ_J D⁻¹ W⁻¹`, see
`kashaevEnhancementMatrix_transpose_eq`) and the scalar `+s`.
Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_eq_conj (N : ℕ) :
    kashaevEnhancementMatrix N =
      (matrixW N)⁻¹ * (matrixD N)⁻¹ *
        Matrix.diagonal (fun i : Fin N => (halfRoot N : ℂ) ^ (2 * (i : ℤ) - N + 1)) *
          matrixD N * matrixW N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i; exact i.elim0
  have hW : IsUnit (matrixW N).det := (matrixW_det_ne_zero N hN).isUnit
  have hD : IsUnit (matrixD N).det := by
    rw [matrixD, Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Units.ne_zero _)).isUnit
  have hc : Matrix.diagonal (fun i : Fin N => (halfRoot N : ℂ) ^ (2 * (i : ℤ) - N + 1)) *
      matrixD N = matrixD N *
        Matrix.diagonal (fun i : Fin N => (halfRoot N : ℂ) ^ (2 * (i : ℤ) - N + 1)) := by
    rw [matrixD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  rw [Matrix.mul_assoc ((matrixW N)⁻¹ * (matrixD N)⁻¹), hc, Matrix.mul_assoc (matrixW N)⁻¹,
    ← Matrix.mul_assoc (matrixD N)⁻¹, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul,
    Matrix.mul_assoc, ← matrixW_mul_kashaevEnhancementMatrix,
    Matrix.nonsing_inv_mul_cancel_left _ _ hW]

/-- Dictionary (Lemma 4.6 in the printed order): the printed product `W D μ_J D⁻¹ W⁻¹`, taken in
Mathlib's order, is the transpose `μ_Kᵀ` (`-s` in row `j`, column `j + 1`), for every `N`. Catches
a `μ_K` entered in the printed order without the reversal (then this is `μ_K` itself, and at `N = 3`
it is not, `kashaevEnhancementMatrix_three_printed_order`).
Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_transpose_eq (N : ℕ) :
    (kashaevEnhancementMatrix N).transpose =
      matrixW N * matrixD N *
        Matrix.diagonal (fun i : Fin N => (halfRoot N : ℂ) ^ (2 * (i : ℤ) - N + 1)) *
          (matrixD N)⁻¹ * (matrixW N)⁻¹ := by
  rw [kashaevEnhancementMatrix_eq_conj N]
  simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, matrixW_transpose,
    Matrix.diagonal_transpose, matrixD, Matrix.mul_assoc]

/-- Dictionary (sign of the order, `N = 3`): the printed product `W D μ_J D⁻¹ W⁻¹` in Mathlib's
order is NOT `μ_K`: its entry in row `1`, column `0` is `0`, where `μ_K` has `-s`. So the reversal
of `kashaevEnhancementMatrix_eq_conj` is forced, not a matter of taste. Catches the transposed shift
`(μ_K)^i_j = -s δ_{i+1,j}` (for which the printed order would hold).
Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_three_printed_order :
    (matrixW 3 * matrixD 3 *
        Matrix.diagonal (fun i : Fin 3 => (halfRoot 3 : ℂ) ^ (2 * (i : ℤ) - 3 + 1)) *
          (matrixD 3)⁻¹ * (matrixW 3)⁻¹) 1 0 = 0 ∧
      kashaevEnhancementMatrix 3 1 0 = -(halfRoot 3 : ℂ) := by
  have h := congrFun (congrFun (kashaevEnhancementMatrix_transpose_eq 3) 1) 0
  push_cast at h
  rw [← h]
  constructor <;> simp [kashaevEnhancementMatrix]

lemma qBinomialNat_eq_zero_of_lt (q : ℂˣ) : ∀ m k : ℕ, m < k → qBinomialNat q m k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | m + 1, k + 1, h => by
    rw [qBinomialNat, qBinomialNat_eq_zero_of_lt q m k (by omega),
      qBinomialNat_eq_zero_of_lt q m (k + 1) (by omega), mul_zero, add_zero]

lemma qBinomialNat_self (q : ℂˣ) : ∀ m : ℕ, qBinomialNat q m m = 1
  | 0 => rfl
  | m + 1 => by
    rw [qBinomialNat, qBinomialNat_self q m, qBinomialNat_eq_zero_of_lt q m (m + 1) (by omega),
      mul_zero, add_zero]

lemma balancedBinomial_natCast_self (v : ℂˣ) (m : ℕ) : balancedBinomial v (m : ℤ) m = 1 := by
  rw [balancedBinomial, show qBinomial (v ^ 2) (m : ℤ) m = qBinomialNat (v ^ 2) m m from rfl,
    qBinomialNat_self, sub_self, mul_zero, neg_zero, zpow_zero, Units.val_one, one_mul]

lemma balancedBinomial_natCast_zero (v : ℂˣ) (m : ℕ) : balancedBinomial v (m : ℤ) 0 = 1 := by
  rw [balancedBinomial, show qBinomial (v ^ 2) (m : ℤ) 0 = qBinomialNat (v ^ 2) m 0 from rfl,
    qBinomialNat, Nat.cast_zero, zero_mul, neg_zero, zpow_zero, Units.val_one, one_mul]

/-- Agreement: the library's `ColoredJones.quantumSum N α β` is the source's
`S(α, β) = ∑_{i=0}^{N-1} s^{βi} C(α+i, i)` at `s = exp(π√-1/N)` (`halfRoot N`), with `C` the
quantum (Gaussian) binomial coefficient at `s` (`balancedBinomial`).
Catalogue: qt-not-the-quantum-sum-s. -/
theorem quantumSum_agreement (N : ℕ) (α β : ℤ) :
    quantumSum N α β =
      ∑ i ∈ Finset.range N,
        (halfRoot N : ℂ) ^ (β * i) * balancedBinomial (halfRoot N) (α + i) i :=
  rfl

/-- Instance: at `α = 0` every binomial `C(i, i)` is `1`, so `S(0, β) = ∑_{i=0}^{N-1} s^{βi}`.
Catches a binomial `C(α+i, α)` read with a shifted lower index, or a sum over the wrong range.
Catalogue: qt-not-the-quantum-sum-s. -/
theorem quantumSum_zero_left (N : ℕ) (β : ℤ) :
    quantumSum N 0 β = ∑ i ∈ Finset.range N, (halfRoot N : ℂ) ^ (β * i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zero_add, balancedBinomial_natCast_self, mul_one]

/-- Agreement: the library's `ColoredJones.quantumAltSum N α β` is the source's
`T(α, β) = ∑_{i=0}^{α} (-1)^i s^{βi} C(α, i)` at `s = exp(π√-1/N)` (`halfRoot N`), with `C` the
quantum (Gaussian) binomial coefficient at `s` (`balancedBinomial`); `α ≥ 0`, as for `α < 0`
the source's sum is empty. Catalogue: qt-not-the-quantum-alternating-sum-t. -/
theorem quantumAltSum_agreement (N α : ℕ) (β : ℤ) :
    quantumAltSum N α β =
      ∑ i ∈ Finset.range (α + 1),
        (-1) ^ i * (halfRoot N : ℂ) ^ (β * i) * balancedBinomial (halfRoot N) α i :=
  rfl

/-- Instance: `T(1, β) = C(1, 0) - s^β C(1, 1) = 1 - s^β` at every level `N`. Catches a missing
sign `(-1)^i` (then `1 + s^β`) and the exponent `s^{-βi}`.
Catalogue: qt-not-the-quantum-alternating-sum-t. -/
theorem quantumAltSum_one_left (N : ℕ) (β : ℤ) :
    quantumAltSum N 1 β = 1 - (halfRoot N : ℂ) ^ β := by
  rw [quantumAltSum_agreement, Finset.sum_range_succ, Finset.sum_range_one,
    balancedBinomial_natCast_zero, balancedBinomial_natCast_self]
  simp only [pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zpow_zero]
  ring

/-- The value of `s` at level three: `s = exp(π√-1/3) = cos(π/3) + √-1 sin(π/3)`, which is
`1/2 + (√3/2)√-1`. -/
lemma halfRoot_three_eq : (halfRoot 3 : ℂ) = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  rw [show (halfRoot 3 : ℂ) = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
    show Complex.exp (_) = _
    congr 1
    push_cast
    ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast
  ring

/-- The whole matrix `μ_K` at `N = 3`. With
`s = exp(π√-1/3) = 1/2 + (√3/2)√-1`, `μ_K` sends `e_0 ↦ -s e_1`, `e_1 ↦ -s e_2` and, the index
read modulo `3`, `e_2 ↦ -s e_0`: the entries `-s` stand in row `1` column `0`, row `2` column `1`
and row `0` column `2`, every other entry is `0`. A zero or identity matrix fails it, and so do
the shift read in `ℕ` (entry row `0` column `2` is `0`), the transposed shift, the scalar `+s`
and a diagonal enhancement.
Catalogue: qt-def-enhancement-matrix-k-for-kashaev-s-matrix. -/
theorem kashaevEnhancementMatrix_three_explicit :
    kashaevEnhancementMatrix 3 =
      !![0, 0, -(1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I);
        -(1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I), 0, 0;
        0, -(1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kashaevEnhancementMatrix, halfRoot_three_eq]

/-- At level `N = 3`, `S(3, 2) = 1 - √3 √-1`. With `s = exp(π√-1/3)` (so `s² = s - 1` and
`s³ = -1`) the three terms are `C(3, 0) = 1`, `s² C(4, 1) = s² [4] = -s²` and
`s⁴ C(5, 2) = s⁴ · 1 = -s`, so `S(3, 2) = 1 - s² - s = 2 - 2s`. Catches the sum stopped at
`i ≤ N - 2` (`2 - s`) or run to `i ≤ N` (`-2s`), the binomial `C(α, i)` in place of `C(α + i, i)`
(`1`), the factor `s^{βi}` dropped or read `s^β` (`1`), the exponent `-βi` (`1 + √3 √-1`), and the
Gaussian binomial at `s²` without its balancing power of `s` (`0`).
Catalogue: qt-not-the-quantum-sum-s. -/
theorem quantumSum_three_three_two : quantumSum 3 3 2 = 1 - (Real.sqrt 3 : ℝ) * Complex.I := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hv : (1 : ℂ) - (Real.sqrt 3 : ℝ) * Complex.I = 2 - 2 * (halfRoot 3 : ℂ) := by
    rw [halfRoot_three_eq]; push_cast; ring
  have hs : (halfRoot 3 : ℂ) ^ 2 - (halfRoot 3 : ℂ) + 1 = 0 := by
    rw [halfRoot_three_eq]
    push_cast
    linear_combination ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq - (1 / 4 : ℂ) * h3
  have hs0 : (halfRoot 3 : ℂ) ≠ 0 := Units.ne_zero _
  rw [hv]
  simp [quantumSum, Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat]
  generalize (halfRoot 3 : ℂ) = s at hs hs0 ⊢
  field_simp
  grind

/-- At level `N = 3`, `S(1, 1) = 3/2 + (√3/2) √-1`. With `s = exp(π√-1/3)` the terms are
`C(1, 0) = 1`, `s C(2, 1) = s (s + s⁻¹) = s² + 1` and `s² C(3, 2) = 1 + s² + s⁴ = 0`, so
`S(1, 1) = 2 + s² = 1 + s`. Catches the sum run to `i ≤ N` (`2 + s`), the exponent `-βi`
(`3/2 - (√3/2) √-1`), the factor `s^{βi}` dropped (`2`), and the Gaussian binomial at `s²`
without its balancing power of `s` (`s`).
Catalogue: qt-not-the-quantum-sum-s. -/
theorem quantumSum_three_one_one :
    quantumSum 3 1 1 = 3 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hv : (3 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I = 1 + (halfRoot 3 : ℂ) := by
    rw [halfRoot_three_eq]; ring
  have hs : (halfRoot 3 : ℂ) ^ 2 - (halfRoot 3 : ℂ) + 1 = 0 := by
    rw [halfRoot_three_eq]
    push_cast
    linear_combination ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq - (1 / 4 : ℂ) * h3
  have hs0 : (halfRoot 3 : ℂ) ≠ 0 := Units.ne_zero _
  rw [hv]
  simp [quantumSum, Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat]
  generalize (halfRoot 3 : ℂ) = s at hs hs0 ⊢
  field_simp
  grind

/-- Characterisation: `T(2, 1) = 0` at every level `N`: the terms are `C(2, 0) = 1`,
`-s C(2, 1) = -s (s + s⁻¹) = -s² - 1` and `s² C(2, 2) = s²`. Catches the sign `(-1)^i` dropped
(`2 + 2s²`, nonzero at `N = 3`), the sum stopped at `i ≤ α - 1` (`-s²`) or at `i ≤ N - 1` (at
`N = 2`: `-s² = 1`), the factor `s^{βi}` read `s^β` (`s - s²`, nonzero at `N = 3`), and the
Gaussian binomial at `s²` without its balancing power of `s` (`1 - s + s² - s³`, nonzero at
`N = 3`). It does not see the sign of the exponent: `T(2, -1) = 0` as well.
Catalogue: qt-not-the-quantum-alternating-sum-t. -/
theorem quantumAltSum_two_one (N : ℕ) : quantumAltSum N 2 1 = 0 := by
  simp [quantumAltSum, Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat]

/-- At level `N = 3`, `T(2, 2) = 1 - √3 √-1`. With `s = exp(π√-1/3)` (so `s³ = -1`) the
terms are `C(2, 0) = 1`, `-s² C(2, 1) = -s² (s + s⁻¹) = 1 - s` and `s⁴ C(2, 2) = -s`, so
`T(2, 2) = 2 - 2s`. Catches the exponent `-βi` (`1 + √3 √-1`), the sign `(-1)^i` dropped (`0`),
the sum stopped at `i ≤ α - 1` (`2 - s`), the factor `s^{βi}` read `s^β` (`1`), and the Gaussian
binomial at `s²` without its balancing power of `s` (`2 - s`).
Catalogue: qt-not-the-quantum-alternating-sum-t. -/
theorem quantumAltSum_three_two_two :
    quantumAltSum 3 2 2 = 1 - (Real.sqrt 3 : ℝ) * Complex.I := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hv : (1 : ℂ) - (Real.sqrt 3 : ℝ) * Complex.I = 2 - 2 * (halfRoot 3 : ℂ) := by
    rw [halfRoot_three_eq]; push_cast; ring
  have hs : (halfRoot 3 : ℂ) ^ 2 - (halfRoot 3 : ℂ) + 1 = 0 := by
    rw [halfRoot_three_eq]
    push_cast
    linear_combination ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq - (1 / 4 : ℂ) * h3
  have hs0 : (halfRoot 3 : ℂ) ≠ 0 := Units.ne_zero _
  rw [hv]
  simp [quantumAltSum, Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat]
  generalize (halfRoot 3 : ℂ) = s at hs hs0 ⊢
  field_simp
  grind

end ColoredJones.Kashaev.Sanity
