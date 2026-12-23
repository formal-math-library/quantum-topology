import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Topology.Knot.ColoredJones.RootOfUnity
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

noncomputable section

open Finset QuantumSl2 ColoredJones

open scoped Kronecker

namespace ColoredJones.RootOfUnity.Sanity

/-- At `N = 2`, `s = exp(π√-1/2) = i`. Catches `s = q = exp(2π√-1/N)` (which is `-1`).
Catalogue: qt-def-quantum-group-u-q-sl2-2. -/
theorem halfRoot_two : (halfRoot 2 : ℂ) = Complex.I := by
  rw [show (halfRoot 2 : ℂ) = Complex.exp (1 * Real.pi * Complex.I / (2 : ℕ)) from rfl]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- Characterisation: `s^N = -1` for `N ≥ 1` (`s` is a primitive `2N`-th root of unity, so
`[N] = 0`). Catches `s = q`, for which `q^N = 1`. Catalogue: qt-def-quantum-group-u-q-sl2-2. -/
theorem halfRoot_pow_self (N : ℕ) (hN : 1 ≤ N) : (halfRoot N : ℂ) ^ N = -1 := by
  rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
    ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [mul_div_assoc', div_eq_iff h]
  ring

/-- Characterisation: `KX = sXK` in `U_q(sl(2, ℂ))` (`K = k^{1/2}`, `X = E`). Catches the
algebra at `s⁻¹` or `s²` and the relation read the other way round (`XK = sKX`).
Catalogue: qt-def-quantum-group-u-q-sl2-2. -/
theorem uqAtRoot_kHalf_mul_E (N : ℕ) :
    (UqTilde.gen (halfRoot N) .kHalf * UqTilde.gen (halfRoot N) .E : UqAtRoot N) =
      (halfRoot N : ℂ) • (UqTilde.gen (halfRoot N) .E * UqTilde.gen (halfRoot N) .kHalf) := by
  have h := RingQuot.mkAlgHom_rel ℂ (HalfRel.E_kHalf (q := halfRoot N))
  simp only [map_mul, map_smul] at h
  change UqTilde.gen _ .E * UqTilde.gen _ .kHalf =
    _ • (UqTilde.gen _ .kHalf * UqTilde.gen _ .E) at h
  rw [h, smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _), one_smul]

/-- For `N ≥ 2`, `U_q(sl(2, ℂ))` is not the zero algebra: the ADO representation `F(0)`
on `ℂ^N` is a module over it (so its relations are those of the algebra of §2). Catches a
presentation at any other parameter (the representation no longer applies) and inconsistent
relations. Catalogue: qt-def-quantum-group-u-q-sl2-2. -/
theorem uqAtRoot_nontrivial (N : ℕ) (hN : 2 ≤ N) : Nontrivial (UqAtRoot N) := by
  have : NeZero N := ⟨by omega⟩
  exact (AkutsuDeguchiOhtsuki.representation N hN 0).toRingHom.domain_nontrivial

/-- Degenerate: `θ(N - 1) = 1` and `θ(0) = 1` (the ends of the range, `N ≥ 1`). Catches the open
range `0 < n` and `n < N - 1`. Catalogue: qt-not-indicator-function. -/
theorem rangeIndicator_ends (N : ℕ) (hN : 1 ≤ N) :
    rangeIndicator N (N - 1) = 1 ∧ rangeIndicator N 0 = 1 := by
  constructor <;> simp only [rangeIndicator, Set.indicator, Set.mem_Ico, Pi.one_apply] <;>
    split_ifs <;> first | rfl | omega

/-- Non-instance: `θ(N) = 0` and `θ(-1) = 0`. Catches the closed range `0 ≤ n ≤ N` and `|n| < N`.
Catalogue: qt-not-indicator-function. -/
theorem rangeIndicator_outside (N : ℕ) : rangeIndicator N N = 0 ∧ rangeIndicator N (-1) = 0 := by
  constructor <;> simp only [rangeIndicator, Set.indicator, Set.mem_Ico, Pi.one_apply] <;>
    split_ifs <;> first | rfl | omega

/-- Characterisation: `θ` is `1` at exactly `N` integers, namely `0, …, N - 1`: its values on
the window `-N ≤ n ≤ 2N` add up to `N`, and it vanishes outside `0 ≤ n < N`.
Catalogue: qt-not-indicator-function. -/
theorem sum_rangeIndicator (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (2 * N), rangeIndicator N n = N ∧
      ∀ n : ℤ, ¬(0 ≤ n ∧ n < N) → rangeIndicator N n = 0 := by
  have h0 : ∀ n : ℤ, ¬(0 ≤ n ∧ n < N) → rangeIndicator N n = 0 := fun n hn =>
    Set.indicator_of_notMem (s := Set.Ico (0 : ℤ) N) (fun h => hn h) _
  have h1 : ∀ n : ℤ, 0 ≤ n ∧ n < N → rangeIndicator N n = 1 := fun n hn =>
    Set.indicator_of_mem (s := Set.Ico (0 : ℤ) N) hn _
  refine ⟨?_, h0⟩
  have hsub : Finset.Ico (0 : ℤ) N ⊆ Finset.Icc (-(N : ℤ)) (2 * N) := fun n hn => by
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub fun n _ hn => h0 n (by rwa [Finset.mem_Ico] at hn),
    Finset.sum_congr rfl fun n hn => h1 n (by rwa [Finset.mem_Ico] at hn)]
  simp

/-- Degenerate: for `N = 0`, outside the source's `N ≥ 1`, `θ` is identically `0`.
Catalogue: qt-not-indicator-function. -/
theorem rangeIndicator_zero (n : ℤ) : rangeIndicator 0 n = 0 :=
  Set.indicator_of_notMem (s := Set.Ico (0 : ℤ) (0 : ℕ)) (by simp) _

/-- At `N = 2` (`s = i`), `W = [[1, 1], [1, -1]]`. Catches `W^i_j = s^{ij}` and
`W^i_j = q^{2ij}`. Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem matrixW_two : matrixW 2 = !![1, 1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixW, Matrix.vandermonde_apply, halfRoot_two]

/-- Characterisation: `W` is invertible for `N ≥ 1` (its nodes `q^i`, `i < N`, are distinct), so
`W⁻¹` is the true inverse. Catches nodes `q^{2i}` (not distinct for even `N`).
Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem matrixW_det_ne_zero (N : ℕ) (hN : 1 ≤ N) : (matrixW N).det ≠ 0 := by
  rw [matrixW, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hq : IsPrimitiveRoot ((halfRoot N : ℂ) ^ 2) N := by
    convert Complex.isPrimitiveRoot_exp N (by omega) using 1
    rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [pow_mul] at hij
  exact Fin.ext (hq.pow_inj i.isLt j.isLt hij)

/-- At `N = 2`, `D = diag(1, s) = diag(1, i)`. Catches the exponent `(N + 1)i` (giving
`-i`) and `Ni` (giving `-1`). Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem matrixD_two : matrixD 2 = Matrix.diagonal ![1, Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixD, halfRoot_two]

/-- Characterisation: `R̃(A ⊗ B) = W⁻¹AW ⊗ W⁻¹D⁻¹BDW` (MM's printed product transcribed in reverse
for row = upper index): the twist `D` acts on the second tensor factor only. Catches `D ⊗ id` for
`id ⊗ D`, and the conjugation in the printed order `WAW⁻¹ ⊗ WDBD⁻¹W⁻¹`.
Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem transformRMatrix_kronecker (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    transformRMatrix N (A ⊗ₖ B) = ((matrixW N)⁻¹ * A * matrixW N) ⊗ₖ
      ((matrixW N)⁻¹ * (matrixD N)⁻¹ * B * matrixD N * matrixW N) := by
  simp only [transformRMatrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Characterisation: `R̃(id) = id` for `N ≥ 1`. Catches `W` or `W⁻¹` written twice (no inverse).
Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem transformRMatrix_one (N : ℕ) (hN : 1 ≤ N) : transformRMatrix N 1 = 1 := by
  have hW : IsUnit (matrixW N).det := (matrixW_det_ne_zero N hN).isUnit
  have hD : IsUnit (matrixD N).det := by
    rw [matrixD, Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Units.ne_zero _)).isUnit
  rw [← Matrix.one_kronecker_one, transformRMatrix_kronecker]
  simp only [Matrix.mul_one, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hD,
    Matrix.nonsing_inv_mul _ hW]

/-- Characterisation (weight rule): `(R_J)^{ij}_{kl} = 0` unless `k + l = i + j`, since
`l = i + n` and `k = j - n` with `n ≤ j`. Catches `δ_{k,j+n}` and `δ_{l,i-n}`.
Catalogue: qt-not-matrix-r-j-for-the-colored-jones-polynomial. -/
theorem jonesRMatrix_eq_zero_of_add_ne (N : ℕ) (i j k l : Fin N)
    (h : (k : ℕ) + l ≠ i + j) : jonesRMatrix N (i, j) (k, l) = 0 := by
  simp only [jonesRMatrix, Matrix.of_apply]
  refine sum_eq_zero fun n hn => ?_
  rw [mem_range] at hn
  split_ifs <;> first | (exfalso; omega) | simp

/-- Characterisation: `(D ⊗ D) R_J = R_J (D ⊗ D)`, the weight rule in matrix form and the key step
of MM's Lemma 4.3 (`D^i_i = s^{(N-1)i}`, so `(D ⊗ D)` is `s^{(N-1)(i+j)}` on `(i, j)`). Catches
any entry joining different weights.
Catalogue: qt-not-matrix-r-j-for-the-colored-jones-polynomial. -/
theorem matrixD_kronecker_mul_jonesRMatrix (N : ℕ) :
    (matrixD N ⊗ₖ matrixD N) * jonesRMatrix N = jonesRMatrix N * (matrixD N ⊗ₖ matrixD N) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [matrixD, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : (k : ℕ) + l = i + j
  · rw [← pow_add, ← pow_add, ← mul_add, ← mul_add, h]
    ring
  · simp [jonesRMatrix_eq_zero_of_add_ne N i j k l h]

/-- At `N = 2` (`s = i`, `[0]! = [1]! = 1`, `s - s⁻¹ = 2i`), in the basis
`(0,0), (0,1), (1,0), (1,1)`, `R_J = s^{-1/2} [[i, 0, 0, 0], [0, 2i, 1, 0], [0, 1, 0, 0],
[0, 0, 0, i]]`, with `s^{-1/2} = exp(-π√-1/4)`. Catches a dropped `(s - s⁻¹)^n`, the sign of
`n(i-j)`, a missing `n(n+1)/2`, and the integer part of the half-integer exponent.
Catalogue: qt-not-matrix-r-j-for-the-colored-jones-polynomial. -/
theorem jonesRMatrix_two :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (jonesRMatrix 2) =
      AkutsuDeguchiOhtsuki.sPow 2 (-1 / 2) •
        !![Complex.I, 0, 0, 0; 0, 2 * Complex.I, 1, 0; 0, 1, 0, 0; 0, 0, 0, Complex.I] := by
  have f0 : balancedFactorial (halfRoot 2) 0 = (1 : ℂ) := by simp [balancedFactorial]
  have f1 : balancedFactorial (halfRoot 2) 1 = (1 : ℂ) := by
    simp [balancedFactorial, balancedInt]
  have e : AkutsuDeguchiOhtsuki.sPow 2 (1 / 2) =
      Complex.I * AkutsuDeguchiOhtsuki.sPow 2 (-1 / 2) := by
    rw [← Complex.exp_pi_div_two_mul_I, AkutsuDeguchiOhtsuki.sPow, AkutsuDeguchiOhtsuki.sPow,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.reindex_apply, finProdFinEquiv, jonesRMatrix, sum_range_succ, f0, f1,
      halfRoot_two, Fin.divNat, Fin.modNat] <;>
    norm_num [e] <;> ring_nf

/-- Test (Proposition 3.1 at `N = 2`, every case including ⸢0 otherwise⸣): in the basis
`(0,0), (0,1), (1,0), (1,1)`, `R̃_J` is `s^{1/2}` times the array below, which is the printed table
of Proposition 3.1 read row `(c, d)`, column `(a, b)` for `(R̃_J)^{cd}_{ab}`, with
`ρ(a, b, c, d) = s^{1/2 + c + d - 2b + (a-d)(c-b)}` at `N = 2`. No transpose: MM's product is
transcribed in reverse for this module's row = upper index. Catches the printed product order
(which gives the transpose), a dropped twist `id ⊗ D`, `D ⊗ id`, and `W⁻¹` missing.
Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem transformedJonesRMatrix_two :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (transformedJonesRMatrix 2) =
      AkutsuDeguchiOhtsuki.sPow 2 (1 / 2) •
        !![1, -1, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, -1, 1] := by
  have hW : (matrixW 2)⁻¹ = (1 / 2 : ℂ) • !![1, 1; 1, -1] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [matrixW_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hD : (matrixD 2)⁻¹ = Matrix.diagonal ![1, -Complex.I] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [matrixD_two, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hR : jonesRMatrix 2 = Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (AkutsuDeguchiOhtsuki.sPow 2 (-1 / 2) •
        !![Complex.I, 0, 0, 0; 0, 2 * Complex.I, 1, 0; 0, 1, 0, 0; 0, 0, 0, Complex.I]) := by
    rw [← jonesRMatrix_two]
    ext a b
    simp
  have e : AkutsuDeguchiOhtsuki.sPow 2 (1 / 2) =
      Complex.I * AkutsuDeguchiOhtsuki.sPow 2 (-1 / 2) := by
    rw [← Complex.exp_pi_div_two_mul_I, AkutsuDeguchiOhtsuki.sPow, AkutsuDeguchiOhtsuki.sPow,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [transformedJonesRMatrix, transformRMatrix, hW, hD, hR, matrixW_two, matrixD_two, e]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Matrix.one_apply] <;> ring_nf <;> simp <;> ring_nf

/-- Test (Proposition 3.1, case `a ≥ c ≥ d ≥ b`, at `N = 2` and `a = b = c = d = 0`; a diagonal
entry): `(R̃_J)^{00}_{00} = ρ(0, 0, 0, 0) = s^{-N²/2 + 1/2} [N-1]! (s - s⁻¹)^{2(N-1)} / N²`.
Catches a dropped twist and a missing `W⁻¹`.
Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem transformedJonesRMatrix_two_zero_zero :
    transformedJonesRMatrix 2 (0, 0) (0, 0) =
      AkutsuDeguchiOhtsuki.sPow 2 (-(2 : ℂ) ^ 2 / 2 + 1 / 2) * balancedFactorial (halfRoot 2) 1 *
        ((halfRoot 2 : ℂ) - (halfRoot 2 : ℂ)⁻¹) ^ (2 * (2 - 1)) / 2 ^ 2 := by
  have h := congrFun (congrFun transformedJonesRMatrix_two 0) 0
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply] at h
  have e : AkutsuDeguchiOhtsuki.sPow 2 (-(2 : ℂ) ^ 2 / 2 + 1 / 2) =
      -AkutsuDeguchiOhtsuki.sPow 2 (1 / 2) := by
    rw [AkutsuDeguchiOhtsuki.sPow, AkutsuDeguchiOhtsuki.sPow,
      show (-(2 : ℂ) ^ 2 / 2 + 1 / 2) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) =
        1 / 2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) - Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  convert h using 1
  · rfl
  · rw [e, halfRoot_two]
    simp [balancedFactorial, balancedInt]
    ring_nf
    simp

/-- Characterisation: `tr R̃_J = tr R_J` for `N ≥ 1`: `R̃_J` is conjugate to `R_J`. Catches a
transform with `W⁻¹` or `D⁻¹` replaced by `W` or `D`.
Catalogue: qt-con-matrices-w-d-and-the-transformed-matrix-r-j. -/
theorem trace_transformedJonesRMatrix (N : ℕ) (hN : 1 ≤ N) :
    (transformedJonesRMatrix N).trace = (jonesRMatrix N).trace := by
  have hW : IsUnit (matrixW N).det := (matrixW_det_ne_zero N hN).isUnit
  have hD : IsUnit (matrixD N).det := by
    rw [matrixD, Matrix.det_diagonal]
    exact (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Units.ne_zero _)).isUnit
  rw [transformedJonesRMatrix, transformRMatrix, Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hW,
    Matrix.one_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ hD, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]

/-- Test (Lemma A.1 at `N = 2`, `α = N - 1 = 1`, an empty product): `S(1, β) = 1`, because
`[2 choose 1] = [2] = s + s⁻¹ = 0` at `s = i`. Catches `s = q` and the unbalanced binomial at `q`.
Catalogue: qt-not-auxiliary-summation-function-s. -/
theorem quantumSum_two_one (β : ℤ) : quantumSum 2 1 β = 1 := by
  have e0 : balancedBinomial (halfRoot 2) (1 + ((0 : ℕ) : ℤ)) 0 = 1 := by
    rw [balancedBinomial, show qBinomial (halfRoot 2 ^ 2) (1 + ((0 : ℕ) : ℤ)) 0 = 1 from rfl]
    simp
  have e1 : balancedBinomial (halfRoot 2) (1 + ((1 : ℕ) : ℤ)) 1 = 0 := by
    rw [balancedBinomial, show qBinomial (halfRoot 2 ^ 2) (1 + ((1 : ℕ) : ℤ)) 1 =
      qBinomialNat (halfRoot 2 ^ 2) 2 1 from rfl]
    norm_num [qBinomialNat, halfRoot_two, Units.val_pow_eq_pow_val]
  rw [quantumSum, sum_range_succ, sum_range_one, e0, e1]
  simp

/-- Test (Lemma A.1 at `N = 2`, `α = 0`): `S(0, β) = 1 - s^{β-2} = 1 + i^β`. Catches `s^{-βi}`
for `s^{βi}` and a sum stopping at `N - 2`. Catalogue: qt-not-auxiliary-summation-function-s. -/
theorem quantumSum_two_zero (β : ℤ) : quantumSum 2 0 β = 1 + Complex.I ^ β := by
  have e0 : balancedBinomial (halfRoot 2) (0 + ((0 : ℕ) : ℤ)) 0 = 1 := by
    rw [balancedBinomial, show qBinomial (halfRoot 2 ^ 2) (0 + ((0 : ℕ) : ℤ)) 0 = 1 from rfl]
    simp
  have e1 : balancedBinomial (halfRoot 2) (0 + ((1 : ℕ) : ℤ)) 1 = 1 := by
    rw [balancedBinomial, show qBinomial (halfRoot 2 ^ 2) (0 + ((1 : ℕ) : ℤ)) 1 =
      qBinomialNat (halfRoot 2 ^ 2) 1 1 from rfl]
    simp [qBinomialNat]
  rw [quantumSum, sum_range_succ, sum_range_one, e0, e1, halfRoot_two]
  simp

/-- Test (Lemma A.1, `α = 2`, every `N`): `T(2, β) = (1 - s^{β+1})(1 - s^{β-1})`. Catches a
missing sign `(-1)^i`, the unbalanced binomial `[2 choose 1]_{s²} = 1 + s²`, and `s^{2βi}`.
Catalogue: qt-not-auxiliary-alternating-sum-function-t. -/
theorem quantumAltSum_two (N : ℕ) (β : ℤ) :
    quantumAltSum N 2 β =
      (1 - (halfRoot N : ℂ) ^ (β + 1)) * (1 - (halfRoot N : ℂ) ^ (β - 1)) := by
  have b0 : balancedBinomial (halfRoot N) ((2 : ℕ) : ℤ) 0 = 1 := by
    rw [balancedBinomial, show qBinomial (halfRoot N ^ 2) ((2 : ℕ) : ℤ) 0 = 1 from rfl]
    simp
  have b1 : balancedBinomial (halfRoot N) ((2 : ℕ) : ℤ) 1 =
      (halfRoot N : ℂ)⁻¹ * (1 + (halfRoot N : ℂ) ^ 2) := by
    rw [balancedBinomial, show qBinomial (halfRoot N ^ 2) ((2 : ℕ) : ℤ) 1 =
      qBinomialNat (halfRoot N ^ 2) 2 1 from rfl]
    simp [qBinomialNat]
  have b2 : balancedBinomial (halfRoot N) ((2 : ℕ) : ℤ) 2 = 1 := by
    rw [balancedBinomial, show qBinomial (halfRoot N ^ 2) ((2 : ℕ) : ℤ) 2 =
      qBinomialNat (halfRoot N ^ 2) 2 2 from rfl]
    simp [qBinomialNat]
  have hv : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  rw [quantumAltSum, sum_range_succ, sum_range_succ, sum_range_one, b0, b1, b2]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, zpow_zero,
    pow_zero, pow_one]
  rw [zpow_mul, zpow_add₀ hv, zpow_sub₀ hv, zpow_one, zpow_two]
  field_simp
  ring

/-- Degenerate: `T(0, β) = 1` (the single term `i = 0`). Catches a sum over `0 ≤ i < α`.
Catalogue: qt-not-auxiliary-alternating-sum-function-t. -/
theorem quantumAltSum_zero (N : ℕ) (β : ℤ) : quantumAltSum N 0 β = 1 := by
  rw [quantumAltSum, zero_add, sum_range_one, balancedBinomial,
    show qBinomial (halfRoot N ^ 2) ((0 : ℕ) : ℤ) 0 = 1 from rfl]
  simp

/-- `I_3 = {0, 1/2}`. Catches integer colours `{0, 1}` and the range `≤ (r - 1)/2`.
Catalogue: qt-not-set-of-admissible-colors. -/
theorem spinColors_three : QuantumGroup.spinColors 3 = {0, 1 / 2} := by
  ext x
  simp only [QuantumGroup.spinColors, mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    interval_cases a <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩

/-- Characterisation: the top colour `(r - 2)/2` lies in `I_r` for `r ≥ 2`.
Catalogue: qt-not-set-of-admissible-colors. -/
theorem top_mem_spinColors (r : ℕ) (hr : 2 ≤ r) :
    ((r : ℚ) - 2) / 2 ∈ QuantumGroup.spinColors r := by
  refine mem_image.mpr ⟨r - 2, mem_range.mpr (by omega), ?_⟩
  rw [Nat.cast_sub hr]
  norm_num

/-- Agreement (`qt-not-set-of-admissible-colors`): for `r ≥ 3`, `I_r = spinColors r` is the set of
non-negative half-integers `x` (`2x ∈ ℤ`) with `x ≤ (r - 2)/2`, as Chen–Yang §2.2 define it.
Catalogue: qt-not-set-of-admissible-colors. -/
theorem mem_spinColors_iff (r : ℕ) (hr : 3 ≤ r) (x : ℚ) :
    x ∈ QuantumGroup.spinColors r ↔ 0 ≤ x ∧ x ≤ ((r : ℚ) - 2) / 2 ∧ ∃ n : ℤ, 2 * x = n := by
  simp only [QuantumGroup.spinColors, mem_image, mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h2 : (a : ℚ) + 2 ≤ r := by exact_mod_cast (by omega : a + 2 ≤ r)
    exact ⟨by positivity, by linarith, a, by push_cast; ring⟩
  · rintro ⟨h0, h1, n, hn⟩
    have hn0 : 0 ≤ n := by
      have : (0 : ℚ) ≤ n := by rw [← hn]; linarith
      exact_mod_cast this
    have hnr : (n : ℚ) ≤ (r : ℤ) - 2 := by push_cast; linarith
    have hnr' : n ≤ (r : ℤ) - 2 := by exact_mod_cast hnr
    refine ⟨n.toNat, by omega, ?_⟩
    have : ((n.toNat : ℕ) : ℚ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0
    rw [this, ← hn]
    ring

/-- Agreement (`qt-not-residue-modulo-n`): for `N ≥ 1`, Mathlib's `Int.emod x N` is the residue
`res(x)` of `x` modulo `N`: it lies in `{0, …, N - 1}`, is congruent to `x`, and is the only such
integer. Catalogue: qt-not-residue-modulo-n. -/
theorem emod_nonneg_lt_dvd_unique (N : ℕ) (hN : 1 ≤ N) (x : ℤ) :
    0 ≤ Int.emod x N ∧ Int.emod x N < N ∧ (N : ℤ) ∣ x - Int.emod x N ∧
      ∀ y : ℤ, 0 ≤ y → y < N → (N : ℤ) ∣ x - y → y = Int.emod x N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  show 0 ≤ x % (N : ℤ) ∧ x % (N : ℤ) < N ∧ (N : ℤ) ∣ x - x % (N : ℤ) ∧
    ∀ y : ℤ, 0 ≤ y → y < N → (N : ℤ) ∣ x - y → y = x % (N : ℤ)
  refine ⟨Int.emod_nonneg x hN'.ne', Int.emod_lt_of_pos x hN',
    Int.modEq_iff_dvd.1 (Int.mod_modEq x N), fun y hy0 hyN h => ?_⟩
  calc y = y % (N : ℤ) := (Int.emod_eq_of_lt hy0 hyN).symm
    _ = x % (N : ℤ) := Int.modEq_iff_dvd.2 h

/-- Agreement (`qt-not-quantum-integer`): when `q - q⁻¹ ≠ 0` (so whenever `q²` is a primitive
`r`-th root of unity, `r ≥ 3`), the balanced integer is `[n] = (qⁿ - q⁻ⁿ)/(q - q⁻¹)` for every
integer `n`, and the balanced factorial is `[n]! = [n][n-1]⋯[1]`, with `[0]! = 1`.
Catalogue: qt-not-quantum-integer. -/
theorem balancedInt_eq_div_and_balancedFactorial_eq_prod (q : ℂˣ)
    (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) :
    (∀ n : ℤ, balancedInt q n = ((q : ℂ) ^ n - (q : ℂ) ^ (-n)) / ((q : ℂ) - (q : ℂ)⁻¹)) ∧
      (∀ n : ℕ, balancedFactorial q n = ∏ k ∈ Icc 1 n, balancedInt q k) ∧
      balancedFactorial q 0 = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hnat : ∀ n : ℕ, balancedInt q n = ((q : ℂ) ^ n - (q : ℂ)⁻¹ ^ n) / ((q : ℂ) - (q : ℂ)⁻¹) := by
    intro n
    rw [eq_div_iff hq, balancedInt]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [Int.sign_natCast_of_ne_zero hn.ne', Int.natAbs_natCast, Int.cast_one, one_mul, sum_mul]
    have hf : ∀ k ∈ range n,
        ((q ^ ((n : ℤ) - 1 - 2 * k) : ℂˣ) : ℂ) * ((q : ℂ) - (q : ℂ)⁻¹) =
          (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℕ)) - (q : ℂ) ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      intro k _
      rw [Units.val_zpow_eq_zpow_val, mul_sub, ← zpow_add_one₀ hq0, ← zpow_sub_one₀ hq0]
      congr 2 <;> push_cast <;> ring
    rw [sum_congr rfl hf, sum_range_sub' (fun k : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℤ))) n]
    simp only [Nat.cast_zero, mul_zero, sub_zero, zpow_natCast]
    rw [show (n : ℤ) - 2 * n = -(n : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]
  refine ⟨fun n => ?_, fun n => ?_, prod_range_zero _⟩
  · obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [hnat m, zpow_neg, zpow_natCast, inv_pow]
    · have hneg : balancedInt q (-(m : ℤ)) = -balancedInt q m := by
        simp only [balancedInt, Int.sign_neg, Int.natAbs_neg, Int.cast_neg, neg_mul]
      rw [hneg, hnat m, neg_neg, zpow_neg, zpow_natCast, inv_pow]
      ring
  · induction n with
    | zero => simp [balancedFactorial]
    | succ n ih =>
      rw [balancedFactorial, prod_range_succ, ← balancedFactorial, ih,
        prod_Icc_succ_top (by omega), Nat.cast_succ]

/-- Agreement (`qt-def-quantum-triangle-tetrahedral-net-coefficient-b0-b1-b2`): for `r ≥ 3`,
`ζ_r = turaevViroZeta r > 0`, and the triangle coefficient of the halved doubled colours of an
admissible triple is Chen–Yang's `Δ(i, j, k) = ([i+j-k]! [j+k-i]! [k+i-j]! / [i+j+k+1]!)^{1/2}`
(principal square root, so `√x = √|x| · √-1` for `x < 0`) at `q = e^{2π√-1/r}`: every admissible
triple of spins is `(i, j, k) = ((x+z)/2, (x+y)/2, (y+z)/2)` with `x = i+j-k`, `y = j+k-i`,
`z = k+i-j` natural, of doubled colours `(x+z, x+y, y+z)`; the powers of `ζ_r` cancel against the
prefactor `ζ_r^{1/2}` because `ζ_r > 0`.
Catalogue: qt-def-quantum-triangle-tetrahedral-net-coefficient-b0-b1-b2. -/
theorem triangleCoefficient_turaevViroRoot_eq_cpow (r : ℕ) (hr : 3 ≤ r) (x y z : ℕ) :
    0 < QuantumGroup.turaevViroZeta r ∧
      QuantumGroup.triangleCoefficient (QuantumGroup.turaevViroRoot r) (((x + z : ℕ) : ℚ) / 2)
          (((x + y : ℕ) : ℚ) / 2) (((y + z : ℕ) : ℚ) / 2) =
        (balancedFactorial (QuantumGroup.turaevViroRoot r) x *
            balancedFactorial (QuantumGroup.turaevViroRoot r) y *
            balancedFactorial (QuantumGroup.turaevViroRoot r) z /
          balancedFactorial (QuantumGroup.turaevViroRoot r) (x + y + z + 1)) ^ (1 / 2 : ℂ) := by
  have hζ : 0 < QuantumGroup.turaevViroZeta r := by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : 0 < 2 * Real.pi / r := by positivity
    have h2 : 2 * Real.pi / r < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi h1 h2
    simp only [QuantumGroup.turaevViroZeta]
    linarith
  refine ⟨hζ, ?_⟩
  rw [QuantumGroup.triangleCoefficient_turaevViroRoot,
    show (x + z + (x + y) - (y + z)) / 2 = x by omega,
    show (x + y + (y + z) - (x + z)) / 2 = y by omega,
    show (x + z + (y + z) - (x + y)) / 2 = z by omega,
    show (x + z + (x + y) + (y + z)) / 2 + 1 = x + y + z + 1 by omega]

/-- Agreement (`qt-def-quantum-6j-symbol`): at spins `(i, j, k, l, m, n) = (a/2, …, f/2)`,
Costantino's `spinSixJSymbol` is Chen–Yang's quantum `6j`-symbol
`√-1^{-2(i+j+k+l+m+n)} Δ(i,j,k) Δ(j,l,n) Δ(i,m,n) Δ(k,l,m) ∑_{z = max T}^{min Q} (-1)^z [z+1]! /
(∏_a [z - T_a]! ∏_b [Q_b - z]!)`, with the face sums `T₁ = i+j+k`, `T₂ = j+l+n`, `T₃ = i+m+n`,
`T₄ = k+l+m` and the quadrilateral sums `Q₁ = i+j+l+m`, `Q₂ = i+k+l+n`, `Q₃ = j+k+m+n` (exact
halves of the doubled sums for an admissible 6-tuple), and `Δ = spinTriangleCoefficient`.
Catalogue: qt-def-quantum-6j-symbol. -/
theorem spinSixJSymbol_eq_racah_sum (v : ℂˣ) (a b c d e f : ℕ) :
    QuantumGroup.spinSixJSymbol v (a / 2) (b / 2) (c / 2) (d / 2) (e / 2) (f / 2) =
      Complex.I ^ (-((a + b + c + d + e + f : ℕ) : ℤ)) *
        (QuantumGroup.spinTriangleCoefficient v (a / 2) (b / 2) (c / 2) *
          QuantumGroup.spinTriangleCoefficient v (b / 2) (d / 2) (f / 2) *
          QuantumGroup.spinTriangleCoefficient v (a / 2) (e / 2) (f / 2) *
          QuantumGroup.spinTriangleCoefficient v (c / 2) (d / 2) (e / 2)) *
        ∑ z ∈ Icc (max (max ((a + b + c) / 2) ((b + d + f) / 2))
            (max ((a + e + f) / 2) ((c + d + e) / 2)))
            (min ((a + b + d + e) / 2) (min ((a + c + d + f) / 2) ((b + c + e + f) / 2))),
          (-1) ^ z * balancedFactorial v (z + 1) /
            (balancedFactorial v (z - (a + b + c) / 2) *
              balancedFactorial v (z - (b + d + f) / 2) *
              balancedFactorial v (z - (a + e + f) / 2) *
              balancedFactorial v (z - (c + d + e) / 2) *
              balancedFactorial v ((a + b + d + e) / 2 - z) *
              balancedFactorial v ((a + c + d + f) / 2 - z) *
              balancedFactorial v ((b + c + e + f) / 2 - z)) := by
  have hfl : ∀ x : ℕ, ⌊2 * ((x : ℚ) / 2)⌋₊ = x := fun x => by
    rw [show 2 * ((x : ℚ) / 2) = (x : ℚ) by ring, Nat.floor_natCast]
  have hexp : ⌊2 * ((a : ℚ) / 2 + b / 2 + c / 2 + d / 2 + e / 2 + f / 2)⌋ =
      ((a + b + c + d + e + f : ℕ) : ℤ) := by
    rw [show 2 * ((a : ℚ) / 2 + b / 2 + c / 2 + d / 2 + e / 2 + f / 2) =
      (((a + b + c + d + e + f : ℕ) : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
  have swap : ∀ x y z : ℚ, QuantumGroup.spinTriangleCoefficient v x y z =
      QuantumGroup.spinTriangleCoefficient v y x z := by
    intro x y z
    simp only [QuantumGroup.spinTriangleCoefficient]
    rw [show y + x - z = x + y - z by ring, show y + x + z = x + y + z by ring]
    congr 2
    ring
  have rot : ∀ x y z : ℚ, QuantumGroup.spinTriangleCoefficient v x y z =
      QuantumGroup.spinTriangleCoefficient v z x y := by
    intro x y z
    simp only [QuantumGroup.spinTriangleCoefficient]
    rw [show z + x - y = x + z - y by ring, show z + y - x = y + z - x by ring,
      show z + x + y = x + y + z by ring]
    congr 2
    ring
  have step : QuantumGroup.sixJSymbol v a b c d e f =
      ∑ z ∈ Icc (max (max ((a + b + c) / 2) ((b + d + f) / 2))
            (max ((a + e + f) / 2) ((c + d + e) / 2)))
            (min ((a + b + d + e) / 2) (min ((a + c + d + f) / 2) ((b + c + e + f) / 2))),
          (-1) ^ z * balancedFactorial v (z + 1) /
            (balancedFactorial v (z - (a + b + c) / 2) *
              balancedFactorial v (z - (b + d + f) / 2) *
              balancedFactorial v (z - (a + e + f) / 2) *
              balancedFactorial v (z - (c + d + e) / 2) *
              balancedFactorial v ((a + b + d + e) / 2 - z) *
              balancedFactorial v ((a + c + d + f) / 2 - z) *
              balancedFactorial v ((b + c + e + f) / 2 - z)) := by
    simp only [QuantumGroup.sixJSymbol, QuantumGroup.racahSum, QuantumGroup.racahFaceSum,
      QuantumGroup.racahQuadSum]
    refine sum_congr ?_ fun z _ => ?_
    · congr 1
      all_goals first | rfl | exact max_max_max_comm _ _ _ _
    · simp [Fin.prod_univ_four, Fin.prod_univ_three]
      ring
  simp only [QuantumGroup.spinSixJSymbol, hfl]
  rw [hexp, swap (d / 2) (b / 2) (f / 2), rot (d / 2) (e / 2) (c / 2), step]
  ring

/-- Characterisation (`qt-not-residue-modulo-n`): for `N ≥ 1`, the residue `res(x) = Int.emod x N`
is `N - 1` at `x = -1` and `0` at `x = N`, the values of the residue in `{0, …, N - 1}`. The
truncated remainder `Int.tmod` and the balanced residue `Int.bmod` give `-1` at `x = -1` when
`N ≥ 3`, and a residue read in `{1, …, N}` gives `N` at `x = N`.
Catalogue: qt-not-residue-modulo-n. -/
theorem emod_neg_one_and_emod_self (N : ℕ) (hN : 1 ≤ N) :
    Int.emod (-1) N = (N : ℤ) - 1 ∧ Int.emod N N = 0 := by
  show (-1 : ℤ) % (N : ℤ) = (N : ℤ) - 1 ∧ (N : ℤ) % (N : ℤ) = 0
  refine ⟨?_, Int.emod_self⟩
  rw [show (-1 : ℤ) = ((N : ℤ) - 1) + (-1) * (N : ℤ) by ring, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt] <;> omega

/-- The generators of `U_q(sl(2, ℂ))` satisfy the relations of the presentation: `K` and `K⁻¹`
are mutually inverse, `K X = s X K`, `K Y = s⁻¹ Y K` and
`(s - s⁻¹) (X Y - Y X) = K² - K⁻²`, with `s = exp(π√-1/N)`. -/
theorem uqAtRoot_relations (N : ℕ) :
    UqAtRoot.gen N .kHalf * UqAtRoot.gen N .kHalfInv = 1 ∧
      UqAtRoot.gen N .kHalfInv * UqAtRoot.gen N .kHalf = 1 ∧
      UqAtRoot.gen N .kHalf * UqAtRoot.gen N .E =
        (halfRoot N : ℂ) • (UqAtRoot.gen N .E * UqAtRoot.gen N .kHalf) ∧
      UqAtRoot.gen N .kHalf * UqAtRoot.gen N .F =
        (halfRoot N : ℂ)⁻¹ • (UqAtRoot.gen N .F * UqAtRoot.gen N .kHalf) ∧
      ((halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹) •
          (UqAtRoot.gen N .E * UqAtRoot.gen N .F - UqAtRoot.gen N .F * UqAtRoot.gen N .E) =
        UqAtRoot.gen N .kHalf ^ 2 - UqAtRoot.gen N .kHalfInv ^ 2 := by
  have rel {a b} (h : HalfRel (halfRoot N) a b) := RingQuot.mkAlgHom_rel ℂ h
  have h1 := rel .kHalf_mul_inv
  have h2 := rel .inv_mul_kHalf
  have hE := rel .E_kHalf
  have hF := rel .F_kHalf
  have hEF := rel .E_F
  simp only [map_mul, map_smul, map_one, map_sub, map_pow] at h1 h2 hE hF hEF
  have hs : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · change UqTilde.gen _ .E * UqTilde.gen _ .kHalf =
      _ • (UqTilde.gen _ .kHalf * UqTilde.gen _ .E) at hE
    change UqTilde.gen _ .kHalf * UqTilde.gen _ .E =
      _ • (UqTilde.gen _ .E * UqTilde.gen _ .kHalf)
    rw [hE, smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ hs, one_smul]
  · change UqTilde.gen _ .F * UqTilde.gen _ .kHalf =
      _ • (UqTilde.gen _ .kHalf * UqTilde.gen _ .F) at hF
    change UqTilde.gen _ .kHalf * UqTilde.gen _ .F =
      _ • (UqTilde.gen _ .F * UqTilde.gen _ .kHalf)
    rw [hF, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · rw [Units.val_inv_eq_inv_val] at hEF
    exact hEF

/-- The universal property of the presentation: elements `K`, `K'`, `X`, `Y` of a `ℂ`-algebra
that satisfy the relations of `U_q(sl(2, ℂ))` at `s = exp(π√-1/N)` are the images of the
generators under an algebra map from `UqAtRoot N`. So `UqAtRoot N` has no relation beyond the
listed ones. -/
theorem uqAtRoot_lift (N : ℕ) (B : Type) [Ring B] [Algebra ℂ B] (K K' X Y : B)
    (h₁ : K * K' = 1) (h₂ : K' * K = 1) (h₃ : K * X = (halfRoot N : ℂ) • (X * K))
    (h₄ : K * Y = (halfRoot N : ℂ)⁻¹ • (Y * K))
    (h₅ : ((halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹) • (X * Y - Y * X) = K ^ 2 - K' ^ 2) :
    ∃ ρ : UqAtRoot N →ₐ[ℂ] B, ρ (UqAtRoot.gen N .kHalf) = K ∧
      ρ (UqAtRoot.gen N .kHalfInv) = K' ∧ ρ (UqAtRoot.gen N .E) = X ∧
      ρ (UqAtRoot.gen N .F) = Y := by
  have hs : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  let f : HalfLetter → B := fun
    | .E => X
    | .F => Y
    | .kHalf => K
    | .kHalfInv => K'
  refine ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ f, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b h
    cases h with
    | kHalf_mul_inv => simpa [f] using h₁
    | inv_mul_kHalf => simpa [f] using h₂
    | E_kHalf =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f, Units.val_inv_eq_inv_val]
      rw [h₃, smul_smul, inv_mul_cancel₀ hs, one_smul]
    | F_kHalf =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f]
      rw [h₄, smul_smul, mul_inv_cancel₀ hs, one_smul]
    | E_F =>
      simp only [map_mul, map_smul, map_sub, map_pow, FreeAlgebra.lift_ι_apply, f,
        Units.val_inv_eq_inv_val]
      exact h₅
  all_goals
    change RingQuot.liftAlgHom ℂ _ (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ _)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The four generators generate `UqAtRoot N`: two algebra maps out of it that agree on them
are equal. -/
theorem uqAtRoot_hom_ext (N : ℕ) (B : Type) [Ring B] [Algebra ℂ B] (ρ σ : UqAtRoot N →ₐ[ℂ] B)
    (h : ∀ g, ρ (UqAtRoot.gen N g) = σ (UqAtRoot.gen N g)) : ρ = σ :=
  RingQuot.ringQuot_ext' ℂ ρ σ (FreeAlgebra.hom_ext (funext h))

/-- The relation `K X = s X K` as an equality of classes of words. -/
theorem uqAtRoot_mk_kHalf_mul_E (N : ℕ) :
    UqAtRoot.mk N (FreeAlgebra.ι ℂ .kHalf * FreeAlgebra.ι ℂ .E) =
      UqAtRoot.mk N ((halfRoot N : ℂ) • (FreeAlgebra.ι ℂ .E * FreeAlgebra.ι ℂ .kHalf)) := by
  have h := (uqAtRoot_relations N).2.2.1
  simp only [UqAtRoot.mk, map_mul, map_smul]
  exact h

/-- Two words with the same class in `UqAtRoot N` take the same value at every family of
elements of a `ℂ`-algebra satisfying the relations at `s = exp(π√-1/N)`; with
`uqAtRoot_relations` this fixes which words are identified. -/
theorem uqAtRoot_mk_eq_imp (N : ℕ) (B : Type) [Ring B] [Algebra ℂ B] (f : HalfLetter → B)
    (h₁ : f .kHalf * f .kHalfInv = 1) (h₂ : f .kHalfInv * f .kHalf = 1)
    (h₃ : f .kHalf * f .E = (halfRoot N : ℂ) • (f .E * f .kHalf))
    (h₄ : f .kHalf * f .F = (halfRoot N : ℂ)⁻¹ • (f .F * f .kHalf))
    (h₅ : ((halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹) • (f .E * f .F - f .F * f .E) =
      f .kHalf ^ 2 - f .kHalfInv ^ 2)
    (a b : FreeAlgebra ℂ HalfLetter) (h : UqAtRoot.mk N a = UqAtRoot.mk N b) :
    FreeAlgebra.lift ℂ f a = FreeAlgebra.lift ℂ f b := by
  obtain ⟨ρ, hK, hK', hX, hY⟩ := uqAtRoot_lift N B _ _ _ _ h₁ h₂ h₃ h₄ h₅
  have hρ : ρ.comp (RingQuot.mkAlgHom ℂ _) = FreeAlgebra.lift ℂ f := by
    refine FreeAlgebra.hom_ext (funext fun g => ?_)
    simp only [Function.comp_apply, AlgHom.coe_comp, FreeAlgebra.lift_ι_apply]
    cases g
    · exact hX
    · exact hY
    · exact hK
    · exact hK'
  rw [← hρ]
  exact congrArg ρ h

/-- For `N ≥ 2` the number `s = exp(π√-1/N)` lies in the open upper half-plane. -/
theorem halfRoot_im_pos (N : ℕ) (hN : 2 ≤ N) : 0 < (halfRoot N : ℂ).im := by
  rw [show (halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl]
  have h : (1 * (Real.pi : ℂ) * Complex.I / N) = ((Real.pi / N : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  rw [h, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hN')

/-- The value at `N = 3`: `s = exp(π√-1/3) = 1/2 + (√3/2)√-1`. -/
theorem halfRoot_three : (halfRoot 3 : ℂ) = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  rw [show (halfRoot 3 : ℂ) = Complex.exp (1 * Real.pi * Complex.I / (3 : ℕ)) from rfl]
  have h : (1 * (Real.pi : ℂ) * Complex.I / (3 : ℕ)) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast
  ring

/-- For `N ≥ 2` the number `s - s⁻¹` is not zero, so that the relation
`(s - s⁻¹) (X Y - Y X) = K² - K⁻²` may be divided by it. -/
theorem halfRoot_sub_inv_ne_zero (N : ℕ) (hN : 2 ≤ N) :
    (halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹ ≠ 0 := by
  intro h
  have hs : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : ((halfRoot N : ℂ) - 1) * ((halfRoot N : ℂ) + 1) = 0 := by
    have h3 : (halfRoot N : ℂ) * ((halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹) = 0 := by
      rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hs] at h3
    linear_combination h3
  have him := halfRoot_im_pos N hN
  rcases mul_eq_zero.1 h2 with h1 | h1
  · rw [sub_eq_zero.1 h1, Complex.one_im] at him
    exact lt_irrefl _ him
  · rw [eq_neg_of_add_eq_zero_left h1, Complex.neg_im, Complex.one_im, neg_zero] at him
    exact lt_irrefl _ him

/-- The commutator relation of `U_q(sl(2, ℂ))` in the divided form: for `N ≥ 2`,
`X Y - Y X = (K² - K⁻²) / (s - s⁻¹)` with `s = exp(π√-1/N)`. -/
theorem uqAtRoot_commutator (N : ℕ) (hN : 2 ≤ N) :
    UqAtRoot.gen N .E * UqAtRoot.gen N .F - UqAtRoot.gen N .F * UqAtRoot.gen N .E =
      ((halfRoot N : ℂ) - (halfRoot N : ℂ)⁻¹)⁻¹ •
        (UqAtRoot.gen N .kHalf ^ 2 - UqAtRoot.gen N .kHalfInv ^ 2) := by
  rw [← (uqAtRoot_relations N).2.2.2.2, smul_smul,
    inv_mul_cancel₀ (halfRoot_sub_inv_ne_zero N hN), one_smul]

end ColoredJones.RootOfUnity.Sanity
