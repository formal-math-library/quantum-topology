/-
Highest weight representations of the unrolled quantum group of `sl(2)` by explicit matrices.
-/
import Canon.QuantumGroup.UnrolledWeight
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.Lemmas.CGP.Scalars
import Canon.Lemmas.QuantumGroup.Eigenbasis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Highest weight representations of `U_q^H sl(2)` at `q = exp (π i / r)`

For a complex number `lam` and a size `n` the matrices

* `H = diag (lam - 2 j)`, `K = diag (q ^ (lam - 2 j))`, `K⁻¹ = diag (q ^ (-(lam - 2 j)))`,
* `F v_j = v_(j+1)` (and `F v_(n-1) = 0`),
* `E v_j = c_j v_(j-1)` with `c_j = {j}{lam + 1 - j} / {1}²` (and `E v_0 = 0`)

in the basis `v_0, …, v_(n-1)` satisfy the relations of the unrolled quantum group as soon as
`c_n = 0`. This gives a representation `highestWeightRep r n lam h` on `Fin n → ℂ`, generated
by the vector `v_0 = Pi.single 0 1` of weight `lam`, which `E` kills. For `n ≤ r` it is a weight
module on which `E ^ r` and `F ^ r` vanish (`isWeightModule_highestWeightRep`), homogeneous of
degree the class of `lam` modulo `2ℤ` (`hasDegree_highestWeightRep`).

The file starts with two facts on matrices: the powers of a strictly triangular matrix of size
`n` vanish from the `n`-th on, and a sum over `Fin n` with a single term picked out by the value
of the index.
-/

open Matrix

/-- A sum over `Fin n` whose terms vanish unless the index has the value `a` is the term at `a`,
or zero when `a` is out of range. -/
theorem Fin.sum_ite_val_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) (a : ℕ) :
    ∑ k : Fin n, (if (k : ℕ) = a then f k else 0) = if h : a < n then f ⟨a, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a, h⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (Fin.ext hb')
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro hk
    exact h (hk ▸ k.2)

namespace Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Powers of a strictly upper triangular matrix move away from the diagonal: the entry `(i, j)`
of `M ^ m` vanishes unless `i + m ≤ j`. -/
theorem pow_apply_eq_zero_of_strictUpper (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, (j : ℕ) ≤ i → M i j = 0) (m : ℕ) (i j : Fin n)
    (h : (j : ℕ) < i + m) : (M ^ m) i j = 0 := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    omega
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (k : ℕ) < i + m
    · rw [ih k hk, zero_mul]
    · rw [hM k j (by omega), mul_zero]

/-- The `m`-th power of a strictly upper triangular matrix of size `n ≤ m` is zero. -/
theorem pow_eq_zero_of_strictUpper (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, (j : ℕ) ≤ i → M i j = 0) {m : ℕ} (hm : n ≤ m) : M ^ m = 0 := by
  ext i j
  exact pow_apply_eq_zero_of_strictUpper M hM m i j (by omega)

/-- The `m`-th power of a strictly lower triangular matrix of size `n ≤ m` is zero. -/
theorem pow_eq_zero_of_strictLower (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, (i : ℕ) ≤ j → M i j = 0) {m : ℕ} (hm : n ≤ m) : M ^ m = 0 := by
  have h := pow_eq_zero_of_strictUpper Mᵀ (fun i j hij => hM j i hij) hm
  rw [← Matrix.transpose_pow] at h
  exact Matrix.transpose_eq_zero.mp h

end Matrix

namespace QuantumGroup

namespace UnrolledSl2

variable (r n : ℕ) (lam : ℂ)

/-- The coefficient `c_i = {i}{lam + 1 - i} / {1}²` of the action of `E` on the `i`-th basis
vector of a highest weight module of highest weight `lam`. -/
noncomputable def hwCoeff (i : ℕ) : ℂ :=
  CGP.qBrace r i * CGP.qBrace r (lam + 1 - i) / CGP.qBrace r 1 ^ 2

/-- The matrix of `E` on a highest weight module: `E v_j = c_j v_(j-1)`. -/
noncomputable def hwE : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then hwCoeff r lam j else 0

/-- The matrix of `F` on a highest weight module: `F v_j = v_(j+1)`. -/
def hwF : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else 0

/-- The matrix of `H` on a highest weight module: `H v_j = (lam - 2 j) v_j`. -/
def hwH : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j => lam - 2 * (j : ℕ)

/-- The matrix of `K` on a highest weight module: `K v_j = q ^ (lam - 2 j) v_j`. -/
noncomputable def hwK : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j => CGP.qPow r (lam - 2 * (j : ℕ))

/-- The matrix of `K⁻¹` on a highest weight module: `K⁻¹ v_j = q ^ (-(lam - 2 j)) v_j`. -/
noncomputable def hwKinv : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j => CGP.qPow r (-(lam - 2 * (j : ℕ)))

/-- `c_0 = 0`. -/
theorem hwCoeff_zero : hwCoeff r lam 0 = 0 := by
  simp [hwCoeff, CGP.qBrace]

/-- `c_r = 0` at level `r`, whatever the highest weight. -/
theorem hwCoeff_cast_self : hwCoeff r lam r = 0 := by
  have h : CGP.qBrace r r = 0 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [CGP.qBrace]
    · exact CGP.qBrace_cast_self hr.ne'
  rw [hwCoeff, h, zero_mul, zero_div]

/-- `c_(i+1) = 0` when the highest weight is `i`. -/
theorem hwCoeff_natCast_succ (i : ℕ) : hwCoeff r i (i + 1) = 0 := by
  have h : (i : ℂ) + 1 - ((i + 1 : ℕ) : ℂ) = 0 := by push_cast; ring
  rw [hwCoeff, h]
  simp [CGP.qBrace]

/-- `c_1 = 0` when the highest weight is an integer multiple of `r`. -/
theorem hwCoeff_intCast_mul_one {r : ℕ} (hr : r ≠ 0) (k : ℤ) : hwCoeff r (k * r) 1 = 0 := by
  have h : (k : ℂ) * r + 1 - ((1 : ℕ) : ℂ) = k * r := by push_cast; ring
  rw [hwCoeff, h, CGP.qBrace_intCast_mul_cast_self hr, mul_zero, zero_div]

/-- The recursion `c_(i+1) - c_i = (q - q⁻¹)⁻¹ (q ^ (lam - 2i) - q ^ (-(lam - 2i)))`. -/
theorem hwCoeff_succ_sub (i : ℕ) :
    hwCoeff r lam (i + 1) - hwCoeff r lam i =
      ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ *
        (CGP.qPow r (lam - 2 * i) - CGP.qPow r (-(lam - 2 * i))) := by
  have h1 : (rootQ r : ℂ) - (rootQ r : ℂ)⁻¹ = CGP.qBrace r 1 := by
    change CGP.qPow r 1 - (CGP.qPow r 1)⁻¹ = _
    rw [← CGP.qPow_neg_eq_inv]
    rfl
  have h2 := CGP.qBrace_succ_mul_sub r lam (i : ℂ)
  rw [h1]
  unfold hwCoeff
  rw [div_sub_div_same]
  have h3 : lam + 1 - ((i + 1 : ℕ) : ℂ) = lam - i := by push_cast; ring
  rw [h3, Nat.cast_succ, h2]
  change _ = (CGP.qBrace r 1)⁻¹ * CGP.qBrace r (lam - 2 * i)
  by_cases h0 : CGP.qBrace r 1 = 0
  · simp [h0]
  · field_simp

/-- `H K = K H` for the matrices of a highest weight module. -/
theorem hwH_mul_hwK : hwH n lam * hwK r n lam = hwK r n lam * hwH n lam := by
  simp only [hwH, hwK, Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  ring

/-- `H K⁻¹ = K⁻¹ H` for the matrices of a highest weight module. -/
theorem hwH_mul_hwKinv : hwH n lam * hwKinv r n lam = hwKinv r n lam * hwH n lam := by
  simp only [hwH, hwKinv, Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  ring

/-- `H E - E H = 2 E` for the matrices of a highest weight module. -/
theorem hwH_mul_hwE_sub :
    hwH n lam * hwE r n lam - hwE r n lam * hwH n lam = (2 : ℂ) • hwE r n lam := by
  ext i j
  simp only [hwH, hwE, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
    push_cast
    ring
  · ring

/-- `H F - F H = -2 F` for the matrices of a highest weight module. -/
theorem hwH_mul_hwF_sub : hwH n lam * hwF n - hwF n * hwH n lam = (-2 : ℂ) • hwF n := by
  ext i j
  simp only [hwH, hwF, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
    push_cast
    ring
  · ring

/-- `K K⁻¹ = 1` for the matrices of a highest weight module. -/
theorem hwK_mul_hwKinv : hwK r n lam * hwKinv r n lam = 1 := by
  simp only [hwK, hwKinv, Matrix.diagonal_mul_diagonal, CGP.qPow_mul_qPow_neg]
  exact Matrix.diagonal_one

/-- `K⁻¹ K = 1` for the matrices of a highest weight module. -/
theorem hwKinv_mul_hwK : hwKinv r n lam * hwK r n lam = 1 := by
  simp only [hwK, hwKinv, Matrix.diagonal_mul_diagonal, CGP.qPow_neg_mul_qPow]
  exact Matrix.diagonal_one

/-- `K E K⁻¹ = q² E` for the matrices of a highest weight module. -/
theorem hwK_mul_hwE_mul_hwKinv :
    hwK r n lam * hwE r n lam * hwKinv r n lam = ((rootQ r : ℂ) ^ 2) • hwE r n lam := by
  ext i j
  simp only [hwK, hwKinv, hwE, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · have h2 : CGP.qPow r (lam - 2 * (i : ℕ)) * CGP.qPow r (-(lam - 2 * (j : ℕ))) =
        (rootQ r : ℂ) ^ 2 := by
      rw [CGP.qPow_mul_qPow, h]
      change _ = CGP.qPow r 1 ^ 2
      rw [← CGP.qPow_natCast_eq_pow]
      congr 1
      push_cast
      ring
    rw [← h2]
    ring
  · ring

/-- `K F K⁻¹ = q⁻² F` for the matrices of a highest weight module. -/
theorem hwK_mul_hwF_mul_hwKinv :
    hwK r n lam * hwF n * hwKinv r n lam = ((rootQ r : ℂ)⁻¹ ^ 2) • hwF n := by
  ext i j
  simp only [hwK, hwKinv, hwF, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · have h2 : CGP.qPow r (lam - 2 * (i : ℕ)) * CGP.qPow r (-(lam - 2 * (j : ℕ))) =
        (rootQ r : ℂ)⁻¹ ^ 2 := by
      rw [CGP.qPow_mul_qPow, h]
      change _ = (CGP.qPow r 1)⁻¹ ^ 2
      rw [inv_pow, ← CGP.qPow_natCast_eq_pow, ← CGP.qPow_neg_eq_inv]
      congr 1
      push_cast
      ring
    rw [← h2]
    ring
  · ring

/-- `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)` for the matrices of a highest weight module, when
`c_n = 0`. -/
theorem hwE_mul_hwF_sub (h : hwCoeff r lam n = 0) :
    hwE r n lam * hwF n - hwF n * hwE r n lam =
      ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (hwK r n lam - hwKinv r n lam) := by
  ext i j
  have hEF : (hwE r n lam * hwF n) i j = if i = j then hwCoeff r lam (i + 1) else 0 := by
    simp only [hwE, hwF, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul,
      Fin.sum_ite_val_eq]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one]
      split_ifs with hi
      · rfl
      · have hn : (i : ℕ) + 1 = n := by have := i.2; omega
        rw [hn, h]
    · have hij' : ¬ ((i : ℕ) + 1 = j + 1) := fun h' => hij (Fin.ext (by omega))
      rw [if_neg hij]
      simp only [if_neg hij', mul_zero, dite_eq_ite, ite_self]
  have hFE : (hwF n * hwE r n lam) i j = if i = j then hwCoeff r lam i else 0 := by
    simp only [hwE, hwF, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, one_mul]
    obtain ⟨i, hi⟩ := i
    rcases i with _ | m
    · have h0 : ∀ k : Fin n, ¬ (0 = (k : ℕ) + 1) := fun k => by omega
      simp only [h0, if_false, Finset.sum_const_zero]
      split_ifs with h1
      · exact (hwCoeff_zero r lam).symm
      · rfl
    · have hk : ∀ k : Fin n, (m + 1 = (k : ℕ) + 1) ↔ (k : ℕ) = m := fun k => by omega
      simp only [hk, Fin.sum_ite_val_eq]
      rw [dif_pos (by omega)]
      by_cases hj : (j : ℕ) = m + 1
      · have hj' : (⟨m + 1, hi⟩ : Fin n) = j := Fin.ext hj.symm
        simp [hj, hj']
      · have hj' : ¬ ((⟨m + 1, hi⟩ : Fin n) = j) := fun h' => hj (by rw [← h'])
        simp [hj, hj']
  rw [Matrix.sub_apply, hEF, hFE]
  simp only [hwK, hwKinv, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, Matrix.diagonal_apply_eq]
    exact hwCoeff_succ_sub r lam i
  · simp [hij]

/-- The highest weight representation of size `n` and highest weight `lam`, by matrices. -/
noncomputable def hwMatrixRep (h : hwCoeff r lam n = 0) :
    UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  lift (hwE r n lam) (hwF n) (hwK r n lam) (hwKinv r n lam) (hwH n lam)
    (hwH_mul_hwK r n lam) (hwH_mul_hwKinv r n lam) (hwH_mul_hwE_sub r n lam)
    (hwH_mul_hwF_sub n lam) (hwK_mul_hwKinv r n lam) (hwKinv_mul_hwK r n lam)
    (hwK_mul_hwE_mul_hwKinv r n lam) (hwK_mul_hwF_mul_hwKinv r n lam)
    (hwE_mul_hwF_sub r n lam h)

/-- The highest weight representation of dimension `n` and highest weight `lam` of the unrolled
quantum group at `q = exp (π i / r)`: the space `Fin n → ℂ` with basis `v_0, …, v_(n-1)`, on
which `H v_j = (lam - 2 j) v_j`, `K v_j = q ^ (lam - 2 j) v_j`, `F v_j = v_(j+1)` and
`E v_j = ({j}{lam + 1 - j} / {1}²) v_(j-1)`. It exists when `{n}{lam + 1 - n} / {1}² = 0`. -/
noncomputable abbrev highestWeightRep (h : hwCoeff r lam n = 0) :
    Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) where
  V := Fin n → ℂ
  ρ := (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
    (hwMatrixRep r n lam h)

variable {r n lam}

section Action

variable (h : hwCoeff r lam n = 0)

/-- `E` acts by the matrix `hwE`. -/
theorem highestWeightRep_E : (highestWeightRep r n lam h).ρ E = Matrix.toLin' (hwE r n lam) := by
  change Matrix.toLinAlgEquiv' (hwMatrixRep r n lam h E) = _
  rw [hwMatrixRep, lift_E]
  rfl

/-- `F` acts by the matrix `hwF`. -/
theorem highestWeightRep_F : (highestWeightRep r n lam h).ρ F = Matrix.toLin' (hwF n) := by
  change Matrix.toLinAlgEquiv' (hwMatrixRep r n lam h F) = _
  rw [hwMatrixRep, lift_F]
  rfl

/-- `H` acts by the matrix `hwH`. -/
theorem highestWeightRep_H : (highestWeightRep r n lam h).ρ H = Matrix.toLin' (hwH n lam) := by
  change Matrix.toLinAlgEquiv' (hwMatrixRep r n lam h H) = _
  rw [hwMatrixRep, lift_H]
  rfl

/-- `K` acts by the matrix `hwK`. -/
theorem highestWeightRep_K : (highestWeightRep r n lam h).ρ K = Matrix.toLin' (hwK r n lam) := by
  change Matrix.toLinAlgEquiv' (hwMatrixRep r n lam h K) = _
  rw [hwMatrixRep, lift_K]
  rfl

/-- `K⁻¹` acts by the matrix `hwKinv`. -/
theorem highestWeightRep_Kinv :
    (highestWeightRep r n lam h).ρ Kinv = Matrix.toLin' (hwKinv r n lam) := by
  change Matrix.toLinAlgEquiv' (hwMatrixRep r n lam h Kinv) = _
  rw [hwMatrixRep, lift_Kinv]
  rfl

/-- The action through the matrices. -/
theorem highestWeightRep_apply (x : UnrolledSl2 ℂ (rootQ r)) :
    (highestWeightRep r n lam h).ρ x = Matrix.toLin' (hwMatrixRep r n lam h x) := rfl

/-- `H v_j = (lam - 2 j) v_j`. -/
theorem highestWeightRep_H_single (j : Fin n) :
    (highestWeightRep r n lam h).ρ H (Pi.single j 1) =
      (lam - 2 * (j : ℕ)) • (Pi.single j 1 : Fin n → ℂ) := by
  rw [highestWeightRep_H, Matrix.toLin'_apply, hwH, Matrix.diagonal_mulVec_single, mul_one]
  ext k
  simp [Pi.single_apply]

/-- `K v_j = q ^ (lam - 2 j) v_j`. -/
theorem highestWeightRep_K_single (j : Fin n) :
    (highestWeightRep r n lam h).ρ K (Pi.single j 1) =
      CGP.qPow r (lam - 2 * (j : ℕ)) • (Pi.single j 1 : Fin n → ℂ) := by
  rw [highestWeightRep_K, Matrix.toLin'_apply, hwK, Matrix.diagonal_mulVec_single, mul_one]
  ext k
  simp [Pi.single_apply]

/-- `F v_i = v_(i+1)` for `i + 1 < n`. -/
theorem highestWeightRep_F_single {i : ℕ} (hi : i + 1 < n) :
    (highestWeightRep r n lam h).ρ F (Pi.single ⟨i, Nat.lt_of_succ_lt hi⟩ 1) =
      (Pi.single ⟨i + 1, hi⟩ 1 : Fin n → ℂ) := by
  rw [highestWeightRep_F, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext k
  simp [hwF, Pi.single_apply, Fin.ext_iff]

/-- `F` kills the last basis vector `v_(n-1)`. -/
theorem highestWeightRep_F_single_last {i : ℕ} (hi : i + 1 = n) :
    (highestWeightRep r n lam h).ρ F (Pi.single ⟨i, by omega⟩ 1) = 0 := by
  rw [highestWeightRep_F, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext k
  have hk := k.2
  have hne : ¬ ((k : ℕ) = i + 1) := by omega
  simp only [hwF, Matrix.col_apply, Matrix.of_apply, if_neg hne]
  rfl

/-- `E v_(i+1) = c_(i+1) v_i`. -/
theorem highestWeightRep_E_single_succ {i : ℕ} (hi : i + 1 < n) :
    (highestWeightRep r n lam h).ρ E (Pi.single ⟨i + 1, hi⟩ 1) =
      hwCoeff r lam (i + 1) • (Pi.single ⟨i, Nat.lt_of_succ_lt hi⟩ 1 : Fin n → ℂ) := by
  rw [highestWeightRep_E, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext k
  simp [hwE, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- `E` kills the first basis vector `v_0`: it is a highest weight vector. -/
theorem highestWeightRep_E_single_zero (hn : 0 < n) :
    (highestWeightRep r n lam h).ρ E (Pi.single ⟨0, hn⟩ 1) = 0 := by
  rw [highestWeightRep_E, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext k
  simp only [hwE, Matrix.col_apply, Matrix.of_apply]
  rw [if_neg (by omega)]
  rfl

/-- A highest weight representation of dimension `n ≤ r` is a weight module on which `E ^ r`
and `F ^ r` vanish. -/
theorem isWeightModule_highestWeightRep (hn : n ≤ r) :
    isWeightModule r (highestWeightRep r n lam h) := by
  have hH : ∀ j : Fin n, (highestWeightRep r n lam h).ρ H (Pi.basisFun ℂ (Fin n) j) =
      (lam - 2 * (j : ℕ)) • Pi.basisFun ℂ (Fin n) j := fun j => by
    rw [Pi.basisFun_apply]
    exact highestWeightRep_H_single h j
  have hK : ∀ j : Fin n, (highestWeightRep r n lam h).ρ K (Pi.basisFun ℂ (Fin n) j) =
      CGP.qPow r (lam - 2 * (j : ℕ)) • Pi.basisFun ℂ (Fin n) j := fun j => by
    rw [Pi.basisFun_apply]
    exact highestWeightRep_K_single h j
  refine ⟨Module.End.iSup_eigenspace_eq_top_of_basis _ (Pi.basisFun ℂ (Fin n)) _ hH,
    fun μ v hv => Module.End.apply_eq_smul_of_basis _ _ (Pi.basisFun ℂ (Fin n)) _ (CGP.qPow r)
      hH hK μ v hv, ?_, ?_⟩
  · rw [← map_pow, highestWeightRep_apply, map_pow, hwMatrixRep, lift_E,
      Matrix.pow_eq_zero_of_strictUpper _ _ hn, map_zero]
    intro i j hij
    simp only [hwE, Matrix.of_apply]
    rw [if_neg]
    omega
  · rw [← map_pow, highestWeightRep_apply, map_pow, hwMatrixRep, lift_F,
      Matrix.pow_eq_zero_of_strictLower _ _ hn, map_zero]
    intro i j hij
    simp only [hwF, Matrix.of_apply]
    rw [if_neg]
    omega

/-- The weights of a highest weight representation of highest weight `lam` all lie in the class
of `lam` modulo `2ℤ`: it is homogeneous of that degree. -/
theorem hasDegree_highestWeightRep (hn : n ≤ r) :
    WeightModuleB.hasDegree r (lam : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      ⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hn⟩ := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv1 : (highestWeightRep r n lam h).ρ H v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hne
    exact hv.2 (funext fun j => not_not.mp fun hj => hne ⟨j, hj⟩)
  have h1 := congrFun hv1 j
  rw [highestWeightRep_H, Matrix.toLin'_apply, hwH, Matrix.mulVec_diagonal] at h1
  have h2 : lam - 2 * (j : ℕ) = μ := mul_right_cancel₀ hj h1
  rw [← h2, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(j : ℕ), ?_⟩
  simp
  ring

end Action

end UnrolledSl2

end QuantumGroup
