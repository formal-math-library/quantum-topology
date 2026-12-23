/-
Tests for the coefficients of the Turaev–Viro state sums.
-/
import Canon.TuraevViro.Coefficient
import Canon.TuraevViro.Admissible
import Canon.Lemmas.Checks.TuraevViro.BiedenharnElliott
import Canon.Lemmas.Checks.TuraevViro.SpinNetworks
import Canon.Lemmas.TuraevViro.KleinBundle.ColourSum
import Canon.Lemmas.TuraevViro.QNumber
import Canon.Lemmas.TuraevViro.Complement
import Canon.Lemmas.TuraevViro.RootOfUnity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the coefficients of the Turaev–Viro state sums

The trihedral and tetrahedral coefficients, the face symbol and the `6j`-symbol: their values at
small colours for every `A`, their values at `A = 2` in the rational numbers, the values at the
level `3` (a primitive sixth root of unity), their symmetries, what they become when one colour is
`0`, the factor by which the tetrahedral coefficient differs from the `6j`-symbol, and the
symmetries `i ↦ r - 2 - i` of the face symbol and of the `6j`-symbol at a root of unity.  At every
level the `6j`-symbols are orthogonal, and the coefficients satisfy the identity of Biedenharn and
Elliott, on which the invariance of the state sums rests.
-/

namespace TuraevViro.CoefficientSanity

open QuantumGroup

variable {K : Type*} [Field K]

/-! ### The quantum integer `[2]` at the level `3` -/

/-- At a primitive sixth root of unity `A`, that is at the level `3`, `[2] = -1`. -/
theorem qInt_two_of_isPrimitiveRoot_six {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    qInt (A ^ 2) 2 = (-1 : K) := by
  have h6 : (A : K) ^ 6 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  have h2 : (A : K) ^ 2 ≠ 1 := by
    intro h
    have : A ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
    have := (hA.pow_eq_one_iff_dvd 2).mp this
    omega
  have hx : ((A : K) ^ 2) ^ 2 + (A : K) ^ 2 + 1 = 0 := by
    have : ((A : K) ^ 2 - 1) * (((A : K) ^ 2) ^ 2 + (A : K) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h2
    · exact h
  have hinv : (((A ^ 2)⁻¹ : Kˣ) : K) = ((A : K) ^ 2) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h6)
  rw [qInt_two, hinv, Units.val_pow_eq_pow_val]
  linear_combination hx

/-! ### The trihedral coefficient -/

/-- The trihedral coefficient of `(0, 0, 0)` is `1`. -/
theorem theta_zero (A : Kˣ) : theta A 0 0 0 = 1 := by
  simp [theta]

/-- The trihedral coefficient of `(1, 1, 0)` is `-[2] = -(A² + A⁻²)`. -/
theorem theta_one_one_zero (A : Kˣ) :
    theta A 1 1 0 = -(((A ^ 2 : Kˣ) : K) + ((A ^ 2)⁻¹ : Kˣ)) := by
  simp [theta, qFactorial_two]

/-- The trihedral coefficient of `(i, i, 0)` is the value `(-1)^i [i + 1]` of a loop coloured
`i`. -/
theorem theta_loop (A : Kˣ) (i : ℕ) (h : qFactorial (A ^ 2) i ≠ (0 : K)) :
    theta A i i 0 = (-1) ^ i * qInt (A ^ 2) (i + 1) := by
  have h1 : (i + i + 0) / 2 = i := by omega
  have h2 : (i + i - 0) / 2 = i := by omega
  have h3 : (i + 0 - i) / 2 = 0 := by omega
  have h4 : (0 + i - i) / 2 = 0 := by omega
  simp only [theta, h1, h2, h3, h4, qFactorial_zero, qFactorial_succ]
  field_simp

/-- The trihedral coefficient does not depend on the order of the first two colours. -/
theorem theta_comm (A : Kˣ) (i j k : ℕ) : theta A i j k = theta A j i k := by
  unfold theta
  rw [show j + i + k = i + j + k by ring, show j + i - k = i + j - k by omega,
    show i + k - j = k + i - j by omega, show k + j - i = j + k - i by omega]
  ring

/-- The trihedral coefficient is invariant under cyclic permutation of the colours. -/
theorem theta_rotate (A : Kˣ) (i j k : ℕ) : theta A i j k = theta A j k i := by
  unfold theta
  rw [show j + k + i = i + j + k by ring]
  ring

/-- At `A = 2` in the rational numbers, where `[2] = 17/4`, the trihedral coefficient of
`(1, 1, 0)` is `-17/4`. -/
theorem theta_rat_one_one_zero : theta (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 = -17 / 4 := by
  simp [theta, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `A = 2` in the rational numbers the trihedral coefficient of `(0, 2, 2)` is the value
`[3] = 273/16` of a loop coloured `2`. -/
theorem theta_rat_zero_two_two : theta (Units.mk0 (2 : ℚ) two_ne_zero) 0 2 2 = 273 / 16 := by
  simp [theta, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `A = 2` in the rational numbers the trihedral coefficient of `(2, 2, 2)` is
`-[3][4]/[2]² = -70161/1088`. -/
theorem theta_rat_two_two_two :
    theta (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 2 = -70161 / 1088 := by
  simp [theta, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-! ### The face symbol -/

/-- The face symbol of `(0, 0, 0)` is `1`. -/
theorem faceSymbol_zero (A : Kˣ) : faceSymbol A 0 0 0 = 1 := by
  simp [faceSymbol]

/-- The face symbol of `(1, 1, 0)` is `-1/[2]`. -/
theorem faceSymbol_one_one_zero (A : Kˣ) :
    faceSymbol A 1 1 0 = -1 / (((A ^ 2 : Kˣ) : K) + ((A ^ 2)⁻¹ : Kˣ)) := by
  simp [faceSymbol, qFactorial_two]

/-- At the level `3` the face symbols of `(0, 0, 0)` and of `(1, 1, 0)` are `1` (Lemma A.2 of
the source). -/
theorem faceSymbol_level_three {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    faceSymbol A 0 0 0 = 1 ∧ faceSymbol A 1 1 0 = 1 := by
  have h := qInt_two_of_isPrimitiveRoot_six hA
  rw [qInt_two] at h
  refine ⟨faceSymbol_zero A, ?_⟩
  rw [faceSymbol_one_one_zero, h]
  norm_num

/-- The face symbol does not depend on the order of the first two colours. -/
theorem faceSymbol_comm (A : Kˣ) (i j k : ℕ) : faceSymbol A i j k = faceSymbol A j i k := by
  unfold faceSymbol
  rw [show j + i + k = i + j + k by ring, show j + i - k = i + j - k by omega,
    show i + k - j = k + i - j by omega, show k + j - i = j + k - i by omega]
  ring

/-- The face symbol is invariant under cyclic permutation of the colours. -/
theorem faceSymbol_rotate (A : Kˣ) (i j k : ℕ) : faceSymbol A i j k = faceSymbol A j k i := by
  unfold faceSymbol
  rw [show j + k + i = i + j + k by ring]
  ring

/-- The trihedral coefficient is the face symbol times `[s + 1]!² / ([i]! [j]! [k]!)`, where
`s = (i + j + k) / 2`. -/
theorem theta_eq_faceSymbol_mul (A : Kˣ) (i j k : ℕ)
    (h : qFactorial (A ^ 2) ((i + j + k) / 2 + 1) ≠ (0 : K)) :
    theta A i j k = faceSymbol A i j k * qFactorial (A ^ 2) ((i + j + k) / 2 + 1) ^ 2 /
      (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k) := by
  unfold theta faceSymbol
  field_simp

/-- At `A = 2` in the rational numbers the face symbol of `(1, 1, 0)` is `-1/[2] = -4/17`. -/
theorem faceSymbol_rat_one_one_zero :
    faceSymbol (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 = -4 / 17 := by
  simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `A = 2` in the rational numbers the face symbol of `(2, 2, 2)` is
`-1/[4]! = -4096/20276529`. -/
theorem faceSymbol_rat_two_two_two :
    faceSymbol (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 2 = -4096 / 20276529 := by
  simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- At a primitive `2r`-th root of unity `A`, `r` odd, the face symbol of an admissible triple does
not change when two of its colours are replaced by their complements `i ↦ r - 2 - i`
(Lemma A.3 (b) of the source). -/
theorem faceSymbol_reflect {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k : ℕ} (h : Admissible r i j k) :
    faceSymbol A (r - 2 - i) (r - 2 - j) k = faceSymbol A i j k := by
  obtain ⟨hi, hj, hk, h4, h5, h6, ⟨s, h7⟩, hs⟩ := h
  obtain ⟨t, rfl⟩ := hr
  have hq := qIntNeZero_of_isPrimitiveRoot_two_mul ⟨t, rfl⟩ hA
  have hv : (A ^ 2) ^ (2 * t + 1) = 1 := by rw [← pow_mul, hA.pow_eq_one]
  have h2 := val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (K := K) (show 3 ≤ 2 * t + 1 by omega)
    hA
  obtain ⟨a, rfl⟩ : ∃ a, i = a + (s - j) := ⟨s - k, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨s - (a + (s - j)), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = b + c := ⟨s - (a + b), by omega⟩
  have hc : s - (a + b) = c := by omega
  rw [hc] at *
  have e1 : (2 * t + 1 - 2 - (a + c) + (2 * t + 1 - 2 - (a + b)) + (b + c)) / 2 =
      2 * t + 1 - 2 - a := by omega
  have e2 : (2 * t + 1 - 2 - (a + c) + (2 * t + 1 - 2 - (a + b)) - (b + c)) / 2 =
      2 * t + 1 - 1 - (a + b + c + 1) := by omega
  have e3 : (2 * t + 1 - 2 - (a + b) + (b + c) - (2 * t + 1 - 2 - (a + c))) / 2 = c := by omega
  have e4 : (b + c + (2 * t + 1 - 2 - (a + c)) - (2 * t + 1 - 2 - (a + b))) / 2 = b := by omega
  have e5 : 2 * t + 1 - 2 - a + 1 = 2 * t + 1 - 1 - a := by omega
  have e6 : (a + c + (a + b) + (b + c)) / 2 = a + b + c := by omega
  have e7 : (a + c + (a + b) - (b + c)) / 2 = a := by omega
  have e8 : (a + b + (b + c) - (a + c)) / 2 = b := by omega
  have e9 : (b + c + (a + c) - (a + b)) / 2 = c := by omega
  have n1 := hq.qFactorial_ne_zero (show 2 * t + 1 - 1 - a < 2 * t + 1 by omega)
  have n2 := hq.qFactorial_ne_zero (show a + b + c + 1 < 2 * t + 1 by omega)
  have E1 := qFactorial_mul_qFactorial_sub_of_pow_eq_one (K := K) hv h2
    (show a < 2 * t + 1 by omega)
  have E2 := qFactorial_mul_qFactorial_sub_of_pow_eq_one (K := K) hv h2
    (show a + b + c + 1 < 2 * t + 1 by omega)
  have hsign : (-1 : K) ^ (2 * t + 1 - 2 - a) = -(-1) ^ a := by
    have h8 : (-1 : K) ^ (2 * t + 1 - 2 - a) * (-1) ^ a = -1 := by
      rw [← pow_add, show 2 * t + 1 - 2 - a + a = 2 * (t - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have h9 : ((-1 : K) ^ a) * (-1) ^ a = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (-1 : K) ^ a * h8 - (-1 : K) ^ (2 * t + 1 - 2 - a) * h9
  simp only [faceSymbol, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  rw [div_eq_div_iff n1 n2]
  linear_combination (-1 : K) ^ (2 * t + 1 - 2 - a) * qFactorial (A ^ 2) c *
      qFactorial (A ^ 2) b * E2 -
    (-1 : K) ^ (a + b + c) * qFactorial (A ^ 2) b * qFactorial (A ^ 2) c * E1 +
    qFactorial (A ^ 2) c * qFactorial (A ^ 2) b * (-1 : K) ^ (a + b + c + 1) *
      qFactorial (A ^ 2) (2 * t + 1 - 1) * hsign

/-! ### The `6j`-symbol -/

/-- The `6j`-symbol of `(0, 0, 0, 0, 0, 0)` is `1`. -/
theorem sixJ_zero (A : Kˣ) : sixJ A 0 0 0 0 0 0 = 1 := by
  simp [sixJ]

/-- The `6j`-symbol of `(0, 0, 0, 1, 1, 1)` is `-[2]`. -/
theorem sixJ_zero_one (A : Kˣ) :
    sixJ A 0 0 0 1 1 1 = -(((A ^ 2 : Kˣ) : K) + ((A ^ 2)⁻¹ : Kˣ)) := by
  simp [sixJ, qFactorial_two]

/-- The `6j`-symbol of `(1, 1, 0, 1, 1, 0)` is `-[2]`. -/
theorem sixJ_one_one_zero (A : Kˣ) :
    sixJ A 1 1 0 1 1 0 = -(((A ^ 2 : Kˣ) : K) + ((A ^ 2)⁻¹ : Kˣ)) := by
  simp [sixJ, qFactorial_two]

/-- At the level `3` the `6j`-symbols of `(0, 0, 0, 0, 0, 0)`, `(0, 0, 0, 1, 1, 1)` and
`(1, 1, 0, 1, 1, 0)` are `1` (Lemma A.2 of the source). -/
theorem sixJ_level_three {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    sixJ A 0 0 0 0 0 0 = 1 ∧ sixJ A 0 0 0 1 1 1 = 1 ∧ sixJ A 1 1 0 1 1 0 = 1 := by
  have h := qInt_two_of_isPrimitiveRoot_six hA
  rw [qInt_two] at h
  refine ⟨sixJ_zero A, ?_, ?_⟩
  · rw [sixJ_zero_one, h]; norm_num
  · rw [sixJ_one_one_zero, h]; norm_num

/-- The `6j`-symbol is unchanged when its first two columns are exchanged. -/
theorem sixJ_swap (A : Kˣ) (i j k l m n : ℕ) : sixJ A i j k l m n = sixJ A j i k m l n := by
  unfold sixJ
  simp only []
  rw [show j + i + k = i + j + k by ring, show j + i + m + l = i + j + l + m by ring,
    show k + m + l = k + l + m by ring, max_max_max_comm, min_right_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The `6j`-symbol is unchanged when its columns are permuted cyclically. -/
theorem sixJ_rotate (A : Kˣ) (i j k l m n : ℕ) : sixJ A i j k l m n = sixJ A j k i m n l := by
  unfold sixJ
  simp only []
  rw [show j + k + i = i + j + k by ring, show j + n + l = j + l + n by ring,
    show k + m + l = k + l + m by ring, show j + i + m + l = i + j + l + m by ring,
    show k + i + n + l = i + k + l + n by ring]
  have hmax : max (max ((i + j + k) / 2) ((i + m + n) / 2))
      (max ((j + l + n) / 2) ((k + l + m) / 2)) =
      max (max ((i + j + k) / 2) ((j + l + n) / 2)) (max ((k + l + m) / 2) ((i + m + n) / 2)) := by
    simp only [max_comm, max_left_comm]
  have hmin : min (min ((i + j + l + m) / 2) ((i + k + l + n) / 2)) ((j + k + m + n) / 2) =
      min (min ((j + k + m + n) / 2) ((i + j + l + m) / 2)) ((i + k + l + n) / 2) := by
    simp only [min_comm, min_left_comm]
  rw [hmax, hmin]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The `6j`-symbol is unchanged when the two rows are exchanged in its first two columns. -/
theorem sixJ_flip (A : Kˣ) (i j k l m n : ℕ) : sixJ A i j k l m n = sixJ A l m k i j n := by
  unfold sixJ
  simp only []
  rw [show l + m + k = k + l + m by ring, show l + j + n = j + l + n by ring,
    show m + i + n = i + m + n by ring, show k + i + j = i + j + k by ring,
    show l + m + i + j = i + j + l + m by ring, show l + k + i + n = i + k + l + n by ring,
    show m + k + j + n = j + k + m + n by ring]
  have hmax : max (max ((i + j + k) / 2) ((i + m + n) / 2))
      (max ((j + l + n) / 2) ((k + l + m) / 2)) =
      max (max ((k + l + m) / 2) ((j + l + n) / 2)) (max ((i + m + n) / 2) ((i + j + k) / 2)) := by
    simp only [max_comm, max_left_comm]
  rw [hmax]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- A `6j`-symbol with a colour `0` is the inverse of a face symbol. -/
theorem sixJ_zero_colour (A : Kˣ) {r i j k : ℕ} (h : Admissible r i j k) :
    sixJ A i j k 0 k j = (faceSymbol A i j k)⁻¹ := by
  obtain ⟨-, -, -, h4, h5, h6, h7, -⟩ := h
  rw [Nat.even_iff] at h7
  have e1 : (i + k + j) / 2 = (i + j + k) / 2 := by omega
  have e2 : (j + 0 + j) / 2 = j := by omega
  have e3 : (k + 0 + k) / 2 = k := by omega
  have e4 : (i + j + 0 + k) / 2 = (i + j + k) / 2 := by omega
  have e5 : (i + k + 0 + j) / 2 = (i + j + k) / 2 := by omega
  have e6 : (j + k + k + j) / 2 = j + k := by omega
  have e7 : max (max ((i + j + k) / 2) ((i + j + k) / 2)) (max j k) = (i + j + k) / 2 := by omega
  have e8 : min (min ((i + j + k) / 2) ((i + j + k) / 2)) (j + k) = (i + j + k) / 2 := by omega
  have e9 : (i + j + k) / 2 - j = (k + i - j) / 2 := by omega
  have e10 : (i + j + k) / 2 - k = (i + j - k) / 2 := by omega
  have e11 : j + k - (i + j + k) / 2 = (j + k - i) / 2 := by omega
  have hε : ((-1 : K) ^ ((i + j + k) / 2))⁻¹ = (-1) ^ ((i + j + k) / 2) := by
    rw [← inv_pow]; norm_num
  simp only [sixJ, faceSymbol, e1, e2, e3, e4, e5, e6, e7, e8, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, qFactorial_zero, e9, e10, e11, mul_one]
  rw [inv_div, div_eq_mul_inv, div_eq_mul_inv]
  simp only [mul_inv, hε, inv_one]
  ring

/-- At a primitive `2r`-th root of unity `A`, `r` odd, the `6j`-symbol of an admissible 6-tuple
does not change when the colours `l, m, n` are replaced by their complements `r - 2 - l`,
`r - 2 - m`, `r - 2 - n`, nor when `i, j, l, m` are replaced by theirs (Lemma A.3 (c) of the
source). -/
theorem sixJ_reflect {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k l m n : ℕ} (h1 : Admissible r i j k) (h2 : Admissible r i m n)
    (h3 : Admissible r j l n) (h4 : Admissible r k l m) :
    sixJ A i j k (r - 2 - l) (r - 2 - m) (r - 2 - n) = sixJ A i j k l m n ∧
      sixJ A (r - 2 - i) (r - 2 - j) k (r - 2 - l) (r - 2 - m) n = sixJ A i j k l m n := by
  have first := sixJ_sub_sub_sub hr hA h1 h2 h3 h4
  refine ⟨first, ?_⟩
  have hn : r - 2 - (r - 2 - n) = n := by
    have := h2.2.2.1
    omega
  have step := sixJ_sub_sub_sub hr hA h4.rotate.sub_sub h3.rotate.sub_sub.swap_right
    h2.rotate.sub_sub.swap_right h1.rotate.rotate
  rw [hn] at step
  rw [sixJ_flip A (r - 2 - i) (r - 2 - j) k (r - 2 - l) (r - 2 - m) n, step,
    ← sixJ_flip A i j k (r - 2 - l) (r - 2 - m) (r - 2 - n), first]

/-- At `A = 2` in the rational numbers the `6j`-symbol of `(0, 0, 0, 1, 1, 1)` is
`-[2] = -17/4`. -/
theorem sixJ_rat_zero_one : sixJ (Units.mk0 (2 : ℚ) two_ne_zero) 0 0 0 1 1 1 = -17 / 4 := by
  simp [sixJ, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `A = 2` in the rational numbers the `6j`-symbol of `(1, 2, 3, 1, 2, 1)`, whose four
faces `(1, 2, 3)`, `(1, 2, 1)`, `(2, 1, 1)`, `(3, 1, 2)` have half sums `3, 2, 2, 3`, is
`-[4]! = -20276529/4096`. -/
theorem sixJ_rat_asymmetric :
    sixJ (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 3 1 2 1 = -20276529 / 4096 := by
  simp [sixJ, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- At `A = 2` in the rational numbers the `6j`-symbol of `(2, 2, 2, 2, 2, 2)`, a sum of two
terms, is `[5]! - [4]! = [4]! ([5] - 1)`. -/
theorem sixJ_rat_two :
    sixJ (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 2 2 2 2 = 20276529 / 4096 * (69905 / 256 - 1) := by
  have h : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [sixJ, h, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-! ### The tetrahedral coefficient -/

/-- The tetrahedral coefficient of `(0, 0, 0, 0, 0, 0)` is `1`. -/
theorem tet_zero (A : Kˣ) : tet A 0 0 0 0 0 0 = 1 := by
  simp [tet, Fin.prod_univ_succ]

/-- A tetrahedral coefficient with a colour `0` is a trihedral coefficient: a tetrahedral network
with an edge coloured `0` is a theta network.  Here `(i, j, k)` is admissible at a level `r` at
which the quantum integers `[1], …, [r - 1]` do not vanish. -/
theorem tet_zero_colour {A : Kˣ} {r : ℕ}
    (hA : ∀ n : ℕ, 0 < n → n < r → qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) {i j k : ℕ}
    (h : Admissible r i j k) : tet A i j k 0 k j = theta A i j k := by
  have hA : QIntNeZero (A ^ 2) r := hA
  obtain ⟨hi, hj, hk, h4, h5, h6, h7, hs⟩ := h
  rw [Nat.even_iff] at h7
  have e1 : (i + k + j) / 2 = (i + j + k) / 2 := by omega
  have e2 : (j + 0 + j) / 2 = j := by omega
  have e3 : (k + 0 + k) / 2 = k := by omega
  have e4 : (i + j + 0 + k) / 2 = (i + j + k) / 2 := by omega
  have e5 : (i + k + 0 + j) / 2 = (i + j + k) / 2 := by omega
  have e6 : (j + k + k + j) / 2 = j + k := by omega
  have e7 : max (max ((i + j + k) / 2) ((i + j + k) / 2)) (max j k) = (i + j + k) / 2 := by omega
  have e8 : min (min ((i + j + k) / 2) ((i + j + k) / 2)) (j + k) = (i + j + k) / 2 := by omega
  have e9 : (i + j + k) / 2 - j = (k + i - j) / 2 := by omega
  have e10 : (i + j + k) / 2 - k = (i + j - k) / 2 := by omega
  have e11 : j + k - (i + j + k) / 2 = (j + k - i) / 2 := by omega
  have e12 : j + k - j = k := by omega
  have e13 : j + k - k = j := by omega
  have n1 := hA.qFactorial_ne_zero (show i < r by omega)
  have n2 := hA.qFactorial_ne_zero (show j < r by omega)
  have n3 := hA.qFactorial_ne_zero (show k < r by omega)
  have n4 := hA.qFactorial_ne_zero (show (k + i - j) / 2 < r by omega)
  have n5 := hA.qFactorial_ne_zero (show (i + j - k) / 2 < r by omega)
  have n6 := hA.qFactorial_ne_zero (show (j + k - i) / 2 < r by omega)
  simp only [tet, theta, e1, e2, e3, e4, e5, e6, e7, e8, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, qFactorial_zero, e9, e10, e11, e12, e13, mul_one,
    Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp

/-- At `A = 2` in the rational numbers the tetrahedral coefficient of `(2, 2, 0, 2, 2, 2)` is the
trihedral coefficient `-70161/1088` of `(2, 2, 2)`. -/
theorem tet_rat_two : tet (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 0 2 2 2 = -70161 / 1088 := by
  simp [tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ]
  norm_num

/-- At `A = 2` in the rational numbers the tetrahedral coefficient of `(1, 2, 3, 1, 2, 1)` is
`-[4] = -4369/64`. -/
theorem tet_rat_asymmetric :
    tet (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 3 1 2 1 = -4369 / 64 := by
  simp [tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ]
  norm_num

/-- The tetrahedral coefficient is the `6j`-symbol times the factor
`∏_{a,b} [Q_b - T_a]! / ([i]! [j]! [k]! [l]! [m]! [n]!)`, where `T₁, …, T₄` are the half sums of
the four faces and `Q₁, Q₂, Q₃` those of the three quadrilaterals. -/
theorem tet_eq_mul_sixJ (A : Kˣ) (i j k l m n : ℕ) :
    tet A i j k l m n =
      (∏ a : Fin 4, ∏ b : Fin 3, qFactorial (A ^ 2)
          (![(i + j + l + m) / 2, (i + k + l + n) / 2, (j + k + m + n) / 2] b -
            ![(i + j + k) / 2, (i + m + n) / 2, (j + l + n) / 2, (k + l + m) / 2] a)) /
        (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k *
          qFactorial (A ^ 2) l * qFactorial (A ^ 2) m * qFactorial (A ^ 2) n) *
      sixJ A i j k l m n :=
  rfl

/-- The tetrahedral coefficient is unchanged when its first two columns are exchanged. -/
theorem tet_swap (A : Kˣ) (i j k l m n : ℕ) : tet A i j k l m n = tet A j i k m l n := by
  rw [tet_eq_mul_sixJ, tet_eq_mul_sixJ, sixJ_swap A i j k l m n]
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show j + i + k = i + j + k by ring, show j + i + m + l = i + j + l + m by ring,
    show k + m + l = k + l + m by ring]
  ring

/-- The tetrahedral coefficient is unchanged when its columns are permuted cyclically. -/
theorem tet_rotate (A : Kˣ) (i j k l m n : ℕ) : tet A i j k l m n = tet A j k i m n l := by
  rw [tet_eq_mul_sixJ, tet_eq_mul_sixJ, sixJ_rotate A i j k l m n]
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show j + k + i = i + j + k by ring, show j + n + l = j + l + n by ring,
    show k + m + l = k + l + m by ring, show j + i + m + l = i + j + l + m by ring,
    show k + i + n + l = i + k + l + n by ring]
  ring

/-- The tetrahedral coefficient is unchanged when the two rows are exchanged in its first two
columns. -/
theorem tet_flip (A : Kˣ) (i j k l m n : ℕ) : tet A i j k l m n = tet A l m k i j n := by
  rw [tet_eq_mul_sixJ, tet_eq_mul_sixJ, sixJ_flip A i j k l m n]
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show l + m + k = k + l + m by ring, show l + j + n = j + l + n by ring,
    show m + i + n = i + m + n by ring, show k + i + j = i + j + k by ring,
    show l + m + i + j = i + j + l + m by ring, show l + k + i + n = i + k + l + n by ring,
    show m + k + j + n = j + k + m + n by ring]
  ring

/-! ### The identities behind the invariance of the state sums -/

section Level

open Finset

variable {A : Kˣ} {r : ℕ} (hA : ∀ n : ℕ, 0 < n → n < r → qInt (A ^ 2) (n : ℤ) ≠ (0 : K))

include hA

/-- The vertex with the colours `a`, `b` and `a + b` is a projector: a theta graph with these
colours has the value of a loop coloured `a + b`. -/
theorem theta_add {a b : ℕ} (h : a + b < r) :
    theta A a b (a + b) = (-1) ^ (a + b) * qInt (A ^ 2) (a + b + 1) := by
  exact_mod_cast Checks.TuraevViro.theta_add hA h

variable (h0 : qInt (A ^ 2) (r : ℤ) = (0 : K))

include h0

open Checks.TuraevViroMoves in
/-- **Orthogonality** of the `6j`-symbols at a level `r`, at which `[r] = 0` and the quantum
integers before it do not vanish, for the weights of the edges and faces. -/
theorem sum_sixJ_mul_sixJ {a b c c' a' b' : ℕ} (h₁ : Admissible r c a b)
    (h₂ : Admissible r c a' b') (h₃ : Admissible r c' a b) (h₄ : Admissible r c' a' b') :
    ∑ x ∈ range (r - 1) with Admissible r a a' x ∧ Admissible r b b' x,
        (-1) ^ x * qInt (A ^ 2) (x + 1) * (faceSymbol A a a' x * faceSymbol A b b' x) *
          (sixJ A c a b x b' a' * sixJ A c' a b x b' a') =
      if c = c' then
        ((-1) ^ c * qInt (A ^ 2) (c + 1) * (faceSymbol A c a b * faceSymbol A c a' b'))⁻¹
      else 0 := by
  have key : ∑ x ∈ range (r - 1) with Admissible r a a' x ∧ Admissible r b b' x,
        (-1) ^ x * qInt (A ^ 2) (x + 1) * (faceSymbol A a a' x * faceSymbol A b b' x) *
          (sixJ A c a b x b' a' * sixJ A c' a b x b' a') =
      ∑ x ∈ range (r - 1), loop A x * (tetra A r c a b x b' a' * tetra A r c' a b x b' a' *
        (tri A r a a' x * tri A r b b' x)) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [tetra, if_pos ⟨h₁, h₂.swap_right, hx.1.swap_right, hx.2.swap_right⟩, tetra,
        if_pos ⟨h₃, h₄.swap_right, hx.1.swap_right, hx.2.swap_right⟩, tri, if_pos hx.1, tri,
        if_pos hx.2, loop]
      ring
    · rw [not_and_or] at hx
      rcases hx with hx | hx
      · rw [tri, if_neg hx]; ring
      · rw [mul_comm (tri A r a a' x), tri, if_neg hx]; ring
  rw [key]
  split_ifs with h
  · subst h
    have e := sum_tetra_sq hA h0 h₁ h₂
    rw [loop, tri, if_pos h₁, tri, if_pos h₂] at e
    simpa only [sq] using eq_inv_of_mul_eq_one_right e
  · exact KleinBundle.sum_tetra_mul_tetra hA h0 h

/-- **The identity of Biedenharn and Elliott**, by which two tetrahedra with a common face have the
same weight as three tetrahedra around a common edge. -/
theorem tet_mul_tet_div_theta {u w y p a b u' w' z : ℕ}
    (h : Admissible r u w y) (h₁ : Admissible r u p a) (h₂ : Admissible r w p b)
    (h₃ : Admissible r y a b) (h₄ : Admissible r u u' z) (h₅ : Admissible r w w' z)
    (h₆ : Admissible r y w' u') :
    tet A u w y b a p * tet A u w y w' u' z / theta A u w y =
      ∑ x ∈ range (r - 1) with Admissible r p z x ∧ Admissible r a u' x ∧ Admissible r b w' x,
        (-1) ^ x * qInt (A ^ 2) (x + 1) *
          (tet A u p a x u' z * tet A w p b x w' z * tet A y a b x w' u') /
            (theta A p z x * theta A a u' x * theta A b w' x) :=
  Checks.TuraevViroMoves.tet_mul_tet_div_theta hA h0 h h₁ h₂ h₃ h₄ h₅ h₆

end Level

end TuraevViro.CoefficientSanity
