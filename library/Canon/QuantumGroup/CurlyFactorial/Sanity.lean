/-
Tests for the quantum factorial `{n}!` at the root of unity `e^{2πi/r}`.
-/
import Canon.QuantumGroup.CurlyFactorial
import Canon.QuantumGroup.QNumber.Sanity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `QuantumGroup.curlyFactorial`

* Values: `{0}! = 1`, `{1}! = q - q⁻¹`; at the level `3`, `{1}! = i √3` and `{2}! = 3`; at every
  odd level `r`, `{r - 1}! = r`.
* The recursion `{n + 1}! = {n}! {n + 1}`, the form with negative powers of `q`, and the product
  of sines `{n}! = (2 i) ^ n sin (2π/r) ⋯ sin (2πn/r)`, with its consequences for the complex
  conjugate and the absolute value.
* Zeros: for `r ≥ 1`, `{n}! = 0` exactly when `r` divides `2 i` for some `1 ≤ i ≤ n`.  At an odd
  level this means `n ≥ r`, so that `{0}!, …, {r - 1}!` are non-zero; at an even level `2 m` it
  already happens for `n ≥ m`, and at the level `0` for `n ≥ 1`.
* Relation: `{n}! = (q - q⁻¹) ^ n [n]!` with the balanced quantum factorial
  `QuantumGroup.qFactorial`.
-/

namespace QuantumGroup

open Complex Finset

/-! ### The first values and the recursion -/

/-- The empty product: `{0}! = 1`. -/
theorem curlyFactorial_zero_right (r : ℕ) : curlyFactorial r 0 = 1 := by
  simp [curlyFactorial]

/-- The recursion `{n + 1}! = {n}! {n + 1}`. -/
theorem curlyFactorial_succ_eq (r n : ℕ) :
    curlyFactorial r (n + 1) = curlyFactorial r n *
      (exp (2 * Real.pi * I / r) ^ (n + 1) - (exp (2 * Real.pi * I / r) ^ (n + 1))⁻¹) := by
  unfold curlyFactorial
  rw [Finset.prod_Icc_succ_top (by omega)]

/-- `{1}! = q - q⁻¹`. -/
theorem curlyFactorial_one_right (r : ℕ) :
    curlyFactorial r 1 = exp (2 * Real.pi * I / r) - (exp (2 * Real.pi * I / r))⁻¹ := by
  simp [curlyFactorial]

/-- The product over `1 ≤ i ≤ n` as a product over `k < n`. -/
theorem curly_prod_Icc_eq_prod_range (f : ℕ → ℂ) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- The form of the source, with negative powers of `q = e^{2πi/r}`:
`{n}! = ∏ (q ^ i - q ^ (-i))`. -/
theorem curlyFactorial_eq_prod_zpow (r n : ℕ) :
    curlyFactorial r n = ∏ i ∈ Finset.Icc 1 n,
      (exp (2 * Real.pi * I / r) ^ (i : ℤ) - exp (2 * Real.pi * I / r) ^ (-(i : ℤ))) := by
  unfold curlyFactorial
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_neg, zpow_natCast]

/-! ### Sines -/

/-- A factor of the quantum factorial as a sine: `q ^ i - q ^ (-i) = 2 i sin (2πi/r)`. -/
theorem exp_pow_sub_inv_eq_two_I_mul_sin (r i : ℕ) :
    exp (2 * Real.pi * I / r) ^ i - (exp (2 * Real.pi * I / r) ^ i)⁻¹ =
      2 * I * Real.sin (2 * Real.pi * i / r) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
  have h1 : (i : ℂ) * (2 * Real.pi * I / r) = ((2 * Real.pi * i / r : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, neg_mul]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (exp (((2 * Real.pi * i / r : ℝ) : ℂ) * I) -
    exp (-(((2 * Real.pi * i / r : ℝ) : ℂ) * I))) * hI

/-- The quantum factorial as a product of sines: `{n}! = ∏ 2 i sin (2πk/r)`. -/
theorem curlyFactorial_eq_prod_sin (r n : ℕ) :
    curlyFactorial r n = ∏ i ∈ Finset.Icc 1 n, 2 * I * (Real.sin (2 * Real.pi * i / r) : ℂ) := by
  unfold curlyFactorial
  exact Finset.prod_congr rfl fun i _ => exp_pow_sub_inv_eq_two_I_mul_sin r i

/-- `{n}! = (2 i) ^ n sin (2π/r) sin (4π/r) ⋯ sin (2πn/r)`: a power of `2 i` times a real
number. -/
theorem curlyFactorial_eq_pow_mul_prod_sin (r n : ℕ) :
    curlyFactorial r n =
      (2 * I) ^ n * ((∏ i ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * i / r) : ℝ) : ℂ) := by
  rw [curlyFactorial_eq_prod_sin, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  push_cast
  simp

/-- Complex conjugation multiplies `{n}!` by `(-1) ^ n`: the quantum factorial is real for even
`n` and purely imaginary for odd `n`. -/
theorem conj_curlyFactorial_eq (r n : ℕ) :
    (starRingEnd ℂ) (curlyFactorial r n) = (-1) ^ n * curlyFactorial r n := by
  have h : (starRingEnd ℂ) (2 * I) = -(2 * I) := by
    rw [map_mul, Complex.conj_I, map_ofNat, mul_neg]
  rw [curlyFactorial_eq_pow_mul_prod_sin, map_mul, map_pow, Complex.conj_ofReal, h, neg_pow,
    mul_assoc]

/-- The absolute value of `{n}!` is the product of the numbers `2 |sin (2πi/r)|`. -/
theorem norm_curlyFactorial_eq (r n : ℕ) :
    ‖curlyFactorial r n‖ = ∏ i ∈ Finset.Icc 1 n, 2 * |Real.sin (2 * Real.pi * i / r)| := by
  rw [curlyFactorial_eq_prod_sin, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  simp

/-! ### The level three -/

/-- At the level `3`, `{1}! = i √3`. -/
theorem curlyFactorial_three_one : curlyFactorial 3 1 = I * (Real.sqrt 3 : ℂ) := by
  rw [curlyFactorial_eq_pow_mul_prod_sin]
  have h : Real.sin (2 * Real.pi * (1 : ℕ) / (3 : ℕ)) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  simp only [Finset.Icc_self, Finset.prod_singleton, h, pow_one]
  push_cast
  ring

/-- At the level `3`, `{2}! = 3`. -/
theorem curlyFactorial_three_two : curlyFactorial 3 2 = 3 := by
  rw [curlyFactorial_eq_pow_mul_prod_sin]
  have h1 : Real.sin (2 * Real.pi * (1 : ℕ) / (3 : ℕ)) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h2 : Real.sin (2 * Real.pi * (2 : ℕ) / (3 : ℕ)) = -(Real.sqrt 3 / 2) := by
    have e : 2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi := by
      push_cast; ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have e12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [e12, Finset.prod_insert (by decide), Finset.prod_singleton, h1, h2]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hI : I * I = -1 := Complex.I_mul_I
  have h3' : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by exact_mod_cast h3
  push_cast
  linear_combination (-(Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * hI + (1 : ℂ) * h3'

/-! ### Zeros -/

/-- A factor `q ^ i - q ^ (-i)` vanishes exactly when `q ^ (2 i) = 1`. -/
theorem pow_sub_inv_eq_zero_iff {q : ℂ} (hq : q ≠ 0) (i : ℕ) :
    q ^ i - (q ^ i)⁻¹ = 0 ↔ q ^ (2 * i) = 1 := by
  have hqi : q ^ i ≠ 0 := pow_ne_zero i hq
  rw [sub_eq_zero, two_mul, pow_add]
  constructor
  · intro h
    nth_rewrite 1 [h]
    exact inv_mul_cancel₀ hqi
  · intro h
    exact eq_inv_of_mul_eq_one_left h

/-- For `r ≥ 1` the quantum factorial `{n}!` vanishes exactly when `r` divides `2 i` for some
`1 ≤ i ≤ n`. -/
theorem curlyFactorial_eq_zero_iff {r : ℕ} (hr : r ≠ 0) (n : ℕ) :
    curlyFactorial r n = 0 ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ r ∣ 2 * i := by
  have hq := Complex.isPrimitiveRoot_exp r hr
  unfold curlyFactorial
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [Finset.mem_Icc] at hi
    refine ⟨i, hi.1, hi.2, ?_⟩
    rw [pow_sub_inv_eq_zero_iff (Complex.exp_ne_zero _)] at h
    exact (hq.pow_eq_one_iff_dvd _).1 h
  · rintro ⟨i, h1, h2, h⟩
    refine ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, ?_⟩
    rw [pow_sub_inv_eq_zero_iff (Complex.exp_ne_zero _)]
    exact (hq.pow_eq_one_iff_dvd _).2 h

/-- At an odd level `r` the quantum factorial `{n}!` vanishes exactly for `n ≥ r`. -/
theorem curlyFactorial_eq_zero_iff_of_odd {r : ℕ} (hr : Odd r) (n : ℕ) :
    curlyFactorial r n = 0 ↔ r ≤ n := by
  have hr0 : r ≠ 0 := by rintro rfl; exact absurd hr (by decide)
  rw [curlyFactorial_eq_zero_iff hr0]
  constructor
  · rintro ⟨i, h1, h2, h⟩
    have hc : Nat.Coprime r 2 := Nat.Coprime.symm (Nat.coprime_two_left.2 hr)
    have hi : r ∣ i := hc.dvd_of_dvd_mul_left h
    exact le_trans (Nat.le_of_dvd (by omega) hi) h2
  · intro h
    exact ⟨r, Nat.pos_of_ne_zero hr0, h, Dvd.intro_left 2 rfl⟩

/-- At an odd level `r` the factorials `{0}!, …, {r - 1}!` are non-zero, so that one may divide
by them. -/
theorem curlyFactorial_ne_zero_of_odd {r n : ℕ} (hr : Odd r) (hn : n < r) :
    curlyFactorial r n ≠ 0 := by
  rw [Ne, curlyFactorial_eq_zero_iff_of_odd hr]
  omega

/-- At an even level `2 m` the quantum factorial `{n}!` vanishes already for `n ≥ m`: here
`q ^ m = -1`, so `{m} = 0`. -/
theorem curlyFactorial_two_mul_eq_zero_iff {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    curlyFactorial (2 * m) n = 0 ↔ m ≤ n := by
  rw [curlyFactorial_eq_zero_iff (by omega)]
  constructor
  · rintro ⟨i, h1, h2, h⟩
    have hi : m ∣ i := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h
    exact le_trans (Nat.le_of_dvd (by omega) hi) h2
  · intro h
    exact ⟨m, Nat.pos_of_ne_zero hm, h, dvd_rfl⟩

/-- At the level `4` already `{2}! = 0`, while `2 < 4`: the vanishing range of an odd level
fails at an even one. -/
theorem curlyFactorial_four_two : curlyFactorial 4 2 = 0 :=
  (curlyFactorial_two_mul_eq_zero_iff (m := 2) (by norm_num) 2).2 le_rfl

/-- At the level `0`, where `q = 1`, every factor vanishes: `{n}! = 0` for `n ≥ 1`. -/
theorem curlyFactorial_zero_left {n : ℕ} (hn : 1 ≤ n) : curlyFactorial 0 n = 0 := by
  unfold curlyFactorial
  refine Finset.prod_eq_zero (i := 1) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩) ?_
  simp

/-! ### The last non-zero value at an odd level -/

/-- At an odd level `r` the last non-zero factorial is `{r - 1}! = r`. -/
theorem curlyFactorial_pred_of_odd {r : ℕ} (hr : Odd r) : curlyFactorial r (r - 1) = r := by
  obtain ⟨m, rfl⟩ := hr
  have hr0 : 2 * m + 1 ≠ 0 := by omega
  have hq : IsPrimitiveRoot (exp (2 * Real.pi * I / ((2 * m + 1 : ℕ) : ℂ))) (2 * m + 1) :=
    Complex.isPrimitiveRoot_exp _ hr0
  unfold curlyFactorial
  generalize exp (2 * Real.pi * I / ((2 * m + 1 : ℕ) : ℂ)) = q at hq
  have hq0 : q ≠ 0 := hq.ne_zero hr0
  have hq2 : IsPrimitiveRoot (q ^ 2) (2 * m + 1) :=
    hq.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)
  have key := hq2.prod_pow_sub_one_eq_order
  have hs : (2 * m + 1 - 1 : ℕ) = 2 * m := by omega
  have h2 : ∀ k : ℕ, q ^ (k + 1) - (q ^ (k + 1))⁻¹ =
      (q ^ (k + 1))⁻¹ * ((q ^ 2) ^ (k + 1) - 1) := by
    intro k
    have : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    field_simp
    ring
  have hsum : ∑ k ∈ Finset.range (2 * m), (k + 1) = (2 * m + 1) * m := by
    have h := Finset.sum_range_id_mul_two (2 * m + 1)
    rw [Finset.sum_range_succ'] at h
    simp only [add_zero, Nat.add_sub_cancel] at h
    have : (∑ k ∈ Finset.range (2 * m), (k + 1)) * 2 = ((2 * m + 1) * m) * 2 := by
      rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  have h3 : ∏ k ∈ Finset.range (2 * m), (q ^ (k + 1))⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum, pow_mul, hq.pow_eq_one,
      one_pow, inv_one]
  rw [hs, curly_prod_Icc_eq_prod_range]
  simp only [h2]
  rw [Finset.prod_mul_distrib, h3, one_mul]
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at key
  rw [key]
  push_cast
  ring

/-- At the level `5`, `{4}! = 5`. -/
theorem curlyFactorial_five_four : curlyFactorial 5 4 = 5 := by
  have h := curlyFactorial_pred_of_odd (r := 5) (by decide)
  exact_mod_cast h

/-! ### The balanced quantum factorial -/

/-- The relation to the balanced quantum factorial `[n]!` of the unit `q = e^{2πi/r}`:
`{n}! = (q - q⁻¹) ^ n [n]!`. -/
theorem curlyFactorial_eq_pow_mul_qFactorial (r n : ℕ) :
    curlyFactorial r n =
      (exp (2 * Real.pi * I / r) - (exp (2 * Real.pi * I / r))⁻¹) ^ n *
        qFactorial (Units.mk0 (exp (2 * Real.pi * I / r)) (Complex.exp_ne_zero _)) n := by
  have h := sub_inv_pow_mul_qFactorial_eq
    (Units.mk0 (exp (2 * Real.pi * I / r)) (Complex.exp_ne_zero _)) n
  rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h
  rw [h, curlyFactorial, curly_prod_Icc_eq_prod_range]
  refine Finset.prod_congr rfl fun l _ => ?_
  have e : ((l : ℤ) + 1) = ((l + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_mk0]

end QuantumGroup
