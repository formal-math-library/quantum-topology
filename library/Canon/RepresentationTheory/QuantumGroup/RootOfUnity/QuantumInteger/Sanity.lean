import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.QuantumInteger
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the quantum integers at a complex number

The quantum integers and factorials are tested on their first values and identities, at `q = 2`,
on the unit circle, where they are quotients of sines, and at the roots of unity
`q = e ^ (π i / r)` of the source, with the values for `r = 4` and `r = 5`; they are compared
with the quantum integers of a unit of a commutative ring, which are defined without division.
-/

namespace Complex.QuantumIntegerSanity


open Complex

/-! ### Elementary values and identities -/

/-- `[0] = 0` at every `q`. -/
theorem quantumInt_zero (q : ℂ) : quantumInt q 0 = 0 := by
  simp [quantumInt]

/-- `[1] = 1` whenever the denominator `q - q⁻¹` does not vanish. -/
theorem quantumInt_one {q : ℂ} (hq : q - q⁻¹ ≠ 0) : quantumInt q 1 = 1 := by
  simp [quantumInt, div_self hq]

/-- The denominator `q - q⁻¹` vanishes exactly at `q = 0`, `1` and `-1`. -/
theorem sub_inv_eq_zero_iff (q : ℂ) : q - q⁻¹ = 0 ↔ q = 0 ∨ q = 1 ∨ q = -1 := by
  by_cases h0 : q = 0
  · simp [h0]
  · have h : q - q⁻¹ = (q - 1) * (q + 1) / q := by
      field_simp
      ring
    rw [h, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    tauto

/-- At `q = 0`, `1` and `-1` the value is `0`: the stated default outside the source's
domain. -/
theorem quantumInt_of_sub_inv_eq_zero {q : ℂ} (hq : q - q⁻¹ = 0) (n : ℤ) :
    quantumInt q n = 0 := by
  simp [quantumInt, hq]

/-- `[2] = q + q⁻¹`. -/
theorem quantumInt_two {q : ℂ} (hq : q - q⁻¹ ≠ 0) : quantumInt q 2 = q + q⁻¹ := by
  have h0 : q ≠ 0 := fun h => hq (by simp [h])
  rw [quantumInt, div_eq_iff hq]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- `[-n] = -[n]`. -/
theorem quantumInt_neg (q : ℂ) (n : ℤ) : quantumInt q (-n) = -quantumInt q n := by
  simp only [quantumInt, neg_neg]
  rw [← neg_div, neg_sub]

/-- The quantum integer is unchanged when `q` is replaced by `q⁻¹`. -/
theorem quantumInt_inv (q : ℂ) (n : ℤ) : quantumInt q⁻¹ n = quantumInt q n := by
  simp only [quantumInt, inv_zpow', inv_inv, neg_neg]
  rw [← neg_sub (q ^ n), ← neg_sub q, neg_div_neg_eq]

/-- The three-term recursion `[n + 1] = (q + q⁻¹) [n] - [n - 1]`. -/
theorem quantumInt_add_one {q : ℂ} (hq : q ≠ 0) (n : ℤ) :
    quantumInt q (n + 1) = (q + q⁻¹) * quantumInt q n - quantumInt q (n - 1) := by
  simp only [quantumInt]
  rw [← mul_div_assoc, ← sub_div]
  congr 1
  rw [zpow_add_one₀ hq, zpow_sub_one₀ hq, neg_add, neg_sub, zpow_add₀ hq, zpow_sub₀ hq, zpow_neg,
    zpow_one]
  field_simp
  ring

/-- For a natural number `n` the quantum integer is the balanced sum
`q ^ (n - 1) + q ^ (n - 3) + ⋯ + q ^ (1 - n)`. -/
theorem quantumInt_natCast_eq_sum {q : ℂ} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    quantumInt q n = ∑ k ∈ Finset.range n, q ^ ((n : ℤ) - 1 - 2 * k) := by
  have h0 : q ≠ 0 := fun h => hq (by simp [h])
  rw [quantumInt, div_eq_iff hq, Finset.sum_mul]
  have key : ∀ k ∈ Finset.range n, q ^ ((n : ℤ) - 1 - 2 * k) * (q - q⁻¹) =
      q ^ ((n : ℤ) - 2 * (k : ℕ)) - q ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
    intro k _
    have e1 : (n : ℤ) - 2 * (k : ℕ) = ((n : ℤ) - 1 - 2 * k) + 1 := by ring
    have e2 : (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) = ((n : ℤ) - 1 - 2 * k) - 1 := by
      push_cast
      ring
    rw [e1, e2, zpow_add_one₀ h0, zpow_sub_one₀ h0]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub' (fun k : ℕ => q ^ ((n : ℤ) - 2 * (k : ℤ)))]
  congr 2
  ring

/-- At `q = 2` the first quantum integers are `[2] = 5 / 2` and `[3] = 21 / 4`. -/
theorem quantumInt_two_two_and_three :
    quantumInt 2 2 = 5 / 2 ∧ quantumInt 2 3 = 21 / 4 := by
  constructor <;> norm_num [quantumInt, zpow_neg]

/-! ### On the unit circle and at roots of unity -/

/-- For `q` on the unit circle, complex conjugation fixes every quantum integer. -/
theorem conj_quantumInt {q : ℂ} (hq : ‖q‖ = 1) (n : ℤ) :
    (starRingEnd ℂ) (quantumInt q n) = quantumInt q n := by
  have hc : (starRingEnd ℂ) q = q⁻¹ := (inv_eq_conj hq).symm
  rw [quantumInt, map_div₀, map_sub, map_sub, map_zpow₀, map_zpow₀, map_inv₀, hc, inv_inv,
    inv_zpow', inv_zpow', neg_neg, ← neg_sub (q ^ n), ← neg_sub q, neg_div_neg_eq]

/-- At a root of unity every quantum integer is a real number. -/
theorem quantumInt_mem_range_ofReal {q : ℂ} {m : ℕ} (hm : m ≠ 0) (hq : q ^ m = 1) (n : ℤ) :
    ∃ x : ℝ, quantumInt q n = x := by
  have h1 : ‖q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hq hm
  exact ⟨(quantumInt q n).re, (conj_eq_iff_re.1 (conj_quantumInt h1 n)).symm⟩

/-- Off the unit circle quantum integers need not be real: at `q = 2 * I` one has
`[2] = 3 / 2 * I`. -/
theorem quantumInt_two_mul_I_two : quantumInt (2 * I) 2 = 3 / 2 * I := by
  have hq : (2 * I : ℂ) - (2 * I)⁻¹ ≠ 0 := by
    rw [Ne, sub_inv_eq_zero_iff]
    refine fun h => ?_
    rcases h with h | h | h
    · simpa using congrArg Complex.im h
    · simpa using congrArg Complex.im h
    · simpa using congrArg Complex.im h
  rw [quantumInt_two hq, mul_inv, inv_I]
  ring

/-- At `q = e ^ (i θ)` the quantum integer is the quotient of sines `sin (n θ) / sin θ`. -/
theorem quantumInt_exp_mul_I (θ : ℝ) (n : ℤ) :
    quantumInt (exp (θ * I)) n = (Real.sin (n * θ) / Real.sin θ : ℝ) := by
  have hpow : ∀ k : ℤ, exp (θ * I) ^ k = exp ((k * θ : ℝ) * I) := by
    intro k
    rw [← exp_int_mul]
    push_cast
    ring_nf
  have hsin : ∀ x : ℝ, exp (x * I) - exp (-(x * I)) = 2 * I * (Real.sin x : ℝ) := by
    intro x
    rw [ofReal_sin, Complex.sin]
    have hI : (I : ℂ) * I = -1 := I_mul_I
    ring_nf
    rw [I_sq]
    ring
  have hnum : exp (θ * I) ^ n - exp (θ * I) ^ (-n) = 2 * I * (Real.sin (n * θ) : ℝ) := by
    rw [hpow, hpow, ← hsin]
    push_cast
    ring_nf
  have hden : exp (θ * I) - (exp (θ * I))⁻¹ = 2 * I * (Real.sin θ : ℝ) := by
    rw [← exp_neg, ← hsin]
  rw [quantumInt, hnum, hden, ofReal_div]
  by_cases hs : Real.sin θ = 0
  · simp [hs]
  · have hs' : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
    field_simp

/-- The quantum integer `[n]` vanishes exactly when `q ^ (2 * n) = 1`. -/
theorem quantumInt_eq_zero_iff {q : ℂ} (hq : q - q⁻¹ ≠ 0) (n : ℤ) :
    quantumInt q n = 0 ↔ q ^ (2 * n) = 1 := by
  have h0 : q ≠ 0 := fun h => hq (by simp [h])
  have hn : q ^ n ≠ 0 := zpow_ne_zero n h0
  rw [quantumInt, div_eq_zero_iff, or_iff_left hq, sub_eq_zero, zpow_neg, two_mul, zpow_add₀ h0]
  constructor
  · intro h
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ hn
  · intro h
    exact eq_inv_of_mul_eq_one_left h

/-- If `q ^ 2` has order `r ≥ 2` the denominator `q - q⁻¹` does not vanish. -/
theorem sub_inv_ne_zero_of_isPrimitiveRoot {q : ℂ} {r : ℕ} (hr : 2 ≤ r)
    (h : IsPrimitiveRoot (q ^ 2) r) : q - q⁻¹ ≠ 0 := by
  have h2 : q ^ 2 ≠ 1 := h.ne_one (by omega)
  rw [Ne, sub_inv_eq_zero_iff]
  rintro (rfl | rfl | rfl)
  · exact (h.ne_zero (by omega)) (by norm_num)
  · exact h2 (by norm_num)
  · exact h2 (by norm_num)

/-- If `q ^ 2` has order `r ≥ 2`, the quantum integer `[n]` vanishes exactly for the multiples
`n` of `r`. In particular `[r] = 0`, while `[1], …, [r - 1]` are not zero. -/
theorem quantumInt_eq_zero_iff_dvd {q : ℂ} {r : ℕ} (hr : 2 ≤ r)
    (h : IsPrimitiveRoot (q ^ 2) r) (n : ℤ) : quantumInt q n = 0 ↔ (r : ℤ) ∣ n := by
  rw [quantumInt_eq_zero_iff (sub_inv_ne_zero_of_isPrimitiveRoot hr h), ← h.zpow_eq_one_iff_dvd,
    ← zpow_natCast q 2, ← zpow_mul]
  norm_num

/-- At `q = e ^ (π i / r)` the quantum integers are `sin (n π / r) / sin (π / r)`, and they
satisfy `[r - n] = [n]`. -/
theorem quantumInt_exp_pi_sub (r : ℕ) (hr : r ≠ 0) (n : ℤ) :
    quantumInt (exp ((Real.pi / r : ℝ) * I)) (r - n) =
      quantumInt (exp ((Real.pi / r : ℝ) * I)) n := by
  rw [quantumInt_exp_mul_I, quantumInt_exp_mul_I]
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have e : (((r : ℤ) - n : ℤ) : ℝ) * (Real.pi / r) = Real.pi - n * (Real.pi / r) := by
    push_cast
    field_simp
  rw [e, Real.sin_pi_sub]

/-- For `r = 4` and `q = e ^ (π i / 4)`: `[1] = 1`, `[2] = √2`, `[3] = 1` and `[4] = 0`. -/
theorem quantumInt_exp_pi_div_four :
    quantumInt (exp ((Real.pi / 4 : ℝ) * I)) 1 = 1 ∧
      quantumInt (exp ((Real.pi / 4 : ℝ) * I)) 2 = (Real.sqrt 2 : ℝ) ∧
      quantumInt (exp ((Real.pi / 4 : ℝ) * I)) 3 = 1 ∧
      quantumInt (exp ((Real.pi / 4 : ℝ) * I)) 4 = 0 := by
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quantumInt_exp_mul_I]
    norm_num [hs, h2.ne']
  · rw [quantumInt_exp_mul_I]
    have e : ((2 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi / 2 := by push_cast; ring
    rw [e, Real.sin_pi_div_two, hs]
    congr 1
    field_simp
    linarith
  · rw [quantumInt_exp_mul_I]
    have e : ((3 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 := by push_cast; ring
    rw [e, Real.sin_pi_sub, hs]
    norm_num [h2.ne']
  · rw [quantumInt_exp_mul_I]
    have e : ((4 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi := by push_cast; ring
    rw [e, Real.sin_pi]
    norm_num

/-- For `r = 5` and `q = e ^ (π i / 5)` the quantum integer `[2]` is the golden ratio
`(1 + √5) / 2`. -/
theorem quantumInt_exp_pi_div_five_two :
    quantumInt (exp ((Real.pi / 5 : ℝ) * I)) 2 = ((1 + Real.sqrt 5) / 2 : ℝ) := by
  rw [quantumInt_exp_mul_I]
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have e : ((2 : ℤ) : ℝ) * (Real.pi / 5) = 2 * (Real.pi / 5) := by push_cast; ring
  rw [e, Real.sin_two_mul, Real.cos_pi_div_five]
  congr 1
  field_simp
  ring

/-! ### The quantum factorial -/

/-- `[0]! = 1`. -/
theorem quantumFactorial_zero (q : ℂ) : quantumFactorial q 0 = 1 := by
  simp [quantumFactorial]

/-- `[n + 1]! = [n + 1] [n]!`. -/
theorem quantumFactorial_succ (q : ℂ) (n : ℕ) :
    quantumFactorial q (n + 1) = quantumInt q (n + 1) * quantumFactorial q n := by
  rw [quantumFactorial, Finset.prod_range_succ, mul_comm]
  rfl

/-- `[1]! = 1` and `[2]! = q + q⁻¹` whenever `q - q⁻¹ ≠ 0`. -/
theorem quantumFactorial_one_and_two {q : ℂ} (hq : q - q⁻¹ ≠ 0) :
    quantumFactorial q 1 = 1 ∧ quantumFactorial q 2 = q + q⁻¹ := by
  have h1 : quantumFactorial q 1 = 1 := by
    rw [quantumFactorial_succ, quantumFactorial_zero, mul_one]
    exact quantumInt_one hq
  refine ⟨h1, ?_⟩
  rw [quantumFactorial_succ, h1, mul_one]
  exact quantumInt_two hq

/-- At `q = 2`: `[3]! = [3] [2] [1] = 21 / 4 * 5 / 2 = 105 / 8`. -/
theorem quantumFactorial_two_three : quantumFactorial 2 3 = 105 / 8 := by
  norm_num [quantumFactorial, Finset.prod_range_succ, quantumInt, zpow_neg]

/-- If `q ^ 2` has order `r ≥ 2`, the quantum factorial `[n]!` vanishes exactly for `n ≥ r`. -/
theorem quantumFactorial_eq_zero_iff {q : ℂ} {r : ℕ} (hr : 2 ≤ r)
    (h : IsPrimitiveRoot (q ^ 2) r) (n : ℕ) : quantumFactorial q n = 0 ↔ r ≤ n := by
  rw [quantumFactorial, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, hk0⟩
    have hdvd : (r : ℤ) ∣ ((k + 1 : ℕ) : ℤ) := by
      rw [← quantumInt_eq_zero_iff_dvd hr h]
      push_cast
      exact hk0
    have := Nat.le_of_dvd (Nat.succ_pos k) (Int.natCast_dvd_natCast.1 hdvd)
    have := Finset.mem_range.1 hk
    omega
  · intro hrn
    refine ⟨r - 1, Finset.mem_range.2 (by omega), ?_⟩
    have e : (((r - 1 : ℕ) : ℤ) + 1) = (r : ℤ) := by
      have : 1 ≤ r := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [e, quantumInt_eq_zero_iff_dvd hr h]

/-- For `r = 4` and `q = e ^ (π i / 4)`: `[3]! = [3] [2] [1] = √2`. -/
theorem quantumFactorial_exp_pi_div_four_three :
    quantumFactorial (exp ((Real.pi / 4 : ℝ) * I)) 3 = (Real.sqrt 2 : ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := quantumInt_exp_pi_div_four
  rw [quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_zero]
  have e1 : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
  have e2 : ((1 : ℕ) : ℤ) + 1 = 2 := by norm_num
  have e3 : ((2 : ℕ) : ℤ) + 1 = 3 := by norm_num
  rw [e1, e2, e3, h1, h2, h3]
  ring

/-! ### Agreement with the quantum integers of a unit of a ring -/

/-- Where `q - q⁻¹ ≠ 0`, the quantum integer is the balanced quantum integer
`QuantumGroup.qInt` of the unit `q` of `ℂ`, which is defined without division. -/
theorem quantumInt_eq_qInt {q : ℂ} (hq : q - q⁻¹ ≠ 0) (n : ℤ) :
    quantumInt q n = QuantumGroup.qInt (Units.mk0 q fun h => hq (by simp [h])) n := by
  rw [QuantumGroup.qInt_eq_div _ (by simpa using hq)]
  rfl

/-- Where `q - q⁻¹ ≠ 0`, the quantum factorial is the quantum factorial
`QuantumGroup.qFactorial` of the unit `q` of `ℂ`. -/
theorem quantumFactorial_eq_qFactorial {q : ℂ} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    quantumFactorial q n = QuantumGroup.qFactorial (Units.mk0 q fun h => hq (by simp [h])) n := by
  rw [quantumFactorial, QuantumGroup.qFactorial]
  exact Finset.prod_congr rfl fun k _ => quantumInt_eq_qInt hq _

/-- Where `q - q⁻¹ ≠ 0`, the quantum integer is also the balanced quantum integer
`balancedInt` of the unit `q` of `ℂ`. -/
theorem quantumInt_eq_balancedInt {q : ℂ} (hq : q - q⁻¹ ≠ 0) (n : ℤ) :
    quantumInt q n = balancedInt (Units.mk0 q fun h => hq (by simp [h])) n := by
  rw [quantumInt_eq_qInt hq]
  rfl

/-! ### The roots of unity of the source -/

/-- For `r ≠ 0` the number `q = e ^ (π i / r)` is a root of unity whose square has order `r`. -/
theorem isPrimitiveRoot_exp_pi_div_sq (r : ℕ) (hr : r ≠ 0) :
    IsPrimitiveRoot (exp ((Real.pi / r : ℝ) * I) ^ 2) r := by
  have e : exp ((Real.pi / r : ℝ) * I) ^ 2 = exp (2 * Real.pi * I / r) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e]
  exact isPrimitiveRoot_exp r hr

/-- At `q = e ^ (π i / r)` with `r ≥ 2`, the quantum integers `[1], …, [r - 1]` are not zero and
`[r] = 0`. -/
theorem quantumInt_exp_pi_div_eq_zero_iff (r : ℕ) (hr : 2 ≤ r) (n : ℤ) :
    quantumInt (exp ((Real.pi / r : ℝ) * I)) n = 0 ↔ (r : ℤ) ∣ n :=
  quantumInt_eq_zero_iff_dvd hr (isPrimitiveRoot_exp_pi_div_sq r (by omega)) n

end Complex.QuantumIntegerSanity
