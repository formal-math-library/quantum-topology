import Canon.Lemmas.Links.StateIntegral.Coefficient
import Canon.Lemmas.FurtherTheorems.StateIntegral.Evaluation
import Canon.Published.StateIntegral.CoefficientField

/-!
# Tests for the coefficient field of a state integral

* Link: the state integral is the sum of the exponentials of multiples of the Rogers dilogarithm
  with the coefficients, for every generic number `h`.
* Values: the coefficients for `M = 1`; for the figure-eight knot at `b = 1` the field is generated
  by the roots of unity of order `24`; for `A = 2`, `B = 4` and `b = 1` it contains `i√5`.
* Properties: `M` and `N` play the same role, and all elements of the field are algebraic numbers.
-/

namespace Published.StateIntegral.CoefficientFieldSanity

open Complex _root_.StateIntegral

variable {A B M N : ℕ} {P Q : ℤ} {h : ℝ}

/-- At a solution `z` of `g(z) = 1` the number `z g'(z)` is `A + B z / (1 - z)`. -/
theorem mul_deriv_gluingFunction (hA : 0 < A) (hB : 0 < B) {z : ℂ} (hz : gluingFunction A B z = 1) :
    z * deriv (gluingFunction A B) z = A + B * z / (1 - z) := by
  have h0 := ne_zero_of_gluingFunction_eq_one hA hz
  rw [(hasDerivAt_gluingFunction h0 (ne_one_of_gluingFunction_eq_one hB hz)).deriv, hz]
  field_simp

/-- Link. The state integral is the sum of the exponentials of multiples of the Rogers dilogarithm
with these coefficients, for every generic number `h`. -/
theorem value_eq_sum_coefficient (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1)
    (hh : ∀ w : ℂ, gluingFunction A B (exp (2 * Real.pi * √((M : ℝ) * N) * w)) = 1 →
      ∀ n : ℤ, √((M : ℝ) * N) * w.im - h ≠ n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < (√((M : ℝ) / N) + (√((M : ℝ) / N))⁻¹) / 2) :
    let s : ℝ := √((M : ℝ) * N)
    value A B √((M : ℝ) / N) ε = ∑ᶠ w ∈ saddles A B s h, coefficient A B M N P Q w *
      exp (I * B / (2 * Real.pi * s ^ 2) *
        rogersDilogAt (exp (2 * Real.pi * s * w)) (2 * Real.pi * s * w)) := by
  intro s
  have hs : (s : ℂ) ^ 2 = M * N := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  refine (FurtherTheorems.StateIntegral.value_eq_finsum_principal hA hAB hM hN hMN hPQ hh hε
    hε').trans ?_
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun w hw => ?_
  have h1 (R : ℂ) : I * B / (2 * Real.pi * (s : ℂ) ^ 2) * R =
      I * B * R / (2 * Real.pi * M * N) := by
    rw [hs]
    ring
  have h2 : ((2 * N + 1) * (2 * M + 1) / (4 * M * N) * B : ℂ) =
      B * (2 * N + 1) * (2 * M + 1) / (4 * M * N) := by ring
  simp only [coefficient, h1, h2, mul_deriv_gluingFunction hA (hA.trans hAB) hw.1,
    show √((M : ℝ) * N) = s from rfl, show ratS M N = s from rfl, ratB]
  ring

/-- Property. The numbers `M` and `N` play the same role. -/
theorem coefficient_comm (w : ℂ) : coefficient A B M N P Q w = coefficient A B N M Q P w := by
  have hb : √((N : ℝ) / M) = (√((M : ℝ) / N))⁻¹ := by rw [← Real.sqrt_inv, inv_div]
  have hG (x y : ℂ) : stateSum A B M N P Q x y = stateSum A B N M Q P y x := by
    simp only [stateSum, mul_comm M N]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h1 : (Real.pi * I * (B + 3 * A * (N + M + 1) ^ 2 - 6 * N * M) / (12 * N * M) : ℂ) =
      Real.pi * I * (B + 3 * A * (M + N + 1) ^ 2 - 6 * M * N) / (12 * M * N) := by ring
  have h2 : ((2 * M + 1) * (2 * N + 1) / (4 * N * M) * B : ℂ) =
      (2 * N + 1) * (2 * M + 1) / (4 * M * N) * B := by ring
  have h3 (b : ℝ) : (2 * Real.pi * (b⁻¹ : ℝ) * w : ℂ) = 2 * Real.pi * w / b := by
    push_cast
    ring
  have h4 (b : ℝ) : (2 * Real.pi * w / (b⁻¹ : ℝ) : ℂ) = 2 * Real.pi * b * w := by
    rw [ofReal_inv, div_inv_eq_mul]
    ring
  simp only [coefficient, hb, hG, mul_comm (N : ℝ) M, h1, h2, h3, h4]
  ring_nf

/-- Value. The coefficient for `M = 1` contains one cyclic dilogarithm and the simple state sum. -/
theorem coefficient_one (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) (hPQ : P + N * Q = 1) {w : ℂ}
    (hw : gluingFunction A B (exp (2 * Real.pi * √(N : ℝ) * w)) = 1) :
    let z : ℂ := exp (2 * Real.pi * √(N : ℝ) * w)
    let x : ℂ := exp (2 * Real.pi * w / √(N : ℝ))
    coefficient A B 1 N P Q w =
      exp (Real.pi * I * (B + 3 * A * (N + 2) ^ 2 - 6 * N) / (12 * N)) * (√(N : ℝ) : ℂ)⁻¹ *
        ((1 - z) ^ ((2 * N + 3) / (4 * N) * B : ℂ) / ((A + B * z / (1 - z)) *
          cyclicDilogFull N x (rootOfUnity 1 N) ^ B) *
            ∑ k ∈ Finset.range N, summand A B x (rootOfUnity 1 N) k) *
        exp ((A * (2 * Real.pi * √(N : ℝ) * w - Real.pi * I) - B * log (1 - z)) *
          (2 * N + 3 - 2 * I * √(N : ℝ) * w) / (4 * N)) := by
  intro z x
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hb : √(((1 : ℕ) : ℝ) / N) = (√(N : ℝ))⁻¹ := by rw [Nat.cast_one, one_div, Real.sqrt_inv]
  have hs : √(((1 : ℕ) : ℝ) * N) = √(N : ℝ) := by rw [Nat.cast_one, one_mul]
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one hB hw).symm
  have h1 : (1 - z) ^ ((2 * N + 1) * (2 * (1 : ℕ) + 1) / (4 * (1 : ℕ) * N) * B : ℂ) =
      (1 - z) ^ ((2 * N + 3) / (4 * N) * B : ℂ) * (1 - z) ^ B := by
    rw [← cpow_natCast (1 - z) B, ← cpow_add _ _ hz1]
    congr 1
    field_simp
    push_cast
    ring
  have h2 : exp (2 * Real.pi * √(((1 : ℕ) : ℝ) / N) * w) = x := by
    rw [hb, ofReal_inv]
    exact congrArg exp (by ring)
  have h3 : exp (2 * Real.pi * w / √(((1 : ℕ) : ℝ) / N)) = z := by
    rw [hb, ofReal_inv, div_inv_eq_mul]
    exact congrArg exp (by ring)
  have h4 : cyclicDilogFull 1 z (rootOfUnity N 1) = 1 - z := by
    have h : rootOfUnity 1 1 = 1 := by simpa using rootOfUnity_one_pow (n := 1) one_pos
    simp [cyclicDilogFull, rootOfUnity_eq_pow N 1, h]
  have h5 : x ^ N = z := by
    rw [← h2, (Published.Links.CoefficientField.exp_pow_eq (M := 1) one_pos hN w).1, hs]
  have h6 := stateSum_of_M_eq_one (B := B) hA hN (by simpa using hPQ) h5
    (h5 ▸ (ne_one_of_gluingFunction_eq_one hB hw))
  have h7 : z * deriv (gluingFunction A B) z = A + B * z / (1 - z) :=
    mul_deriv_gluingFunction hA hB hw
  have h8 : exp (2 * Real.pi * √(N : ℝ) * w) = z := rfl
  rw [coefficient]
  simp only [hs, h2, h3, h8]
  rw [h1, h4, h6, h7]
  congr 1
  · rw [← mul_assoc, ← mul_assoc]
    congr 2
    · push_cast
      ring_nf
    · field_simp
  · push_cast
    ring_nf

/-- The coefficient for the figure-eight knot at `b = 1` and a point `w` with `z = exp (2πw)` and
`1 - z = exp c`, where `2πw - πi = 2c`. -/
theorem coefficient_figureEight (hPQ : P + Q = 1) {w c : ℂ}
    (hw : gluingFunction 1 2 (exp (2 * Real.pi * w)) = 1)
    (hc : c.im ∈ Set.Ioc (-Real.pi) Real.pi) (hz : 1 - exp (2 * Real.pi * w) = exp c)
    (hwc : 2 * Real.pi * w - Real.pi * I = 2 * c) :
    coefficient 1 2 1 1 P Q w =
      exp (23 * Real.pi * I / 12) * exp (c / 2) / ((1 + exp (2 * Real.pi * w)) / exp c) := by
  have h := coefficient_one (P := P) (Q := Q) one_pos two_pos one_pos (by simpa using hPQ)
    (by simpa using hw)
  have hq : rootOfUnity 1 1 = 1 := by simpa using rootOfUnity_one_pow (n := 1) one_pos
  have h1 : (exp c) ^ ((2 * (1 : ℕ) + 3) / (4 * (1 : ℕ)) * (2 : ℕ) : ℂ) =
      exp (c / 2) * exp c ^ 2 := by
    rw [cpow_def_of_ne_zero (exp_ne_zero c), log_exp hc.1 hc.2, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  have h2 : (Real.pi * I * ((2 : ℕ) + 3 * (1 : ℕ) * ((1 : ℕ) + 2) ^ 2 - 6 * (1 : ℕ)) /
      (12 * (1 : ℕ)) : ℂ) = 23 * Real.pi * I / 12 := by
    push_cast
    ring
  have h3 : cyclicDilogFull 1 (exp (2 * Real.pi * w)) (rootOfUnity 1 1) = exp c := by
    simp [cyclicDilogFull, hq, hz]
  have h4 : 1 + (2 : ℕ) * exp (2 * Real.pi * w) / exp c = (1 + exp (2 * Real.pi * w)) / exp c := by
    rw [eq_div_iff (exp_ne_zero c), add_mul, div_mul_cancel₀ _ (exp_ne_zero c), ← hz]
    push_cast
    ring
  have h5 : 1 * (2 * Real.pi * w - Real.pi * I) - (2 : ℕ) * log (1 - exp (2 * Real.pi * w)) =
      0 := by
    rw [hz, log_exp hc.1 hc.2, hwc]
    push_cast
    ring
  simp only [Nat.cast_one, Real.sqrt_one, ofReal_one, mul_one, div_one] at h h1 h2
  rw [h, h5, zero_mul, zero_div, exp_zero, mul_one, h2, h3, hz, h1, h4]
  simp only [Finset.range_one, Finset.sum_singleton, summand, inv_one, mul_one]
  have := exp_ne_zero c
  simp
  field_simp

/-- Value. For the figure-eight knot at `b = 1`, with the points `i / 6` and `5 i / 6`, the field is
generated by the roots of unity of order `24`. -/
theorem coefficientField_figureEight (hPQ : P + Q = 1) (h0 : -(1 / 6 : ℝ) < h) (h1 : h < 0) :
    coefficientField 1 2 1 1 P Q h = Subfield.closure {y | y ^ 24 = 1} := by
  have hs : saddles 1 2 √(((1 : ℕ) : ℝ) * (1 : ℕ)) h = {I / 6, 5 * I / 6} := by
    simpa using saddles_one_two one_pos h0 h1
  let ζ : ℂ := exp (Real.pi * I / 12)
  have hζ : IsPrimitiveRoot ζ 24 := by
    convert isPrimitiveRoot_exp 24 (by norm_num) using 2
    push_cast
    ring
  have h24 := hζ.pow_eq_one
  have hw {w : ℂ} (hw : w ∈ ({I / 6, 5 * I / 6} : Set ℂ)) :
      gluingFunction 1 2 (exp (2 * Real.pi * w)) = 1 := by
    rw [← hs] at hw
    simpa using hw.1
  have he {a : ℂ} (n : ℕ) (k : ℤ) (h : n * (Real.pi * I / 12) = a + k * (2 * Real.pi * I)) :
      exp a = ζ ^ n := by
    rw [← exp_nat_mul]
    exact (exp_eq_exp_iff_exists_int.2 ⟨k, h⟩).symm
  have hc {r : ℝ} (hr : |r| ≤ 1 / 3) : (Real.pi * I * r).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    have := abs_le.1 hr
    simp
    constructor <;> nlinarith [Real.pi_pos]
  have h4 : 1 - ζ ^ 4 = ζ ^ 20 := by
    rw [← he (a := Real.pi * I / 3) 4 0 (by push_cast; ring),
      ← he (a := -Real.pi * I / 3) 20 1 (by push_cast; ring)]
    exact one_sub_exp_pi_div_three_mul_I
  have c₁ : coefficient 1 2 1 1 P Q (I / 6) = ζ ^ 23 * ζ ^ 22 / ((1 + ζ ^ 4) / ζ ^ 20) := by
    rw [coefficient_figureEight hPQ (c := Real.pi * I * (-1 / 3 : ℝ)) (hw (Or.inl rfl))
      (hc (by norm_num [abs_le])), he 23 0, he 22 1, he 4 0, he 20 1]
    on_goal 5 => rw [he 4 0, he 20 1, h4]
    all_goals push_cast; ring
  have c₂ : coefficient 1 2 1 1 P Q (5 * I / 6) = ζ ^ 23 * ζ ^ 2 / ((1 + ζ ^ 20) / ζ ^ 4) := by
    rw [coefficient_figureEight hPQ (c := Real.pi * I * (1 / 3 : ℝ)) (hw (Or.inr rfl))
      (hc (by norm_num [abs_le])), he 23 0, he 2 0, he 20 0, he 4 0]
    on_goal 5 => rw [he 20 0, he 4 0, ← h4, sub_sub_cancel]
    all_goals push_cast; ring
  rw [coefficientField, hs, Set.image_pair, c₁, c₂]
  clear c₁ c₂ he
  clear_value ζ
  refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 fun y hy => ?_)
  · have h (n : ℕ) : ζ ^ n ∈ Subfield.closure {y : ℂ | y ^ 24 = 1} :=
      pow_mem (Subfield.subset_closure (show ζ ∈ {y : ℂ | y ^ 24 = 1} from h24)) n
    exact Set.pair_subset
      (div_mem (mul_mem (h 23) (h 22)) (div_mem (add_mem (one_mem _) (h 4)) (h 20)))
      (div_mem (mul_mem (h 23) (h 2)) (div_mem (add_mem (one_mem _) (h 20)) (h 4)))
  · obtain ⟨n, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
    refine pow_mem ?_ n
    have ha : (ζ ^ 4) ^ 2 = ζ ^ 4 - 1 := by linear_combination -ζ ^ 4 * h4 - h24
    have h₁ : 1 + ζ ^ 4 ≠ 0 := fun h => by
      rw [eq_neg_of_add_eq_zero_right h] at ha
      norm_num at ha
    have h₂ : 1 + ζ ^ 20 ≠ 0 := fun h => by
      rw [← h4] at h
      have h' : ζ ^ 4 = 2 := by linear_combination -h
      rw [h'] at ha
      norm_num at ha
    have e : ζ = -(2 * (ζ ^ 23 * ζ ^ 22 / ((1 + ζ ^ 4) / ζ ^ 20)) +
        ζ ^ 23 * ζ ^ 2 / ((1 + ζ ^ 20) / ζ ^ 4)) := by
      have h29 : ζ ^ 29 = ζ * ζ ^ 4 := by linear_combination ζ ^ 5 * h24
      have h36 : ζ ^ 36 = -1 := by linear_combination ζ ^ 12 * h24 + (ζ ^ 4 + 1) * ha
      field_simp
      rw [h29, h36, ← h4]
      linear_combination 2 * ζ * ha
    exact Set.mem_of_eq_of_mem e (neg_mem (add_mem (mul_mem (ofNat_mem _ 2)
      (Subfield.subset_closure (Or.inl rfl))) (Subfield.subset_closure (Or.inr rfl))))

/-- The coefficient for `A = 2`, `B = 4` and `b = 1` at a point `w`, with `z = exp (2πw)`. -/
theorem coefficient_two_four (hPQ : P + Q = 1) {w : ℂ}
    (hw : gluingFunction 2 4 (exp (2 * Real.pi * w)) = 1) :
    let z : ℂ := exp (2 * Real.pi * w)
    coefficient 2 4 1 1 P Q w = exp (Real.pi * I / 3) * ((1 - z) ^ 2 / (2 + 2 * z)) *
      exp ((2 * (2 * Real.pi * w - Real.pi * I) - 4 * log (1 - z)) * (5 - 2 * I * w) / 4) := by
  intro z
  have h := coefficient_one (P := P) (Q := Q) two_pos four_pos one_pos (by simpa using hPQ)
    (by simpa using hw)
  have hq : rootOfUnity 1 1 = 1 := by simpa using rootOfUnity_one_pow (n := 1) one_pos
  have hz : 1 - z ≠ 0 := sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one four_pos hw).symm
  have h1 : exp (Real.pi * I * (4 + 3 * 2 * (1 + 2) ^ 2 - 6) / 12) = exp (Real.pi * I / 3) :=
    exp_eq_exp_iff_exists_int.2 ⟨2, by push_cast; ring⟩
  have h2 : ((1 - z) ^ ((2 + 3) / 4 * 4 : ℂ)) = (1 - z) ^ 5 := by
    rw [← cpow_natCast]
    norm_num
  simp only [Nat.cast_one, Real.sqrt_one, ofReal_one, mul_one, div_one, Nat.cast_ofNat, hq,
    cyclicDilogFull, Finset.Icc_self, Finset.prod_singleton, pow_one, cpow_one, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, summand_zero, inv_one, h1] at h
  have h3 : 2 + 4 * z / (1 - z) = (2 + 2 * z) / (1 - z) := by
    rw [eq_div_iff hz, add_mul, div_mul_cancel₀ _ hz]
    ring
  rw [h, show exp (2 * Real.pi * w) = z from rfl, h2, h3]
  congr 1
  · field_simp
  · ring_nf

/-- Value. For `A = 2`, `B = 4` and `b = 1` the coefficient at `w = log ((√5 - 1) / 2) / π`, where
`exp (2πw) = (3 - √5) / 2`, is `exp (-πi/6) / (2√5)`. There the logarithm of `g(z)` is `-2πi`. -/
theorem coefficient_two_four_real (hPQ : P + Q = 1) :
    gluingFunction 2 4 (exp (2 * Real.pi * (Real.log ((√5 - 1) / 2) / Real.pi : ℝ))) = 1 ∧
      coefficient 2 4 1 1 P Q (Real.log ((√5 - 1) / 2) / Real.pi : ℝ) =
        exp (-(Real.pi * I / 6)) / (2 * √5) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 < (√5 - 1) / 2 := half_pos (sub_pos.2 (by rw [Real.lt_sqrt] <;> norm_num))
  have hu2 : 2 + 4 * ((√5 - 1) / 2) = 2 * √5 := by ring
  have hu : 1 - ((√5 - 1) / 2) ^ 2 = (√5 - 1) / 2 := by linear_combination -h5 / 4
  generalize (√5 - 1) / 2 = u at hu0 hu2 hu
  have hz : exp (2 * Real.pi * (Real.log u / Real.pi : ℝ)) = (u ^ 2 : ℝ) := by
    rw [← Real.exp_log (pow_pos hu0 2), Real.log_pow]
    push_cast
    exact congrArg exp (by field_simp)
  have hz1 : 1 - exp (2 * Real.pi * (Real.log u / Real.pi : ℝ)) = (u : ℝ) := by
    rw [hz, ← ofReal_one, ← ofReal_sub, hu]
  have hg : gluingFunction 2 4 (exp (2 * Real.pi * (Real.log u / Real.pi : ℝ))) = 1 := by
    rw [gluingFunction, hz1, hz]
    push_cast
    rw [neg_sq, ← pow_mul, div_self (pow_ne_zero 4 (ofReal_ne_zero.2 hu0.ne'))]
  refine ⟨hg, (coefficient_two_four hPQ hg).trans ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
  have h1 : exp ((2 * (2 * Real.pi * (Real.log u / Real.pi : ℝ) - Real.pi * I) - 4 * log u) *
      (5 - 2 * I * (Real.log u / Real.pi : ℝ)) / 4) = exp (-(5 * Real.pi * I / 2)) * (u : ℂ)⁻¹ := by
    rw [← exp_log (inv_ne_zero hu'), ← ofReal_inv, ← ofReal_log (inv_nonneg.2 hu0.le),
      ← ofReal_log hu0.le, Real.log_inv, ← exp_add]
    refine congrArg exp ?_
    push_cast
    field_simp
    linear_combination (8 * Real.pi * (Real.log u : ℂ)) * I_sq
  have h2 : exp (Real.pi * I / 3) * exp (-(5 * Real.pi * I / 2)) = exp (-(Real.pi * I / 6)) := by
    rw [← exp_add]
    exact exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
  have h3 : (u : ℂ) ^ 2 / (2 + 2 * (u ^ 2 : ℝ)) * (u : ℂ)⁻¹ = (2 * √5 : ℂ)⁻¹ := by
    have h : u ^ 2 / (2 + 2 * u ^ 2) * u⁻¹ = (2 * √5)⁻¹ := by
      rw [← hu2]
      field_simp
      linear_combination -2 * hu
    exact_mod_cast h
  rw [hz1, h1, hz]
  linear_combination (exp (Real.pi * I / 3) * exp (-(5 * Real.pi * I / 2))) * h3 +
    (2 * √5 : ℂ)⁻¹ * h2

/-- Value. For `A = 2`, `B = 4` and `b = 1` the field contains `i√5`. Without the power of `g(z)`
the coefficients would lie in the field generated by `√5` and `√-3`, which does not contain
`i√5`. -/
theorem I_mul_sqrt_five_mem (hPQ : P + Q = 1) (h0 : -(5 / 6 : ℝ) < h) (h1 : h < 0) :
    I * √5 ∈ coefficientField 2 4 1 1 P Q h := by
  obtain ⟨hg, hc⟩ := coefficient_two_four_real hPQ
  have hw : (2 * Real.pi * (I / 6) : ℂ) = Real.pi * I / 3 := by ring
  have hz := one_sub_exp_pi_div_three_mul_I
  have hz2 := (gluingFunction_one_two_eq_one_iff (exp (Real.pi * I / 3))).2 (Or.inl rfl)
  have hg' : gluingFunction 2 4 (exp (2 * Real.pi * (I / 6))) = 1 := by
    have h := congrArg (· ^ 2) hz2
    simpa [gluingFunction, hw, div_pow, ← pow_mul] using h
  have hc' : coefficient 2 4 1 1 P Q (I / 6) = exp (Real.pi * I / 3) *
      ((1 - exp (Real.pi * I / 3)) ^ 2 / (2 + 2 * exp (Real.pi * I / 3))) := by
    have hl : log (exp (-Real.pi * I / 3)) = -Real.pi * I / 3 := by
      refine log_exp ?_ ?_ <;> simp <;> linarith [Real.pi_pos]
    rw [coefficient_two_four hPQ hg', hw, hz, hl,
      show 2 * (Real.pi * I / 3 - Real.pi * I) - 4 * (-Real.pi * I / 3) = 0 by ring, zero_mul,
      zero_div, exp_zero, mul_one]
  have mem {w : ℂ} (hw : gluingFunction 2 4 (exp (2 * Real.pi * w)) = 1) (h2 : h < w.im)
      (h3 : w.im - h < 1) : coefficient 2 4 1 1 P Q w ∈ coefficientField 2 4 1 1 P Q h :=
    Subfield.subset_closure ⟨w, by simpa [saddles, h3] using ⟨hw, h2⟩, rfl⟩
  have m₁ := mem hg (by simpa using h1) (by simp; linarith)
  have m₂ := mem hg' (by simp; linarith) (by simp; linarith)
  have he : exp (-(Real.pi * I / 6)) = -I * exp (Real.pi * I / 3) := by
    rw [← exp_neg_pi_div_two_mul_I, ← exp_add]
    exact congrArg exp (by ring)
  rw [hc, he] at m₁
  rw [hc'] at m₂
  have hv1 := ne_one_of_gluingFunction_eq_one two_pos hz2
  have hv0 := exp_ne_zero (Real.pi * I / 3)
  generalize exp (Real.pi * I / 3) = v at *
  have hv : v ^ 2 = v - 1 := by
    rw [gluingFunction, div_eq_one_iff_eq (pow_ne_zero 2 (sub_ne_zero.2 hv1.symm))] at hz2
    linear_combination -hz2
  have hv' : v = (1 + (2 * (v * ((1 - v) ^ 2 / (2 + 2 * v))))⁻¹) / 2 := by
    rw [show (1 - v) ^ 2 = -v by linear_combination hv]
    field_simp
    linear_combination (2 * v + 1) * hv
  have e : I * √5 = -10 * (-I * v / (2 * √5)) / v := by
    have : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have h5 : (√5 : ℂ) ≠ 0 := fun h => by simp [h] at this
    field_simp
    linear_combination 2 * this
  rw [e]
  refine div_mem (mul_mem (neg_mem (ofNat_mem _ 10)) m₁) ?_
  rw [hv']
  exact div_mem (add_mem (one_mem _) (inv_mem (mul_mem (ofNat_mem _ 2) m₂))) (ofNat_mem _ 2)

/-- Property. All elements of the field are algebraic numbers. -/
theorem isAlgebraic_of_mem (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {y : ℂ} (hy : y ∈ coefficientField A B M N P Q h) : IsAlgebraic ℚ y :=
  isAlgebraic_of_mem_coefficientField hA hB hM hN (Subfield.closure_le.2 (Set.image_subset_iff.2
    fun _ hw => Published.Links.CoefficientField.coefficient_mem hB hM hN hMN P Q hw.1) hy)

end Published.StateIntegral.CoefficientFieldSanity
