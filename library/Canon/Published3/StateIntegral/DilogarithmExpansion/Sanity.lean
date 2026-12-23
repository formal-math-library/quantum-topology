/-
Tests for the asymptotic expansion of the quantum dilogarithm.
-/
import Canon.Lemmas.Links3.StateIntegral.DilogNegExp
import Canon.Published3.StateIntegral.DilogarithmExpansion

/-!
# Tests

* The first two coefficients, and the leading term of Faddeev's quantum dilogarithm.
* At `x = 0` the coefficients from the third on vanish, and the expansion gives the exact value
  `Φ_b(0)` for every `b`.
* The expansion satisfies the difference equation of the quantum dilogarithm in every order.
-/

namespace Published3.QuantumDilogarithmCoeffSanity

open Complex Filter Finset Topology Published3.Links
open scoped Nat Real

/-- The first coefficient is the classical dilogarithm. -/
theorem quantumDilogarithmCoeff_zero (x : ℂ) : quantumDilogarithmCoeff 0 x = dilog (-exp x) := by
  simp [quantumDilogarithmCoeff]

/-- **The leading term of the quantum dilogarithm**, with an error that is uniform on closed
strips. -/
theorem exists_faddeevPhi_eq {Y : ℝ} (hY : Y < π) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : ℂ, |x.im| ≤ Y → ∃ R : ℂ, ‖R‖ ≤ C * b ^ 2 ∧
      faddeevPhi b (x / (2 * π * b)) =
        exp (quantumDilogarithmCoeff 0 x / (2 * π * I * b ^ 2) + R) := by
  obtain ⟨C, hC⟩ := QuantisationTheory.FiveTwo.exists_faddeevPhi_semiclassical_strip hY
  refine ⟨C, fun b hb hb1 x hx => ?_⟩
  obtain ⟨R, hR, h⟩ := hC b hb hb1 x hx
  refine ⟨R, hR, ?_⟩
  rw [h, AndersenKashaev.sinhMoment_zero (hx.trans_lt hY), quantumDilogarithmCoeff_zero]
  congr 2
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  field_simp
  rw [I_sq]
  ring

/-- The second coefficient. -/
theorem quantumDilogarithmCoeff_one {x : ℂ} (hx : |x.im| < π) :
    quantumDilogarithmCoeff 1 x = exp x / (24 * (1 + exp x)) := by
  have h : (Polynomial.bernoulli 2).eval (1 / 2) = -1 / 12 := by
    simp [Polynomial.bernoulli, sum_range_succ, bernoulli_two]
    norm_num
  have h1 := slitPlane_ne_zero (AndersenKashaev.one_add_exp_mem_slitPlane hx)
  rw [quantumDilogarithmCoeff, mul_one, h, iteratedDeriv_succ, iteratedDeriv_one,
    (deriv_deriv_dilog_neg_exp hx).self_of_nhds]
  push_cast
  field_simp
  norm_num

/-- At `0` the coefficients from the third on vanish. -/
theorem quantumDilogarithmCoeff_at_zero (n : ℕ) : quantumDilogarithmCoeff (n + 2) 0 = 0 := by
  set s : ℂ → ℂ := fun y => -(exp y / (1 + exp y))
  have hs : (fun y => s (-y)) =ᶠ[𝓝 0] fun y => -1 - s y := by
    have : ∀ᶠ y in 𝓝 (0 : ℂ), 1 + exp y ≠ 0 :=
      (by fun_prop : ContinuousAt (fun y : ℂ => 1 + exp y) 0).eventually_ne (by norm_num)
    filter_upwards [this] with y hy
    have := exp_ne_zero y
    simp only [s, exp_neg]
    rw [show 1 + (exp y)⁻¹ = (1 + exp y) / exp y by field_simp; ring]
    field_simp
    ring
  have h := hs.iteratedDeriv_eq (2 * n + 2)
  rw [iteratedDeriv_comp_neg, iteratedDeriv_const_sub (by omega), neg_zero,
    (by simp [parity_simps] : Even (2 * n + 2)).neg_one_pow, one_smul, iteratedDeriv_neg] at h
  rw [quantumDilogarithmCoeff, show 2 * (n + 2) = 2 * n + 2 + 1 + 1 by ring, iteratedDeriv_succ',
    iteratedDeriv_succ', (deriv_deriv_dilog_neg_exp (by simp [Real.pi_pos])).iteratedDeriv_eq]
  exact mul_eq_zero_of_right _ (self_eq_neg.1 h)

/-- **The exact value** `Φ_b(0)` is given by the first two terms of the expansion, the others being
`0`. -/
theorem faddeevPhi_zero_eq {b : ℝ} (hb : 0 < b) (N : ℕ) :
    faddeevPhi b 0 = exp (∑ n ∈ range (N + 2), quantumDilogarithmCoeff n 0 *
      (2 * π * I * b ^ 2) ^ (2 * n - 1 : ℤ)) := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [StateIntegral.faddeevPhi_zero hb, sum_range_succ', sum_range_succ', sum_eq_zero fun n _ => by
    rw [quantumDilogarithmCoeff_at_zero, zero_mul], quantumDilogarithmCoeff_zero,
    quantumDilogarithmCoeff_one (by simp [Real.pi_pos]), exp_zero, dilog_neg_one]
  congr 1
  norm_num
  field_simp
  ring

open PowerSeries in
/-- The numbers `B_{2n}(1/2) / (2n)!` are the coefficients of `X / (2 sinh (X / 2))`. -/
theorem sum_bernoulli_half (k : ℕ) :
    ∑ m ∈ range (k + 1), (2 * (1 / 2) ^ (2 * m + 1) / (2 * m + 1)! : ℚ) *
      ((Polynomial.bernoulli (2 * (k - m))).eval (1 / 2) / (2 * (k - m))!) =
      if k = 0 then 1 else 0 := by
  set F : ℚ⟦X⟧ := mk fun n => Polynomial.aeval (1 / 2 : ℚ) ((1 / n ! : ℚ) • Polynomial.bernoulli n)
  set P : ℚ⟦X⟧ := rescale (1 / 2 : ℚ) (exp ℚ)
  set Q : ℚ⟦X⟧ := rescale (-(1 / 2) : ℚ) (exp ℚ)
  have hF : (P - Q) * F = X := by
    have h : F * (exp ℚ - 1) = X * P := Polynomial.bernoulli_generating_function (1 / 2 : ℚ)
    have h1 : P * Q = 1 := by
      rw [exp_mul_exp_eq_exp_add]
      simp
    have h2 : P * P = exp ℚ := by
      rw [exp_mul_exp_eq_exp_add]
      norm_num
    linear_combination Q * h + (X - F * P) * h1 + F * Q * h2
  have hsplit (f : ℕ → ℚ) (n : ℕ) :
      ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [mul_add_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]
  have hc := congrArg (coeff (2 * k + 1)) hF
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (2 * k + 1).succ = 2 * (k + 1) by
    omega, hsplit, coeff_X] at hc
  rw [← if_congr (by omega : 2 * k + 1 = 1 ↔ k = 0) rfl rfl, ← hc]
  refine sum_congr rfl fun m hm => ?_
  have hm' : 2 * k + 1 - (2 * m + 1) = 2 * (k - m) := by omega
  simp only [P, Q, F, map_sub, coeff_rescale, coeff_exp, coeff_mk, hm', Algebra.algebraMap_self,
    RingHom.id_apply, map_smul, smul_eq_mul, Polynomial.coe_aeval_eq_eval]
  rw [(even_two_mul m).neg_pow, (odd_two_mul_add_one m).neg_pow]
  ring

/-- **The difference equation** `log Φ_b((x - πi b²) / 2πb) - log Φ_b((x + πi b²) / 2πb) =
log (1 + exp x)` of the quantum dilogarithm holds in every order of the asymptotic expansion: the
coefficients of `(2πi b²) ^ (2k)` on both sides agree. -/
theorem difference_equation (k : ℕ) {x : ℂ} (hx : |x.im| < π) :
    -∑ m ∈ range (k + 1), (2 * (1 / 2) ^ (2 * m + 1) / (2 * m + 1)! : ℂ) *
      iteratedDeriv (2 * m + 1) (quantumDilogarithmCoeff (k - m)) x =
      if k = 0 then log (1 + exp x) else 0 := by
  set f : ℂ → ℂ := fun y => dilog (-exp y)
  have h (m : ℕ) (hm : m ∈ range (k + 1)) :
      iteratedDeriv (2 * m + 1) (quantumDilogarithmCoeff (k - m)) x =
        (((Polynomial.bernoulli (2 * (k - m))).eval (1 / 2) / (2 * (k - m))! : ℚ) : ℂ) *
          iteratedDeriv (2 * k + 1) f x := by
    have e : 2 * k + 1 = 2 * m + 1 + 2 * (k - m) := by
      have := mem_range.1 hm
      omega
    rw [e, iteratedDeriv_eq_iterate (n := 2 * m + 1 + 2 * (k - m)), Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
    exact iteratedDeriv_const_mul_field _ _
  rw [sum_congr rfl fun m hm => by rw [h m hm, ← mul_assoc], ← sum_mul]
  have hs := congrArg (Rat.cast (K := ℂ)) (sum_bernoulli_half k)
  push_cast at hs ⊢
  rw [hs]
  split_ifs with hk
  · rw [hk, mul_zero, zero_add, iteratedDeriv_one, (hasDerivAt_dilog_neg_exp hx).deriv,
      Rat.cast_one]
    ring
  · simp

end Published3.QuantumDilogarithmCoeffSanity
