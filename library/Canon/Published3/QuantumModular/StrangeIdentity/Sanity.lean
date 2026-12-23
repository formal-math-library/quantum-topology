import Canon.Lemmas.EichlerIntegral.KontsevichFunction
import Canon.Published3.QuantumModular.RadialLimit
import Canon.Published3.QuantumModular.StrangeIdentity

/-!
# Tests for the two sides of Zagier's strange identity

* Values: Kontsevich's function is `1` at `0` and `3 exp (πi / 24)` at `1 / 2`.
* Properties: the terms that are left out vanish, and a translation by `1` multiplies the function
  by `exp (πi / 12)`.
* Theorem: at every rational number the Eichler integral of the eta function has Kontsevich's
  function as radial limit.
-/

noncomputable section

namespace Published3.StrangeIdentitySanity

open Complex Filter
open scoped Real Topology UpperHalfPlane

/-- Value. At `0` the root of unity is `1` and only the first term is left. -/
theorem kontsevichFunction_zero : kontsevichFunction 0 = 1 := by
  simp [kontsevichFunction, Ring.qPochhammer]

/-- Value. At `1 / 2` the root of unity is `-1` and the sum is `1 + 2`. -/
theorem kontsevichFunction_half : kontsevichFunction (1 / 2) = 3 * exp (π * I / 24) := by
  have hd : (1 / 2 : ℚ).den = 2 := by decide +kernel
  have hq : exp (2 * π * I * ((1 / 2 : ℚ) : ℂ)) = -1 := by
    rw [← exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have he : exp (2 * π * I * ((1 / 2 : ℚ) : ℂ) / 24) = exp (π * I / 24) := by
    congr 1
    push_cast
    ring
  rw [kontsevichFunction, hd, hq, he, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Ring.qPochhammer, Finset.prod_range_zero, Finset.prod_range_one]
  ring

/-- Property. The terms from the denominator of `x` on vanish. -/
theorem qPochhammer_eq_zero (x : ℚ) {n : ℕ} (hn : x.den ≤ n) :
    Ring.qPochhammer (exp (2 * π * I * x)) (exp (2 * π * I * x)) n = 0 := by
  have hx := x.den_pos
  refine Finset.prod_eq_zero (i := x.den - 1) (Finset.mem_range.mpr (by omega)) ?_
  rw [← pow_succ', Nat.sub_add_cancel hx, (isPrimitiveRoot_exp_rat x).pow_eq_one, sub_self]

/-- Property. A translation by `1` multiplies Kontsevich's function by `exp (πi / 12)`. -/
theorem kontsevichFunction_add_one (x : ℚ) :
    kontsevichFunction (x + 1) = exp (π * I / 12) * kontsevichFunction x := by
  have hq : exp (2 * π * I * ((x + 1 : ℚ) : ℂ)) = exp (2 * π * I * x) := by
    push_cast
    rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have hd : (x + 1).den = x.den := by
    have h := isPrimitiveRoot_exp_rat (x + 1)
    rw [hq] at h
    exact h.unique (isPrimitiveRoot_exp_rat x)
  rw [kontsevichFunction, kontsevichFunction, hq, hd, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- Value. The coefficients of the Eichler integral are `1` at `± 1`, `-1` at `± 5` and `0` at the
other classes modulo `12`. -/
theorem etaEichlerIntegral_eq (τ : ℍ) :
    etaEichlerIntegral τ = -(1 / 2) * ∑' n : ℕ, (n : ℂ) *
      (if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0) *
        exp (2 * π * I * τ * (n ^ 2 / 24)) := by
  have hχ (n : ℕ) : (QuantumModular.minimalModelSign 2 3 1 1 ((n : ZMod 12).val : ℤ) : ℂ) =
      if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0 := by
    have h : QuantumModular.minimalModelSign 2 3 1 1 ((n : ZMod 12).val : ℤ) =
        if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0 := by
      rw [ZMod.val_natCast]
      have hn := Nat.mod_lt n (show 0 < 12 by norm_num)
      generalize n % 12 = r at hn ⊢
      interval_cases r <;> decide +kernel
    rw [h]
    split_ifs <;> simp
  refine congrArg (-(1 / 2) * ·) (tsum_congr fun n => ?_)
  rw [← hχ, pow_one]
  congr 2
  push_cast
  ring

/-- Theorem. The strange identity: at every rational number the Eichler integral of the eta function
has the value of Kontsevich's function as radial limit. -/
theorem radialLimit_etaEichlerIntegral (x : ℚ) :
    radialLimit etaEichlerIntegral x = kontsevichFunction x := by
  have hδ : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h := EichlerIntegral.tendsto_etaEichler x one_pos hδ
    (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by
      simpa [abs_of_pos ht] using ht)
  have hk : EichlerIntegral.kontsevichPhi x = kontsevichFunction x := by
    rw [EichlerIntegral.kontsevichPhi, kontsevichFunction]
    congr 1
    · congr 1
      ring
    · simp only [Ring.qPochhammer, pow_succ']
  rw [← hk]
  refine Tendsto.limUnder_eq (h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_))
  have him : 0 < ((x : ℂ) + t * I).im := by
    rw [← ofReal_ratCast]
    simpa using ht
  beta_reduce
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, etaEichlerIntegral_eq,
    EichlerIntegral.etaEichler]
  refine congrArg (-(1 / 2) * ·) (tsum_congr fun n => ?_)
  congr 2
  · rw [EichlerIntegral.sign12]
    split_ifs <;> simp
  · change _ = 2 * π * I * ((x : ℂ) + t * I) * (n ^ 2 / 24)
    ring

end Published3.StrangeIdentitySanity

end
