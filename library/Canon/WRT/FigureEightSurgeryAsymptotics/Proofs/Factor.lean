import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogExponent
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The interpolation of the inverse products of sines

Over the strip `0 < Re α < π` the function `factor r` is holomorphic, satisfies
`factor r (α - π / r) = 2 sin α * factor r (α + π / r)`, takes the value `1 / sineProduct r a` at
`α = π (2 a + 1) / r`, and is `√(2 / r)` times the exponential of `factorExponent r`, which is
`r / (4 π) lob` plus a series in `r⁻¹` without constant term.

## Main definitions

* `WRT.FigureEightAsymptotics.factorExponent`: the exponent of `factor`.
* `WRT.FigureEightAsymptotics.factorCoeff`: the coefficients of its expansion.

## Main results

* `WRT.FigureEightAsymptotics.differentiableOn_factor`, `WRT.FigureEightAsymptotics.factor_sub`
* `WRT.FigureEightAsymptotics.factor_mul_factor_pi_sub`: the reflection.
* `WRT.FigureEightAsymptotics.factor_lattice`: the values at the lattice points.
* `WRT.FigureEightAsymptotics.hasExponentExpansion_factorExponent`: the expansion.
-/

noncomputable section

open Complex Set Filter VolumeConjecture.Expansion Canon.QuantumDilog
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The exponent of `factor r`, without the constant `√(2 / r)`. -/
def factorExponent (r : ℕ) (α : ℂ) : ℂ :=
  levelDilog ((r : ℝ) / 2) (α / π) - levelDilog ((r : ℝ) / 2) (1 / 2) +
    I * r * (α - π / 2) ^ 2 / (4 * π)

/-- The coefficient of `r⁻ⁱ` in the expansion of `factorExponent r`. -/
def factorCoeff (i : ℕ) (α : ℂ) : ℂ := 2 ^ i * (dilogCoeff i (α / π) - dilogCoeff i (1 / 2))

variable {r : ℕ} {α : ℂ}

/-- `factor` is `√(2 / r)` times the exponential of `factorExponent`. -/
theorem factor_eq (r : ℕ) (α : ℂ) :
    factor r α = (Real.sqrt (2 / r) : ℝ) * cexp (factorExponent r α) := rfl

/-- The level `r / 2` is at least `1`. -/
theorem one_le_half_level (hr : 2 ≤ r) : 1 ≤ (r : ℝ) / 2 := by
  rw [le_div_iff₀ two_pos, one_mul]
  exact_mod_cast hr

/-- The strip of the variable `α` over the strip of the dilogarithm. -/
theorem div_pi_mem_strip (h₀ : 0 < α.re) (h₁ : α.re < π) :
    0 < (α / π).re ∧ (α / π).re < 1 := by
  rw [div_ofReal_re]
  exact ⟨div_pos h₀ Real.pi_pos, (div_lt_one Real.pi_pos).2 h₁⟩

/-- The exponent is holomorphic on the strip. -/
theorem differentiableOn_factorExponent (hr : 2 ≤ r) :
    DifferentiableOn ℂ (factorExponent r) {α : ℂ | 0 < α.re ∧ α.re < π} :=
  (((differentiableOn_levelDilog (one_le_half_level hr)).comp
    (by fun_prop : Differentiable ℂ fun α : ℂ => α / (π : ℂ)).differentiableOn
      fun _ h => div_pi_mem_strip h.1 h.2).sub (differentiableOn_const _)).add
    (by fun_prop : Differentiable ℂ fun α : ℂ =>
      I * r * (α - π / 2) ^ 2 / (4 * π)).differentiableOn

/-- `factor` is holomorphic on the strip. -/
theorem differentiableOn_factor (hr : 2 ≤ r) :
    DifferentiableOn ℂ (factor r) {α : ℂ | 0 < α.re ∧ α.re < π} :=
  (differentiableOn_factorExponent hr).cexp.const_mul _

/-- **The difference equation.** -/
theorem factor_sub (hr : 2 ≤ r) (h₀ : π / r < α.re) (h₁ : α.re < π - π / r) :
    factor r (α - π / r) = 2 * Complex.sin α * factor r (α + π / r) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hπ := Real.pi_pos
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hq : π / r > 0 := by positivity
  have hd : 1 / (2 * ((r : ℝ) / 2)) = 1 / r := by ring
  have h := levelDilog_sub (one_le_half_level hr) (t := α / π)
    (by rw [hd, div_ofReal_re, lt_div_iff₀ hπ]; linarith [show 1 / (r : ℝ) * π = π / r by ring])
    (by rw [hd, div_ofReal_re, div_lt_iff₀ hπ]
        linarith [show (1 - 1 / (r : ℝ)) * π = π - π / r by ring])
  rw [show α / π - 1 / (2 * (((r : ℝ) / 2 : ℝ) : ℂ)) = (α - π / r) / π by push_cast; field_simp,
    show α / π + 1 / (2 * (((r : ℝ) / 2 : ℝ) : ℂ)) = (α + π / r) / π by push_cast; field_simp,
    show 2 * (π : ℂ) * I * (α / π) = 2 * I * α by field_simp] at h
  obtain ⟨hm0, hm1⟩ := div_pi_mem_strip (α := α) (by linarith) (by linarith)
  have hne : 1 - cexp (2 * I * α) ≠ 0 := by
    rw [show 2 * I * α = 2 * (π : ℂ) * I * (α / π) by field_simp]
    exact slitPlane_ne_zero (one_sub_exp_mem_slitPlane (α / π) hm0 hm1)
  simp only [factor_eq, factorExponent]
  rw [show levelDilog ((r : ℝ) / 2) ((α - π / r) / π) =
      log (1 - cexp (2 * I * α)) + levelDilog ((r : ℝ) / 2) ((α + π / r) / π) by rw [← h]; ring]
  set D := levelDilog ((r : ℝ) / 2) ((α + π / r) / π)
  set D₀ := levelDilog ((r : ℝ) / 2) (1 / 2)
  rw [show log (1 - cexp (2 * I * α)) + D - D₀ + I * r * (α - π / r - π / 2) ^ 2 / (4 * π) =
      log (1 - cexp (2 * I * α)) + (-(α * I) + π / 2 * I) +
        (D - D₀ + I * r * (α + π / r - π / 2) ^ 2 / (4 * π)) by field_simp; ring,
    exp_add, exp_add, exp_add, exp_log hne, exp_pi_div_two_mul_I, Complex.sin, neg_mul,
    exp_neg, show 2 * I * α = α * I + α * I by ring, exp_add]
  field_simp

/-- The value of Faddeev's integral at the centre. -/
theorem levelDilog_one_half (hr : 2 ≤ r) :
    levelDilog ((r : ℝ) / 2) (1 / 2) = π * I * r / 48 + π * I / (12 * r) := by
  have h := levelDilog_add_one_sub (one_le_half_level hr) (t := 1 / 2)
    (by norm_num) (by norm_num)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  push_cast at h
  linear_combination (1 / 2 : ℂ) * h

/-- The reflection of the exponent. -/
theorem factorExponent_add_pi_sub (hr : 2 ≤ r) (h₀ : 0 < α.re) (h₁ : α.re < π) :
    factorExponent r α + factorExponent r (π - α) = 0 := by
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨h0, h1⟩ := div_pi_mem_strip h₀ h₁
  have h := levelDilog_add_one_sub (one_le_half_level hr) h0 h1
  rw [show 1 - α / π = (π - α) / π by field_simp] at h
  push_cast at h
  simp only [factorExponent, levelDilog_one_half hr]
  linear_combination (norm := (field_simp; ring)) h

/-- **The reflection.** -/
theorem factor_mul_factor_pi_sub (hr : 2 ≤ r) (h₀ : 0 < α.re) (h₁ : α.re < π) :
    factor r α * factor r (π - α) = 2 / r := by
  rw [factor_eq, factor_eq, mul_mul_mul_comm, ← exp_add, factorExponent_add_pi_sub hr h₀ h₁,
    exp_zero, mul_one, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- The value at the first lattice point. -/
theorem factor_pi_div (hr : 2 ≤ r) : factor r (π / r) = 1 := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := levelDilog_endpoint (one_le_half_level hr)
  rw [show (1 : ℂ) / (2 * (((r : ℝ) / 2 : ℝ) : ℂ)) = π / r / π by push_cast; field_simp] at h
  push_cast at h
  have he : factorExponent r (π / r) = (((Real.log ((r : ℝ) / 2)) / 2 : ℝ) : ℂ) := by
    simp only [factorExponent, h, levelDilog_one_half hr]
    push_cast
    field_simp
    ring
  rw [factor_eq, he, ← ofReal_exp, ← ofReal_mul, ← ofReal_one]
  refine congrArg _ ?_
  rw [show Real.log ((r : ℝ) / 2) / 2 = Real.log (Real.sqrt ((r : ℝ) / 2)) from
      (Real.log_sqrt (by positivity)).symm, Real.exp_log (Real.sqrt_pos.2 (by positivity)),
    ← Real.sqrt_mul (by positivity), show 2 / (r : ℝ) * (r / 2) = 1 by field_simp,
    Real.sqrt_one]

/-- **The values at the lattice points.** -/
theorem factor_lattice {a : ℕ} (ha : 2 * a + 1 < r) :
    factor r (π * (2 * a + 1) / r) = (((sineProduct r a)⁻¹ : ℝ) : ℂ) := by
  induction a with
  | zero => simpa [sineProduct] using factor_pi_div (r := r) (by omega)
  | succ a ih =>
    have hr : 2 ≤ r := by omega
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    have hπ := Real.pi_pos
    set x : ℝ := 2 * π * (a + 1) / r with hx
    have hx1 : x < π - π / r := by
      have h2 : (2 * (a : ℝ) + 3) < r := by exact_mod_cast (by omega : 2 * a + 3 < r)
      rw [hx, show π - π / r = π * ((r : ℝ) - 1) / r by field_simp,
        div_lt_div_iff_of_pos_right hr0]
      nlinarith
    have hx0 : π / r < x := by
      rw [hx, div_lt_div_iff_of_pos_right hr0]
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) hx0)
        (by linarith [show 0 < π / (r : ℝ) by positivity])
    have h := factor_sub hr (α := (x : ℂ)) (by simpa using hx0) (by simpa using hx1)
    rw [show (x : ℂ) - π / r = π * (2 * a + 1) / r by rw [hx]; push_cast; field_simp; ring,
      show (x : ℂ) + π / r = π * (2 * (a + 1 : ℕ) + 1) / r by
        rw [hx]; push_cast; field_simp,
      ih (by omega), ← ofReal_sin] at h
    rw [sineProduct, Finset.prod_range_succ, ← sineProduct,
      show 2 * Real.sin (2 * π * ((a : ℝ) + 1) / r) = 2 * Real.sin x by rw [hx], mul_inv]
    push_cast at h ⊢
    have hs : Complex.sin (x : ℂ) ≠ 0 := by
      rw [← ofReal_sin]; exact ofReal_ne_zero.2 hsin.ne'
    rw [h]
    field_simp

/-- The coefficients are holomorphic on the strip. -/
theorem differentiableOn_factorCoeff (i : ℕ) :
    DifferentiableOn ℂ (factorCoeff i) {α : ℂ | 0 < α.re ∧ α.re < π} :=
  (((differentiableOn_dilogCoeff i).comp
    (by fun_prop : Differentiable ℂ fun α : ℂ => α / (π : ℂ)).differentiableOn
      fun _ h => div_pi_mem_strip h.1 h.2).sub (differentiableOn_const _)).const_mul _

/-- The expansion has no constant term. -/
theorem factorCoeff_zero (α : ℂ) : factorCoeff 0 α = 0 := by
  simp [factorCoeff, dilogCoeff_zero]

/-- **The expansion of the exponent.** -/
theorem hasExponentExpansion_factorExponent :
    HasExponentExpansion {α : ℂ | 0 < α.re ∧ α.re < π} factorExponent
      (fun α => lob α / (4 * π)) factorCoeff := by
  have hd := hasExponentExpansion_levelDilog_half
  have hmaps : MapsTo (fun α : ℂ => α / (π : ℂ)) {α : ℂ | 0 < α.re ∧ α.re < π}
      {t : ℂ | 0 < t.re ∧ t.re < 1} := fun α h => div_pi_mem_strip h.1 h.2
  have h := ((hd.comp (by fun_prop) hmaps).sub
      (hd.comp (continuous_const.continuousOn (s := {α : ℂ | 0 < α.re ∧ α.re < π}))
        (fun _ _ => (show (0 : ℝ) < (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re < 1 by norm_num)))).add
    (hasExponentExpansion_mul_add _ (fun α : ℂ => I * (α - π / 2) ^ 2 / (4 * π)) fun _ => 0)
  refine h.congr (Eventually.of_forall fun N α _ => ?_) (fun α _ => ?_) fun i α _ => ?_
  · simp only [factorExponent]
    ring
  · simp only [lob]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [factorCoeff_zero, dilogCoeff_zero]
    · simp [factorCoeff, hi, mul_sub]

end WRT.FigureEightAsymptotics

end
