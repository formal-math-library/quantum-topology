import Canon.RingTheory.PowerSeries.QDilogarithmSeries
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# Tests for `qDilogarithmSeries`

The first coefficients are computed, the difference equation
`L₂(q² x; q) - L₂(x; q) = log (1 + q x)` is proved, and the logarithm of the quantum dilogarithm
`Ψ_q` is shown to be `L₂(x; q)`, both for the complex parameter `q = 2` and for a formal `q`.
-/

namespace qDilogarithmSeries.Sanity

open PowerSeries

variable {K : Type*} [Field K]

/-- The constant coefficient is zero. -/
theorem coeff_zero (q : K) : coeff 0 (qDilogarithmSeries q) = 0 := by
  simp [qDilogarithmSeries]

/-- The coefficient of `x` is `1 / (q - q⁻¹)`. -/
theorem coeff_one (q : K) : coeff 1 (qDilogarithmSeries q) = 1 / (q - q⁻¹) := by
  simp [qDilogarithmSeries]

/-- The coefficient of `x ^ 2` is `-1 / (2 (q ^ 2 - q ^ (-2)))`. -/
theorem coeff_two (q : K) :
    coeff 2 (qDilogarithmSeries q) = -1 / (2 * (q ^ 2 - (q ^ 2)⁻¹)) := by
  norm_num [qDilogarithmSeries]

/-- At `q = 2` the coefficient of `x` is `2 / 3`. -/
theorem coeff_one_two : coeff 1 (qDilogarithmSeries (2 : ℚ)) = 2 / 3 := by
  norm_num [qDilogarithmSeries]

/-- At `q = 2` the coefficient of `x ^ 2` is `-2 / 15`. -/
theorem coeff_two_two : coeff 2 (qDilogarithmSeries (2 : ℚ)) = -2 / 15 := by
  norm_num [qDilogarithmSeries]

/-- At `q = 2` the coefficient of `x ^ 3` is `8 / 189`. -/
theorem coeff_three_two : coeff 3 (qDilogarithmSeries (2 : ℚ)) = 8 / 189 := by
  norm_num [qDilogarithmSeries]

/-- At the excluded parameter `q = 1` every denominator vanishes and the series is zero. -/
theorem at_one : qDilogarithmSeries (1 : K) = 0 := by
  ext n
  simp [qDilogarithmSeries]

/-- The difference equation `L₂(q² x; q) - L₂(x; q) = log (1 + q x)`. -/
theorem rescale_sub [CharZero K] (q : K) (hq : ∀ n : ℕ, 1 ≤ n → q ^ n - (q ^ n)⁻¹ ≠ 0) :
    rescale (q ^ 2) (qDilogarithmSeries q) - qDilogarithmSeries q = rescale q (log K) := by
  ext n
  rw [map_sub, coeff_rescale, coeff_rescale, coeff_log]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [qDilogarithmSeries]
  · have h0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hq 1 le_rfl (by simp)
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
    have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 h0
    have h1 := hq n hn
    simp only [qDilogarithmSeries, coeff_mk, if_neg h0]
    have : algebraMap ℚ K ((-1 : ℚ) ^ (n + 1) / n) = (-1 : K) ^ (n + 1) / n := by
      simp
    rw [this, ← pow_mul, mul_comm 2 n, pow_mul]
    generalize q ^ n = a at hqn h1
    have h2 : a ^ 2 - 1 ≠ 0 := by
      intro h
      apply h1
      field_simp
      linear_combination h
    have h3 : a - a⁻¹ = (a ^ 2 - 1) / a := by
      field_simp
    rw [h3]
    field_simp

/-- The quantum dilogarithm `Ψ_q`, the power series whose coefficient of `x ^ n` is
`q ^ (-n (n - 1) / 2) / ((q - q⁻¹) (q ^ 2 - q ^ (-2)) ⋯ (q ^ n - q ^ (-n)))`. -/
noncomputable def quantumDilogarithm (q : K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    (q ^ (n * (n - 1) / 2))⁻¹ / ∏ i ∈ Finset.range n, (q ^ (i + 1) - (q ^ (i + 1))⁻¹)

theorem ne_zero_of_param {q : K} (hq : ∀ n : ℕ, 1 ≤ n → q ^ n - (q ^ n)⁻¹ ≠ 0) : q ≠ 0 := by
  rintro rfl
  exact hq 1 le_rfl (by simp)

theorem pow_ne_one_of_param {q : K} (hq : ∀ n : ℕ, 1 ≤ n → q ^ n - (q ^ n)⁻¹ ≠ 0) (n : ℕ) :
    q ^ (2 * (n + 1)) - 1 ≠ 0 := by
  have h1 := hq (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have h0 : q ^ (n + 1) ≠ 0 := pow_ne_zero _ (ne_zero_of_param hq)
  rw [mul_comm, pow_mul]
  generalize q ^ (n + 1) = a at h0 h1
  intro h
  apply h1
  field_simp
  linear_combination h

theorem coeff_quantumDilogarithm_succ (q : K) (hq : ∀ n : ℕ, 1 ≤ n → q ^ n - (q ^ n)⁻¹ ≠ 0)
    (n : ℕ) :
    coeff (n + 1) (quantumDilogarithm q) * (q ^ (2 * (n + 1)) - 1) =
      q * coeff n (quantumDilogarithm q) := by
  have hq0 := ne_zero_of_param hq
  have h1 := hq (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have h2 := pow_ne_one_of_param hq n
  have hP : ∏ i ∈ Finset.range n, (q ^ (i + 1) - (q ^ (i + 1))⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => hq (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
  have e : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := Nat.triangle_succ n
  simp only [quantumDilogarithm, coeff_mk]
  rw [Finset.prod_range_succ, e, pow_add]
  have hb : q ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ hq0
  have ha : q ^ n ≠ 0 := pow_ne_zero _ hq0
  rw [mul_comm 2 (n + 1), pow_mul] at h2 ⊢
  rw [pow_succ q n] at h1 h2 ⊢
  generalize q ^ (n * (n - 1) / 2) = b at hb
  generalize q ^ n = a at ha h1 h2
  generalize ∏ i ∈ Finset.range n, (q ^ (i + 1) - (q ^ (i + 1))⁻¹) = P at hP
  have h3 : a * q - (a * q)⁻¹ = ((a * q) ^ 2 - 1) / (a * q) := by
    field_simp
  have h2' : a ^ 2 * q ^ 2 - 1 ≠ 0 := by rwa [mul_pow] at h2
  rw [h3]
  field_simp

theorem quantumDilogarithm_rescale (q : K) (hq : ∀ n : ℕ, 1 ≤ n → q ^ n - (q ^ n)⁻¹ ≠ 0) :
    rescale (q ^ 2) (quantumDilogarithm q) = (1 + C q * X) * quantumDilogarithm q := by
  ext n
  rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, ← coeff_quantumDilogarithm_succ q hq n, ← pow_mul]
    ring

theorem eq_zero_of_rescale (q : K) (hq : ∀ n : ℕ, q ^ (2 * (n + 1)) - 1 ≠ 0) (G : PowerSeries K)
    (h : C (q ^ 2) * rescale (q ^ 2) G = (1 + C q * X) * G) : G = 0 := by
  ext n
  rw [map_zero]
  have key : ∀ n, (coeff n) (C (q ^ 2) * rescale (q ^ 2) G) = coeff n ((1 + C q * X) * G) :=
    fun n => by rw [h]
  simp only [coeff_C_mul, coeff_rescale, add_mul, one_mul, map_add, mul_assoc] at key
  induction n with
  | zero =>
    have h0 := key 0
    rw [coeff_zero_X_mul, mul_zero, add_zero] at h0
    have : (q ^ (2 * (0 + 1)) - 1) * coeff 0 G = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left (hq 0)
  | succ n ih =>
    have h0 := key (n + 1)
    rw [coeff_succ_X_mul, ih, mul_zero, add_zero] at h0
    have : (q ^ (2 * (n + 1 + 1)) - 1) * coeff (n + 1) G = 0 := by
      rw [← pow_mul] at h0
      linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left (hq (n + 1))

theorem derivative_rescale (a : K) (f : PowerSeries K) :
    d⁄dX K (rescale a f) = C a * rescale a (d⁄dX K f) := by
  ext n
  rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative]
  ring

theorem geom_mul [CharZero K] :
    (mk fun n => algebraMap ℚ K ((-1 : ℚ) ^ n)) * (1 + X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mk, coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    simp [pow_succ]

theorem derivative_logOf_mul [CharZero K] (f : PowerSeries K) (hf : constantCoeff f = 1) :
    d⁄dX K (logOf f) * f = d⁄dX K f := by
  have hs : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h1 : (mk fun n => algebraMap ℚ K ((-1 : ℚ) ^ n)).subst (f - 1) * f = 1 := by
    have := congrArg (substAlgHom hs) (geom_mul (K := K))
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs] at this
    simpa using this
  rw [logOf_eq, derivative_subst hs, deriv_log, map_sub, derivative_one, sub_zero]
  linear_combination d⁄dX K f * h1

theorem logOf_quantumDilogarithm [CharZero K] (q : K)
    (hq : ∀ n : ℕ, 1 ≤ n → q ^ n - (q ^ n)⁻¹ ≠ 0) :
    logOf (quantumDilogarithm q) = qDilogarithmSeries q := by
  have hΨ0 : constantCoeff (quantumDilogarithm q) = 1 := by
    simp [quantumDilogarithm, ← coeff_zero_eq_constantCoeff_apply]
  have hΨ : quantumDilogarithm q ≠ 0 := by
    intro h
    rw [h, map_zero] at hΨ0
    exact zero_ne_one hΨ0
  have hA : (C (q ^ 2) * rescale (q ^ 2) (d⁄dX K (qDilogarithmSeries q)) -
      d⁄dX K (qDilogarithmSeries q)) * (1 + C q * X) = C q := by
    have h1 := congrArg (d⁄dX K) (rescale_sub q hq)
    rw [map_sub, derivative_rescale, derivative_rescale, deriv_log] at h1
    rw [h1, mul_assoc, ← rescale_X, ← map_one (rescale q), ← map_add, ← map_mul, geom_mul,
      map_one, mul_one]
  have hD : C (q ^ 2) * rescale (q ^ 2) (d⁄dX K (quantumDilogarithm q)) =
      C q * quantumDilogarithm q + (1 + C q * X) * d⁄dX K (quantumDilogarithm q) := by
    rw [← derivative_rescale, quantumDilogarithm_rescale q hq, Derivation.leibniz, map_add,
      derivative_one, zero_add, Derivation.leibniz, derivative_C, derivative_X]
    simp only [smul_eq_mul]
    ring
  have hF : d⁄dX K (quantumDilogarithm q) -
      d⁄dX K (qDilogarithmSeries q) * quantumDilogarithm q = 0 := by
    apply eq_zero_of_rescale q (pow_ne_one_of_param hq)
    rw [map_sub, map_mul, quantumDilogarithm_rescale q hq]
    linear_combination hD - quantumDilogarithm q * hA
  apply derivative.ext
  · apply mul_right_cancel₀ hΨ
    rw [derivative_logOf_mul _ hΨ0]
    exact sub_eq_zero.1 hF
  · rw [constantCoeff_logOf hΨ0]
    simp [qDilogarithmSeries, ← coeff_zero_eq_constantCoeff_apply]

theorem two_param (n : ℕ) (hn : 1 ≤ n) : (2 : ℂ) ^ n - ((2 : ℂ) ^ n)⁻¹ ≠ 0 := by
  have h0 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  intro h
  have h1 : ((2 : ℂ) ^ n) ^ 2 = 1 := by
    field_simp at h
    linear_combination h
  have h2 : ((2 ^ (n * 2) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    push_cast
    rw [pow_mul]
    exact h1
  have h3 : 2 ^ (n * 2) = 1 := Nat.cast_injective h2
  have h4 : 1 < 2 ^ (n * 2) := Nat.one_lt_two_pow (by omega)
  omega

theorem X_param (n : ℕ) (hn : 1 ≤ n) :
    (RatFunc.X : RatFunc ℂ) ^ n - ((RatFunc.X : RatFunc ℂ) ^ n)⁻¹ ≠ 0 := by
  have h0 : (RatFunc.X : RatFunc ℂ) ^ n ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  intro h
  have h1 : ((RatFunc.X : RatFunc ℂ) ^ n) ^ 2 = 1 := by
    field_simp at h
    linear_combination h
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ))] at h1
  have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℂ h1)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  omega

/-- The relation to the quantum dilogarithm at the complex parameter `q = 2`. -/
theorem logOf_quantumDilogarithm_two :
    logOf (quantumDilogarithm (2 : ℂ)) = qDilogarithmSeries (2 : ℂ) :=
  logOf_quantumDilogarithm 2 two_param

/-- The relation to the quantum dilogarithm for a formal parameter: `q` is the variable of the
field of rational functions over `ℂ`. -/
theorem logOf_quantumDilogarithm_X :
    logOf (quantumDilogarithm (RatFunc.X : RatFunc ℂ)) = qDilogarithmSeries RatFunc.X :=
  logOf_quantumDilogarithm RatFunc.X X_param

end qDilogarithmSeries.Sanity
