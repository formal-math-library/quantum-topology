/-
Tests for the potential function of the Kashaev invariant.
-/
import Canon.Lemmas.AndersenKashaev.Semiclassical
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.StateIntegral.Volume
import Canon.Lemmas.VolumeConjecture.QuantumFactorial
import Canon.Published.Kashaev.Potential

/-!
# Tests for the potential function of the Kashaev invariant

* Values of `𝔏`: the derivative, the value at `0`, and the values at real numbers in terms of the
  Lobachevsky function.
* Growth: for the knot `6_1` the terms of the sum grow like the exponential of the potential
  function.
* Values for the knot `6_1`: the potential function as a sum of eight dilogarithms, and its value at
  one point.
* Example: for the figure-eight knot the value at `5/6` is the volume divided by `2π`.
-/

namespace Published.Kashaev

namespace PotentialSanity

open Complex Filter
open Hyperbolic (lobachevsky)
open scoped Real ComplexConjugate

/-! ### The function `𝔏` -/

/-- Value. The derivative of `𝔏` at a point of the strip is `log (1 - exp (-2πiz))`. -/
theorem hasDerivAt_circleDilog {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    HasDerivAt circleDilog (log (1 - exp (-(2 * π * I * z)))) z := by
  have hw : 1 - exp (-(2 * π * I * z)) ∈ slitPlane := by
    have h := AndersenKashaev.one_add_exp_mem_slitPlane (u := -(2 * π * I * z) + π * I) (by
      have : (-(2 * π * I * z) + π * I).im = π * (1 - 2 * z.re) := by
        simp
        ring
      rw [this, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_lt_of_lt_one_right Real.pi_pos (abs_lt.2 ⟨by linarith, by linarith⟩))
    rwa [exp_add, exp_pi_mul_I, mul_neg_one, ← sub_eq_add_neg] at h
  have hd : HasDerivAt (fun z : ℂ => exp (-(2 * π * I * z)))
      (exp (-(2 * π * I * z)) * -(2 * π * I)) z := by
    simpa using (((hasDerivAt_id z).const_mul (2 * π * I)).neg).cexp
  refine (((hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) hw).comp z hd).div_const
    (2 * π * I)).congr_deriv ?_
  have := exp_ne_zero (-(2 * π * I * z))
  field_simp

/-- Value. At a real number `x` of the unit interval, `𝔏(x) + πi / 12` has real part `-Λ(πx) / π`
and imaginary part `πx (1 - x) / 2`. -/
theorem circleDilog_ofReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    circleDilog x + π * I / 12 =
      (-(lobachevsky (π * x) / π) : ℝ) + (π * x * (1 - x) / 2 : ℝ) * I := by
  have hπ := Real.pi_pos
  have he : exp (-(2 * π * I * x)) = exp ((2 * π * (1 - x) : ℝ) * I) :=
    exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
  have him := dilog_exp_mul_I_im (2 * π * (1 - x))
  have hre := dilog_exp_mul_I_re (θ := 2 * π * (1 - x)) (by nlinarith) (by nlinarith)
  rw [show 2 * π * (1 - x) / 2 = -(π * x) + π by ring, Hyperbolic.lobachevsky_add_pi,
    Hyperbolic.lobachevsky_neg] at him
  rw [circleDilog, he, ← re_add_im (dilog _), him, hre]
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- Value. `𝔏(0) = -πi / 12`. -/
theorem circleDilog_zero : circleDilog 0 = -(π * I / 12) := by
  have h := circleDilog_ofReal le_rfl zero_le_one
  simp only [mul_zero, Hyperbolic.lobachevsky_zero, zero_div, neg_zero, ofReal_zero, zero_mul,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### The exponents of the factors -/

/-- Value. The exponent of a factor `(q)_ℓ`, where `ℓ / k` is a real number `x` of the unit
interval. -/
theorem factorExponent_of_eq {m : ℕ} {κ : Fin m → ℤ} {z : Fin m → ℂ} {x : ℝ}
    (h : linearForm κ z = x) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    factorExponent κ z = (-(lobachevsky (π * x) / π) : ℝ) + (π * x * (1 - x) / 2 : ℝ) * I := by
  rw [factorExponent, h, circleDilog_ofReal h0 h1]

/-- Value. The exponent of the complex conjugate of a factor is the complex conjugate. -/
theorem conjFactorExponent_of_eq {m : ℕ} {κ : Fin m → ℤ} {z : Fin m → ℂ} {x : ℝ}
    (h : linearForm κ z = x) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    conjFactorExponent κ z =
      (-(lobachevsky (π * x) / π) : ℝ) - (π * x * (1 - x) / 2 : ℝ) * I := by
  rw [conjFactorExponent, h, show (1 - x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    circleDilog_ofReal (by linarith) (by linarith), show π * (1 - x) = -(π * x) + π by ring,
    Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_neg]
  push_cast
  ring

/-- Value. A single factor in the denominator. -/
theorem potential_denominator :
    potential ![[], [], [![1]], []] ![1 / 2] = -(π / 8 * I) := by
  have e : linearForm ![1] ![1 / 2] = ((1 / 2 : ℝ) : ℂ) := by simp [linearForm]
  simp only [potential, Matrix.cons_val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [factorExponent_of_eq e (by norm_num) (by norm_num), show π * (1 / 2) = π / 2 by ring,
    Hyperbolic.lobachevsky_pi_div_two]
  push_cast
  ring

/-! ### The knot `6_1` -/

/-- Value. In the variables `x₁ = exp (2πiz₁)`, `x₂ = exp (2πi(z₁ + z₂))` and
`x₃ = exp (2πi(z₁ + z₂ + z₃))` the potential function of the knot `6_1` is a sum of eight
dilogarithms, up to a constant factor and a constant. -/
theorem sixOnePotential_eq (z : Fin 3 → ℂ) {x₁ x₂ x₃ : ℂ} (h1 : x₁ = exp (2 * π * I * z 0))
    (h2 : x₂ = exp (2 * π * I * (z 0 + z 1))) (h3 : x₃ = exp (2 * π * I * (z 0 + z 1 + z 2))) :
    2 * π * I * sixOnePotential z =
      dilog x₁ - dilog (1 / x₁) + dilog (x₂ / x₁) - dilog x₂ - dilog (1 / x₂) + dilog (x₃ / x₂) -
        dilog x₃ - dilog (1 / x₃) + π ^ 2 / 3 := by
  have hc (w : ℂ) : exp (-(2 * π * I * (1 - w))) = exp (2 * π * I * w) :=
    exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
  have e21 : x₂ / x₁ = exp (2 * π * I * z 1) := by
    rw [h1, h2, ← exp_sub]
    ring_nf
  have e32 : x₃ / x₂ = exp (2 * π * I * z 2) := by
    rw [h2, h3, ← exp_sub]
    ring_nf
  rw [e21, e32, one_div, one_div, one_div, h1, h2, h3, ← exp_neg, ← exp_neg, ← exp_neg]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp [sixOnePotential, potential, sixOneForms, factorExponent, conjFactorExponent, linearForm,
    circleDilog, hc, Fin.sum_univ_three]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- Value. The value at one point. -/
theorem sixOnePotential_sixth :
    sixOnePotential ![1 / 6, 1 / 6, 1 / 6] =
      (4 * lobachevsky (π / 6) / π : ℝ) - π / 3 * I := by
  have h6 : π * (6⁻¹ : ℝ) = π / 6 := by ring
  have h3 : π * (3⁻¹ : ℝ) = π / 3 := by ring
  have h2 : π * (2⁻¹ : ℝ) = π / 2 := by ring
  have e1 : linearForm ![1, 0, 0] ![1 / 6, 1 / 6, 1 / 6] = ((6⁻¹ : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  have e2 : linearForm ![0, 1, 0] ![1 / 6, 1 / 6, 1 / 6] = ((6⁻¹ : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  have e3 : linearForm ![0, 0, 1] ![1 / 6, 1 / 6, 1 / 6] = ((6⁻¹ : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  have e4 : linearForm ![1, 1, 0] ![1 / 6, 1 / 6, 1 / 6] = ((3⁻¹ : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
    norm_num
  have e5 : linearForm ![1, 1, 1] ![1 / 6, 1 / 6, 1 / 6] = ((2⁻¹ : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
    norm_num
  simp only [sixOnePotential, potential, sixOneForms, Matrix.cons_val, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rw [factorExponent_of_eq e1 (by norm_num) (by norm_num),
    factorExponent_of_eq e4 (by norm_num) (by norm_num),
    factorExponent_of_eq e5 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e1 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e2 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e3 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e4 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e5 (by norm_num) (by norm_num), h6, h3, h2,
    Hyperbolic.lobachevsky_pi_div_two]
  push_cast
  ring

/-- Value. The value at a point on the boundary of the domain. -/
theorem sixOnePotential_half : sixOnePotential ![0, 1 / 2, 0] = -(3 * π / 8 * I) := by
  have h2 : π * (1 / 2) = π / 2 := by ring
  have e1 : linearForm ![1, 0, 0] ![0, 1 / 2, 0] = ((0 : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  have e2 : linearForm ![0, 1, 0] ![0, 1 / 2, 0] = ((1 / 2 : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  have e3 : linearForm ![0, 0, 1] ![0, 1 / 2, 0] = ((0 : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  have e4 : linearForm ![1, 1, 0] ![0, 1 / 2, 0] = ((1 / 2 : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  have e5 : linearForm ![1, 1, 1] ![0, 1 / 2, 0] = ((1 / 2 : ℝ) : ℂ) := by
    simp [linearForm, Fin.sum_univ_three]
  simp only [sixOnePotential, potential, sixOneForms, Matrix.cons_val, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rw [factorExponent_of_eq e1 (by norm_num) (by norm_num),
    factorExponent_of_eq e4 (by norm_num) (by norm_num),
    factorExponent_of_eq e5 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e1 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e2 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e3 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e4 (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e5 (by norm_num) (by norm_num), h2,
    Hyperbolic.lobachevsky_pi_div_two, mul_zero, Hyperbolic.lobachevsky_zero]
  push_cast
  ring

/-! ### The figure-eight knot -/

/-- Example. The Kashaev invariant of the figure-eight knot is the sum of the numbers `|(q)_r| ^ 2`.
At `5/6` its potential function takes the volume of the figure-eight knot divided by `2π`. -/
theorem potential_figureEight :
    potential ![[![1]], [![1]], [], []] ![5 / 6] =
      ((Hyperbolic.figureEightVolume 0 / (2 * π) : ℝ) : ℂ) := by
  have e : linearForm ![1] ![5 / 6] = ((5 / 6 : ℝ) : ℂ) := by simp [linearForm]
  simp only [potential, Matrix.cons_val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [factorExponent_of_eq e (by norm_num) (by norm_num),
    conjFactorExponent_of_eq e (by norm_num) (by norm_num),
    show π * (5 / 6) = -(π / 6) + π by ring, Hyperbolic.lobachevsky_add_pi,
    Hyperbolic.lobachevsky_neg, Hyperbolic.lobachevsky_pi_div_six,
    Hyperbolic.figureEightVolume_zero]
  push_cast
  ring

/-! ### Growth -/

section Growth

variable {m : ℕ}

/-- The factor `(q)_ℓ = (1 - q) ⋯ (1 - q ^ ℓ)`, where `q = exp (-2πi/k)`, at the integers `r`. -/
noncomputable def factor (k : ℕ) (r : Fin m → ℤ) (κ : Fin m → ℤ) : ℂ :=
  ∏ j ∈ Finset.range (∑ u, κ u * r u).toNat, (1 - exp (-(2 * π * I / k)) ^ (j + 1))

/-- The term of the sum at the integers `r`. -/
noncomputable def sumTerm (k : ℕ) (ℓ : Fin 4 → List (Fin m → ℤ)) (r : Fin m → ℤ) : ℂ :=
  ((ℓ 0).map (factor k r)).prod * ((ℓ 1).map fun κ => conj (factor k r κ)).prod /
    (((ℓ 2).map (factor k r)).prod * ((ℓ 3).map fun κ => conj (factor k r κ)).prod)

/-- The norm of `1 - q ^ (j + 1)`. -/
theorem norm_one_sub_exp_pow (k j : ℕ) :
    ‖1 - exp (-(2 * π * I / k)) ^ (j + 1)‖ = |2 * Real.sin ((j + 1 : ℝ) * (π / k))| := by
  rw [← exp_nat_mul, norm_sub_rev,
    show ((j + 1 : ℕ) : ℂ) * -(2 * π * I / k) = I * ((-(2 * ((j + 1 : ℝ) * (π / k))) : ℝ) : ℂ) by
      push_cast
      ring,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show -(2 * ((j + 1 : ℝ) * (π / k))) / 2 = -((j + 1 : ℝ) * (π / k)) by ring, Real.sin_neg,
    mul_neg, abs_neg]

/-- The factors of a term are not zero. -/
theorem factor_ne_zero {k : ℕ} {r κ : Fin m → ℤ} (h : ∑ u, κ u * r u < k) :
    factor k r κ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun j hj => norm_ne_zero_iff.1 ?_
  have hj' := Finset.mem_range.1 hj
  have hjk : ((j + 1 : ℕ) : ℝ) < k := by exact_mod_cast (by omega : j + 1 < k)
  have hk : (0 : ℝ) < k := (Nat.cast_nonneg _).trans_lt hjk
  push_cast at hjk
  rw [norm_one_sub_exp_pow, abs_ne_zero]
  refine mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [← mul_div_assoc, div_lt_iff₀ hk, mul_comm]
  exact mul_lt_mul_of_pos_left hjk Real.pi_pos

/-- The logarithm of the norm of a factor. -/
theorem log_norm_factor {k : ℕ} {r κ : Fin m → ℤ} (h : ∑ u, κ u * r u < k) :
    Real.log ‖factor k r κ‖ =
      VolumeConjecture.logSinFactorial k (∑ u, κ u * r u).toNat := by
  rw [factor, norm_prod, Real.log_prod fun j hj =>
    norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 (factor_ne_zero h) j hj)]
  exact Finset.sum_congr rfl fun j _ => congrArg Real.log (norm_one_sub_exp_pow k j)

/-- A factor grows like the exponential of its exponent, and so does its complex conjugate. -/
theorem eventually_abs_log_norm_factor_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r κ : Fin m → ℤ, 0 ≤ ∑ u, κ u * r u → ∑ u, κ u * r u < k →
      |Real.log ‖factor k r κ‖ / k - (factorExponent κ fun u => r u / k).re| ≤ ε ∧
        |Real.log ‖factor k r κ‖ / k - (conjFactorExponent κ fun u => r u / k).re| ≤ ε := by
  filter_upwards [VolumeConjecture.eventually_abs_logSinFactorial_sub_le (mul_pos hε Real.pi_pos)]
    with k hk r κ h0 h1
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hnk : n < k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
  have he : linearForm κ (fun u => (r u : ℂ) / k) = ((n / k : ℝ) : ℂ) := by
    have : ((∑ u, κ u * r u : ℤ) : ℂ) = n := by rw [hn]; simp
    push_cast at this ⊢
    rw [linearForm, ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by ring
  have key : |Real.log ‖factor k r κ‖ / k - -(lobachevsky (π * (n / k)) / π)| ≤ ε := by
    have h := hk n (by omega)
    rw [log_norm_factor h1, hn, ← mul_le_mul_iff_of_pos_right Real.pi_pos,
      ← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos]
    refine le_of_eq_of_le (congrArg _ ?_) h
    have hπ := Real.pi_ne_zero
    rw [show π * ((n : ℝ) / k) = n * (π / k) by ring, Int.toNat_natCast]
    field_simp
    ring
  have h1' := (div_le_one hk0).2 hnk'.le
  rw [factorExponent_of_eq he (by positivity) h1', conjFactorExponent_of_eq he (by positivity) h1']
  simpa using key

/-- The growth of a product of factors. -/
theorem abs_log_norm_prod_sub_le {δ : ℝ} {k : ℕ} {f F : (Fin m → ℤ) → ℂ}
    (L : List (Fin m → ℤ)) (h0 : ∀ κ ∈ L, f κ ≠ 0)
    (h : ∀ κ ∈ L, |Real.log ‖f κ‖ / k - (F κ).re| ≤ δ) :
    |Real.log ‖(L.map f).prod‖ / k - (L.map F).sum.re| ≤ L.length * δ := by
  induction L with
  | nil => simp
  | cons κ L ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h0 h
    have hL : (L.map f).prod ≠ 0 := List.prod_ne_zero fun hm => by
      obtain ⟨κ', hκ', h'⟩ := List.mem_map.1 hm
      exact h0.2 κ' hκ' h'
    have ih := ih h0.2 h.2
    rw [List.map_cons, List.prod_cons, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 h0.1) (norm_ne_zero_iff.2 hL), List.map_cons, List.sum_cons,
      add_re, List.length_cons]
    push_cast
    refine (le_of_eq_of_le (congrArg _ ?_) (abs_add_le _ _)).trans
      (le_of_le_of_eq (add_le_add h.1 ih) (by ring))
    ring

/-- Property. The terms of the sum grow like the exponential of the potential function: uniformly in
the integers `r`, the logarithm of the norm of a term, divided by `k`, is close to the real part of
the potential function at `r / k`. -/
theorem eventually_abs_log_norm_sumTerm_sub_le (ℓ : Fin 4 → List (Fin m → ℤ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r : Fin m → ℤ,
      (∀ i, ∀ κ ∈ ℓ i, 0 ≤ ∑ u, κ u * r u ∧ ∑ u, κ u * r u < k) →
        |Real.log ‖sumTerm k ℓ r‖ / k - (potential ℓ fun u => r u / k).re| ≤ ε := by
  set n : ℝ := (ℓ 0).length + (ℓ 1).length + (ℓ 2).length + (ℓ 3).length with hn
  have hn0 : 0 ≤ n := by positivity
  filter_upwards [eventually_abs_log_norm_factor_sub_le (m := m) (ε := ε / (n + 1)) (by positivity)]
    with k hk r hr
  have h0 (i) : ∀ κ ∈ ℓ i, factor k r κ ≠ 0 := fun κ hκ => factor_ne_zero (hr i κ hκ).2
  have h0' (i) : ∀ κ ∈ ℓ i, conj (factor k r κ) ≠ 0 := fun κ hκ =>
    (map_ne_zero _).2 (h0 i κ hκ)
  have hp (i) : ((ℓ i).map (factor k r)).prod ≠ 0 := List.prod_ne_zero fun hm => by
    obtain ⟨κ', hκ', h'⟩ := List.mem_map.1 hm
    exact h0 i κ' hκ' h'
  have hp' (i) : ((ℓ i).map fun κ => conj (factor k r κ)).prod ≠ 0 :=
    List.prod_ne_zero fun hm => by
      obtain ⟨κ', hκ', h'⟩ := List.mem_map.1 hm
      exact h0' i κ' hκ' h'
  have b (i) := abs_log_norm_prod_sub_le (ℓ i) (h0 i) fun κ hκ =>
    (hk r κ (hr i κ hκ).1 (hr i κ hκ).2).1
  have b' (i) := abs_log_norm_prod_sub_le (k := k) (ℓ i) (h0' i) fun κ hκ => by
    rw [norm_conj]
    exact (hk r κ (hr i κ hκ).1 (hr i κ hκ).2).2
  have hle : n * (ε / (n + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  rw [sumTerm, norm_div, norm_mul, norm_mul, Real.log_div, Real.log_mul, Real.log_mul, potential,
    sub_re, sub_re, add_re]
  · have b0 := abs_le.1 (b 0)
    have b1 := abs_le.1 (b' 1)
    have b2 := abs_le.1 (b 2)
    have b3 := abs_le.1 (b' 3)
    rw [hn, add_mul, add_mul, add_mul] at hle
    rw [sub_div, add_div, add_div, abs_le]
    constructor <;> linarith
  all_goals simp [hp, hp', -List.prod_eq_zero_iff]

end Growth

end PotentialSanity

end Published.Kashaev
