import Canon.Lemmas.TwistKnots.TwistVector
import Canon.Lemmas.VolumeConjecture.QuantumFactorial

/-!
# The growth of the terms of a double twist knot

Kashaev's invariant of a double twist knot is a sum over an inner index `i` of the product of the
outer sums of the two bands (`TwistKnots.norm_sum_mul_conj`).  The terms of a band grow like
`exp (N * bandRate (i / N) (a / N))`, `a` the colour.  The rate is at most `0` for `2 i ≥ N`, and
for `2 i ≤ N` it increases with the colour up to the middle.

## Main results

* `norm_bandProduct_le`: a bound of the terms and of their derivatives.
* `eventually_logBand_sub_le`: the growth of the bound, uniformly in `i` and `a`.
-/

open Finset Filter Topology Real MeasureTheory

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots Hyperbolic VolumeConjecture

/-- The growth rate of the term of a band for the inner index `t` and the colour `α`, both in
units of the level. -/
noncomputable def bandRate (t α : ℝ) : ℝ :=
  (2 * lobachevsky (π * t) - lobachevsky (π * (α + t)) + lobachevsky (π * (α - t))) / π

/-- A difference of values of the Lobachevsky function is an integral. -/
theorem lobachevsky_sub_eq_integral (x y : ℝ) :
    lobachevsky x - lobachevsky y = ∫ u in x..y, log |2 * sin u| := by
  have h := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_log_abs_two_mul_sin 0 y) (intervalIntegrable_log_abs_two_mul_sin 0 x)
  rw [← h, lobachevsky, lobachevsky]
  ring

/-- The rate increases with the colour up to the middle. -/
theorem bandRate_mono {t α β : ℝ} (ht : t ∈ Set.Icc 0 (1 / 2)) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1 / 2) : bandRate t α ≤ bandRate t β := by
  have hpi := Real.pi_pos
  have h1 : ∫ u in π * (α - t)..π * (β - t), log |2 * sin u| ≤
      ∫ u in π * (α - t)..π * (β - t), log |2 * sin (u + 2 * π * t)| := by
    refine intervalIntegral.integral_mono_ae_restrict (by gcongr)
      (intervalIntegrable_log_abs_two_mul_sin _ _)
      ((IntervalIntegrable.comp_add_right_iff (by simp)).2
        (intervalIntegrable_log_abs_two_mul_sin _ _)) ?_
    have h0 : ∀ᵐ u ∂(volume.restrict (Set.Icc (π * (α - t)) (π * (β - t)))), u ≠ 0 :=
      ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [h0, ae_restrict_mem measurableSet_Icc] with u hu hm
    have h2 : 0 ≤ sin (2 * (u + π * t)) * sin (2 * (π * t)) :=
      mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hm.1]) (by nlinarith [hm.2]))
        (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith [ht.2]))
    have h3 : sin u ^ 2 ≤ sin (u + 2 * π * t) ^ 2 := by
      rw [sin_two_mul, sin_two_mul] at h2
      have h5 : u = u + π * t - π * t := by ring
      have h6 : u + 2 * π * t = u + π * t + π * t := by ring
      rw [h6, sin_add (u + π * t)]
      conv_lhs => rw [h5, sin_sub]
      linarith
    have h4 : sin u ≠ 0 := by
      refine fun h => hu ((sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 h)
      · nlinarith [hm.1, ht.2]
      · nlinarith [hm.2, ht.1]
    exact log_le_log (by positivity) (by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.1 h3) (abs_nonneg _))
  have h2 := lobachevsky_sub_eq_integral (π * (α - t)) (π * (β - t))
  have h3 := lobachevsky_sub_eq_integral (π * (α + t)) (π * (β + t))
  have h4 : ∫ u in π * (α - t)..π * (β - t), log |2 * sin (u + 2 * π * t)| =
      ∫ u in π * (α + t)..π * (β + t), log |2 * sin u| := by
    rw [intervalIntegral.integral_comp_add_right (fun u => log |2 * sin u|)]
    ring_nf
  rw [bandRate, bandRate, div_le_div_iff_of_pos_right hpi]
  linarith

/-- The rate of a band is odd under the reflection of the index. -/
theorem bandRate_one_sub (t α : ℝ) : bandRate (1 - t) α = -bandRate t α := by
  have h1 : lobachevsky (π * (1 - t)) = -lobachevsky (π * t) := by
    rw [← lobachevsky_neg, ← lobachevsky_add_pi (-(π * t))]
    ring_nf
  have h2 : lobachevsky (π * (α + (1 - t))) = lobachevsky (π * (α - t)) := by
    rw [← lobachevsky_add_pi (π * (α - t))]
    ring_nf
  have h3 : lobachevsky (π * (α - (1 - t))) = lobachevsky (π * (α + t)) := by
    rw [← lobachevsky_add_pi (π * (α - (1 - t)))]
    ring_nf
  rw [bandRate, bandRate, h1, h2, h3]
  ring

/-- The rate of a band is even under the reflection of the colour. -/
theorem bandRate_one_sub_right (t α : ℝ) : bandRate t (1 - α) = bandRate t α := by
  have h2 : lobachevsky (π * (1 - α + t)) = -lobachevsky (π * (α - t)) := by
    rw [← lobachevsky_neg, ← lobachevsky_add_pi (-(π * (α - t)))]
    ring_nf
  have h3 : lobachevsky (π * (1 - α - t)) = -lobachevsky (π * (α + t)) := by
    rw [← lobachevsky_neg, ← lobachevsky_add_pi (-(π * (α + t)))]
    ring_nf
  rw [bandRate, bandRate, h2, h3]
  ring

/-- In the lower half of the indices the rate of a band is not negative. -/
theorem bandRate_nonneg {t α : ℝ} (ht : t ∈ Set.Icc 0 (1 / 2)) (hα : α ∈ Set.Icc 0 1) :
    0 ≤ bandRate t α := by
  have h0 : bandRate t 0 = 0 := by
    rw [bandRate, zero_add, zero_sub, mul_neg, lobachevsky_neg]
    ring
  rcases le_total α (1 / 2) with h | h
  · exact h0 ▸ bandRate_mono ht le_rfl hα.1 h
  · rw [← bandRate_one_sub_right]
    exact h0 ▸ bandRate_mono ht le_rfl (by linarith [hα.2]) (by linarith)

/-- In the upper half of the indices the rate of a band is not positive. -/
theorem bandRate_nonpos {t α : ℝ} (ht : t ∈ Set.Icc (1 / 2) 1) (hα : α ∈ Set.Icc 0 1) :
    bandRate t α ≤ 0 := by
  rw [← sub_sub_cancel 1 t, bandRate_one_sub, neg_nonpos]
  exact bandRate_nonneg ⟨by linarith [ht.2], by linarith [ht.1]⟩ hα

/-- The logarithm of a factor of `logSinFactorial`. -/
noncomputable def logSine (N j : ℕ) : ℝ := log |2 * sin (j * (π / N))|

/-- The recursion of the logarithm of the product of sines. -/
theorem logSinFactorial_succ (N k : ℕ) :
    logSinFactorial N (k + 1) = logSinFactorial N k + logSine N (k + 1) := by
  rw [logSinFactorial, sum_range_succ, logSine]
  push_cast
  rfl

/-- The logarithm of a sine on the lattice is at most logarithmic in `N`. -/
theorem abs_logSine_le {N : ℕ} (hN : 0 < N) (j : ℕ) : |logSine N j| ≤ log 2 + log N := by
  have h0 : 0 ≤ log 2 + log (N : ℝ) := add_nonneg (log_nonneg one_le_two) (log_natCast_nonneg N)
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h1 : logSine N j = logSine N (j % N) := by
    refine Eq.trans ?_ (periodic_log_abs_two_mul_sin.nat_mul (j / N) ((j % N : ℕ) * (π / N)))
    rw [logSine]
    congr 4
    conv_lhs => rw [← Nat.mod_add_div j N]
    push_cast
    field_simp
  rw [h1]
  rcases Nat.eq_zero_or_pos (j % N) with h | h
  · simpa [h, logSine] using h0
  · exact abs_log_abs_two_mul_sin_le_log_nat h (Nat.mod_lt _ hN)

/-- A sine on the lattice is at most the exponential of its logarithm, also where it vanishes. -/
theorem norm_two_mul_sin_le (N j : ℕ) : |2 * sin (j * (π / N))| ≤ exp (logSine N j) :=
  le_exp_log _

/-- The logarithm of the product of the nonzero factors of a band. -/
noncomputable def logBand (N a i : ℕ) : ℝ :=
  logSinFactorial N (a + i) - logSinFactorial N a + logSinFactorial N (N + a) -
    logSinFactorial N (N + a - i)

/-- The product in the terms of a band. -/
noncomputable def bandProduct (N i : ℕ) (x : ℂ) : ℂ :=
  ∏ m ∈ range i, 4 * Complex.sin (π * (x + (m + 1)) / N) * Complex.sin (π * (x - m) / N)

/-- The recursion of the logarithm of the product of a band. -/
theorem logBand_succ {N a i : ℕ} (hi : i < N) : logBand N a (i + 1) =
    logBand N a i + (logSine N (a + i + 1) + logSine N (N + a - i)) := by
  have h1 := logSinFactorial_succ N (a + i)
  have h2 := logSinFactorial_succ N (N + a - (i + 1))
  rw [show N + a - (i + 1) + 1 = N + a - i by omega] at h2
  rw [logBand, logBand, ← add_assoc, h1, h2]
  ring

/-- The size of a factor in the product of a band. -/
theorem norm_factor_le {N a m : ℕ} (hm : m < N) :
    ‖4 * Complex.sin (π * (a + (m + 1)) / N) * Complex.sin (π * (a - m) / N)‖ ≤
      exp (logSine N (a + m + 1) + logSine N (N + a - m)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (4 * Complex.sin (π * (a + (m + 1)) / N) * Complex.sin (π * (a - m) / N) : ℂ) =
      (-((2 * sin ((a + m + 1 : ℕ) * (π / N))) * (2 * sin ((N + a - m : ℕ) * (π / N)))) : ℝ) := by
    have h2 : ((N + a - m : ℕ) : ℝ) * (π / N) = π * (a - m) / N + π := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    rw [h2, sin_add_pi]
    push_cast
    ring_nf
  rw [h1, Complex.norm_real, norm_neg, norm_mul, exp_add]
  exact mul_le_mul (norm_two_mul_sin_le _ _) (norm_two_mul_sin_le _ _) (norm_nonneg _)
    (exp_nonneg _)

/-- The derivative of a factor in the product of a band is of order `1 / N`. -/
theorem norm_deriv_factor_le {N a m : ℕ} : ∃ d : ℂ, HasDerivAt (fun x : ℂ =>
    4 * Complex.sin (π * (x + (m + 1)) / N) * Complex.sin (π * (x - m) / N)) d a ∧
      ‖d‖ ≤ 8 * π / N := by
  have h1 : HasDerivAt (fun x : ℂ => π * (x + (m + 1)) / N) (π / N) a := by
    simpa using (((hasDerivAt_id (a : ℂ)).add_const (m + 1 : ℂ)).const_mul (π : ℂ)).div_const N
  have h2 : HasDerivAt (fun x : ℂ => π * (x - m) / N) (π / N) a := by
    simpa using (((hasDerivAt_id (a : ℂ)).sub_const (m : ℂ)).const_mul (π : ℂ)).div_const N
  refine ⟨_, (h1.csin.const_mul 4).mul h2.csin, ?_⟩
  have h3 : (4 * (Complex.cos (π * (a + (m + 1)) / N) * (π / N)) * Complex.sin (π * (a - m) / N) +
      4 * Complex.sin (π * (a + (m + 1)) / N) * (Complex.cos (π * (a - m) / N) * (π / N)) : ℂ) =
      (4 * (π / N) * (cos (π * (a + (m + 1)) / N) * sin (π * (a - m) / N) +
        sin (π * (a + (m + 1)) / N) * cos (π * (a - m) / N)) : ℝ) := by
    push_cast
    ring
  rw [h3, Complex.norm_real, norm_mul, norm_of_nonneg (by positivity)]
  have h4 : ∀ x y : ℝ, ‖cos x * sin y + sin x * cos y‖ ≤ 2 := fun x y => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := abs_cos_le_one x
    have h2 := abs_sin_le_one x
    have h3 := abs_cos_le_one y
    have h4 := abs_sin_le_one y
    simp only [norm_eq_abs]
    nlinarith [abs_nonneg (cos x), abs_nonneg (sin x), abs_nonneg (cos y), abs_nonneg (sin y)]
  refine (mul_le_mul_of_nonneg_left (h4 _ _) (by positivity)).trans_eq (by ring)

/-- A band's product and its derivative at an integer. -/
theorem norm_bandProduct_le {N a : ℕ} (i : ℕ) (hi : i ≤ N) :
    ‖bandProduct N i a‖ ≤ exp (logBand N a i) ∧
      ∃ d : ℂ, HasDerivAt (bandProduct N i) d a ∧ ‖d‖ ≤ 32 * π * N * i * exp (logBand N a i) := by
  induction i with
  | zero =>
    have h0 : bandProduct N 0 = fun _ => 1 := by
      funext x
      simp [bandProduct]
    rw [h0]
    exact ⟨by simp [logBand], 0, hasDerivAt_const _ _, by simp⟩
  | succ i ih =>
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    obtain ⟨h1, d, h2, h3⟩ := ih (by omega)
    obtain ⟨e, h4, h5⟩ := norm_deriv_factor_le (N := N) (a := a) (m := i)
    have h6 := norm_factor_le (a := a) (show i < N by omega)
    have h7 : bandProduct N (i + 1) = fun x => bandProduct N i x *
        (4 * Complex.sin (π * (x + (i + 1)) / N) * Complex.sin (π * (x - i) / N)) := by
      funext x
      rw [bandProduct, prod_range_succ, bandProduct]
    have h8 : exp (-(logSine N (a + i + 1) + logSine N (N + a - i))) ≤ 4 * N ^ 2 := by
      have h9 := (abs_le.1 (abs_logSine_le (N := N) (by omega) (a + i + 1))).1
      have h10 := (abs_le.1 (abs_logSine_le (N := N) (by omega) (N + a - i))).1
      rw [← exp_log (show (0 : ℝ) < 4 * N ^ 2 by positivity), exp_le_exp,
        log_mul (by norm_num) (by positivity), log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast
      linarith
    rw [h7, logBand_succ (by omega)]
    refine ⟨?_, _, h2.mul h4, ?_⟩
    · rw [norm_mul, exp_add]
      exact mul_le_mul h1 h6 (norm_nonneg _) (exp_nonneg _)
    · set l := logSine N (a + i + 1) + logSine N (N + a - i) with hl
      have h9 : ‖bandProduct N i a * e‖ ≤ 32 * π * N * exp (logBand N a i + l) := by
        have h10 : exp (logBand N a i) = exp (logBand N a i + l) * exp (-l) := by
          rw [← exp_add]
          ring_nf
        rw [norm_mul]
        refine (mul_le_mul h1 h5 (norm_nonneg _) (exp_nonneg _)).trans ?_
        rw [h10, mul_assoc]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (by positivity))
          (exp_nonneg _)).trans_eq ?_
        field_simp
        ring
      have h10 : ‖d * (4 * Complex.sin (π * (a + (i + 1)) / N) * Complex.sin (π * (a - i) / N))‖ ≤
          32 * π * N * i * exp (logBand N a i + l) := by
        rw [norm_mul, exp_add, ← mul_assoc]
        exact mul_le_mul h3 h6 (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans ((add_le_add h10 h9).trans_eq ?_)
      push_cast
      ring

/-- The product of sines as an exponential. -/
theorem sineProduct_eq_exp {N i : ℕ} (hi : i < N) :
    sineProduct N i = exp (logSinFactorial N i) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [logSinFactorial, exp_sum, sineProduct]
  refine prod_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have h1 : π * (m + 1) / N = (m + 1) * (π / N) := by ring
  have h2 : 0 < sin ((m + 1) * (π / N)) := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← h1, div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : m + 1 < N)) pi_pos
  rw [h1, abs_of_pos (by positivity), exp_log (by positivity)]

/-- The Lobachevsky function has period `π` on the lattice. -/
theorem lobachevsky_natCast_mul {N : ℕ} (hN : 0 < N) (k : ℕ) :
    lobachevsky ((N + k : ℕ) * (π / N)) = lobachevsky (k * (π / N)) := by
  have h : (N : ℝ) ≠ 0 := by positivity
  rw [← lobachevsky_add_pi (k * (π / N))]
  congr 1
  push_cast
  field_simp
  ring

/-- Every power is at last smaller than an exponential. -/
theorem eventually_const_mul_pow_le_exp (C : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ k ≤ exp (N * b) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop (k := k) hb).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show 0 < 1 / (|C| + 1) by positivity)
  filter_upwards [h] with N hN
  simp only [Function.comp, norm_pow, norm_eq_abs, Nat.abs_cast, abs_exp] at hN
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hN
  refine (le_trans ?_ hN).trans_eq (by rw [mul_comm])
  rw [mul_comm]
  gcongr
  linarith [le_abs_self C]

/-- The growth of the product of a band, uniformly in the inner index and the colour. -/
theorem eventually_logBand_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i < N, ∀ a < N,
      logBand N a i - 2 * logSinFactorial N i ≤ N * (bandRate (i / N) (a / N) + ε) := by
  filter_upwards [eventually_abs_logSinFactorial_sub_le (ε := π * ε / 6) (by positivity)]
    with N hN i hi a ha
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2 := abs_le.1 (hN (a + i) (by omega))
  have h3 := abs_le.1 (hN a (by omega))
  have h4 := abs_le.1 (hN (N + a) (by omega))
  have h5 := abs_le.1 (hN (N + a - i) (by omega))
  have h6 := abs_le.1 (hN i (by omega))
  rw [lobachevsky_natCast_mul (by omega)] at h4
  have h7 : lobachevsky ((N + a - i : ℕ) * (π / N)) = lobachevsky (π * (a / N - i / N)) := by
    rw [← lobachevsky_add_pi (π * (a / N - i / N)), Nat.cast_sub (by omega)]
    congr 1
    push_cast
    field_simp
    ring
  have h8 : lobachevsky ((a + i : ℕ) * (π / N)) = lobachevsky (π * (a / N + i / N)) := by
    congr 1
    push_cast
    ring
  have h9 : lobachevsky (i * (π / N)) = lobachevsky (π * (i / N)) := by
    congr 1
    ring
  rw [h7] at h5
  rw [h8] at h2
  rw [h9] at h6
  have h10 : π / N * (logBand N a i - 2 * logSinFactorial N i) ≤
      π / N * (N * (bandRate (i / N) (a / N) + ε)) := by
    have h11 : π / N * (N * (bandRate (i / N) (a / N) + ε)) = 2 * lobachevsky (π * (i / N)) -
        lobachevsky (π * (a / N + i / N)) + lobachevsky (π * (a / N - i / N)) + π * ε := by
      rw [bandRate]
      field_simp
    rw [h11, logBand]
    linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  exact le_of_mul_le_mul_left h10 (by positivity)

/-- In the lower half of the indices the rate of a band is largest at the middle colour. -/
theorem bandRate_le_half {t α : ℝ} (ht : t ∈ Set.Icc 0 (1 / 2)) (hα : α ∈ Set.Icc 0 1) :
    bandRate t α ≤ bandRate t (1 / 2) := by
  rcases le_total α (1 / 2) with h | h
  · exact bandRate_mono ht hα.1 h le_rfl
  · rw [← bandRate_one_sub_right]
    exact bandRate_mono ht (by linarith [hα.2]) (by linarith) le_rfl

end KashaevVolumeConjecture.DoubleTwist
