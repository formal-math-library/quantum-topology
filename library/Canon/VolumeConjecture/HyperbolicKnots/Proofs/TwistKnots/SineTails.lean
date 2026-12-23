import Canon.Lemmas.VolumeConjecture.QuantumFactorial
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.RealRate
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The weights of the twist knots away from the saddle

The weights `1 / (S c * S i ^ 2 * S j ^ 2)`, `c + i + j + 1 = N`, `S n = ∏_{k ≤ n} 2 sin (π k / N)`,
are at most `exp (N * 4 Λ (π / 4) / π)`, and smaller by `exp (-7 N / 100)` outside a neighbourhood
of `c = N / 2`, `i = j`.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.tailRate`: the rate outside that neighbourhood.

## Main results

* `KashaevVolumeConjecture.TwistKnots.energy_le_of_far`: the inequality for Lobachevsky's function.
* `KashaevVolumeConjecture.TwistKnots.eventually_inv_sineProducts_le`: the bound of the weights.
-/

noncomputable section

open Real Set Filter Topology Hyperbolic
open WRT.FigureEightAsymptotics (sineProduct)

namespace KashaevVolumeConjecture.TwistKnots

/-- The cotangent lies above its tangent at `π / 4`. -/
theorem one_add_le_cot {a : ℝ} (ha : 0 < a) (ha' : a ≤ π / 2) :
    1 + 2 * (π / 4 - a) ≤ cos a / sin a := by
  have hπ := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith)
  rw [le_div_iff₀ hs]
  obtain ⟨q, rfl⟩ : ∃ q, a = π / 4 - q := ⟨π / 4 - a, by ring⟩
  have h2 : 0 < √2 / 2 := by positivity
  rw [show π / 4 - (π / 4 - q) = q by ring, sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four]
  have key : 0 ≤ sin q - q * cos q + q * sin q := by
    rcases le_total 0 q with h | h
    · have h1 : q * cos q ≤ sin q := by
        rcases h.eq_or_lt with rfl | h
        · simp
        have hc : 0 < cos q := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have := lt_tan h (by linarith)
        rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
        exact this.le
      have h3 : 0 ≤ sin q := sin_nonneg_of_nonneg_of_le_pi h (by linarith)
      nlinarith [mul_nonneg h h3]
    · have hp : 0 ≤ -q := by linarith
      have h1 := sin_le hp
      rw [sin_neg] at h1
      have h3 : 0 ≤ -sin q := by
        rw [← sin_neg]
        exact sin_nonneg_of_nonneg_of_le_pi hp (by linarith)
      have hc : 0 ≤ cos q := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have h4 : 1 ≤ cos q - sin q := by
        nlinarith [sin_sq_add_cos_sq q, mul_nonneg hc h3]
      nlinarith
  nlinarith

/-- The energy lies below a paraboloid. -/
theorem energy_le {a t : ℝ} (ha : 0 < a) (ha' : a ≤ π / 2) (ht : |t| ≤ a) :
    2 * (lobachevsky (a + t) + lobachevsky (a - t)) - lobachevsky (2 * a) ≤
      4 * lobachevsky (π / 4) - 2 * (a - π / 4) ^ 2 - 2 * (t ^ 2 * (cos a / sin a)) := by
  have hπ := pi_pos
  have h1 := lobachevsky_pair_le ha ha' ht
  have h2 : lobachevsky (2 * a) = 2 * lobachevsky a - 2 * lobachevsky (π / 2 - a) := by
    rw [lobachevsky_two_mul]
    have : lobachevsky (a + π / 2) = -lobachevsky (π / 2 - a) := by
      rw [← lobachevsky_neg, ← lobachevsky_add_pi (-(π / 2 - a))]
      congr 1
      ring
    rw [this]
    ring
  have h3 := lobachevsky_pair_le (a := π / 4) (x := a - π / 4) (by positivity) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [cos_pi_div_four, sin_pi_div_four, div_self (by positivity), mul_one,
    show π / 4 + (a - π / 4) = a by ring, show π / 4 - (a - π / 4) = π / 2 - a by ring] at h3
  linarith

/-- **The energy away from the saddle.** -/
theorem energy_le_of_far {a t : ℝ} (ha : 0 < a) (ha' : a ≤ π / 2) (ht : |t| ≤ a)
    (h : 119 / 1000 * π ≤ |a - π / 4| ∨ 114 / 1000 * π ≤ |t|) :
    2 * (lobachevsky (a + t) + lobachevsky (a - t)) - lobachevsky (2 * a) ≤
      4 * lobachevsky (π / 4) - 71 / 1000 * π := by
  have hπ := pi_gt_d4
  have hπ' := pi_lt_d4
  have h1 := energy_le ha ha' ht
  have hcot := one_add_le_cot ha ha'
  have hcot0 : 0 ≤ cos a / sin a := div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, ha'⟩)
    (sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith))
  set K := cos a / sin a
  suffices 71 / 1000 * π ≤ 2 * (t ^ 2 * K) + 2 * (a - π / 4) ^ 2 by linarith
  rcases h with h | h
  · have h4 : (119 / 1000 * π) ^ 2 ≤ (a - π / 4) ^ 2 := by
      rw [← sq_abs (a - π / 4)]
      gcongr
    nlinarith [mul_nonneg (sq_nonneg t) hcot0]
  · have h4 : (114 / 1000 * π) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      gcongr
    have h5 : (114 / 1000 * π) ^ 2 * K ≤ t ^ 2 * K := by gcongr
    have h6 : (114 / 1000 * π) ^ 2 * (1 + 2 * (π / 4 - a)) ≤ (114 / 1000 * π) ^ 2 * K := by gcongr
    have h7 : 0 ≤ (a - π / 4 - (114 / 1000 * π) ^ 2) ^ 2 := sq_nonneg _
    have h8 : 71 / 1000 * π ≤ 2 * (114 / 1000 * π) ^ 2 - 2 * ((114 / 1000 * π) ^ 2) ^ 2 := by
      have : 0 ≤ π * (π * (2 * (114 / 1000) ^ 2) - 2 * (114 / 1000) ^ 4 * π ^ 3 - 71 / 1000) := by
        refine mul_nonneg (by linarith) ?_
        have : π ^ 3 ≤ 3.1416 ^ 3 := by gcongr
        nlinarith
      nlinarith
    nlinarith

/-- The angles of the factors. -/
theorem sine_angle_pos {N k j : ℕ} (hk : k < N) (hj : j ∈ Finset.range k) :
    0 < sin (((j : ℝ) + 1) * (π / N)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hj' : (j : ℝ) + 1 < N := by
    have := Finset.mem_range.1 hj
    exact_mod_cast (by omega : j + 1 < N)
  refine sin_pos_of_pos_of_lt_pi (by have := pi_pos; positivity) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hN]
  nlinarith [pi_pos]

/-- The product of sines with the angles as multiples of `π / N`. -/
theorem sineProduct_eq {N k : ℕ} (hk : k < N) :
    sineProduct (2 * N) k = ∏ j ∈ Finset.range k, 2 * sin (((j : ℝ) + 1) * (π / N)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  push_cast
  field_simp

/-- The factors are positive. -/
theorem sineProduct_pos {N k : ℕ} (hk : k < N) : 0 < sineProduct (2 * N) k := by
  rw [sineProduct_eq hk]
  exact Finset.prod_pos fun j hj => mul_pos two_pos (sine_angle_pos hk hj)

/-- The logarithm of a product of sines. -/
theorem log_sineProduct {N k : ℕ} (hk : k < N) :
    log (sineProduct (2 * N) k) = VolumeConjecture.logSinFactorial N k := by
  rw [sineProduct_eq hk, log_prod fun j hj => (mul_pos two_pos (sine_angle_pos hk hj)).ne',
    VolumeConjecture.logSinFactorial]
  exact Finset.sum_congr rfl fun j _ => (Real.log_abs _).symm

/-- The exponential rate that bounds the weights away from the saddle. -/
def tailRate : ℝ := 4 * lobachevsky (π / 4) / π - 7 / 100

/-- **The weights away from the saddle.** -/
theorem eventually_inv_sineProducts_le : ∀ᶠ N : ℕ in atTop, ∀ c i j : ℕ, c + i + j + 1 = N →
    ((6 / 25 : ℝ) ≤ |(2 * (c : ℝ) + 1) / (2 * N) - 1 / 2| ∨
      (57 / 500 : ℝ) ≤ |((i : ℝ) - j) / (2 * N)|) →
    (sineProduct (2 * N) c * (sineProduct (2 * N) i * sineProduct (2 * N) j) ^ 2)⁻¹ ≤
      exp (N * tailRate) := by
  have hπ := pi_pos
  filter_upwards [VolumeConjecture.eventually_abs_logSinFactorial_sub_le
    (ε := π / 10000) (by positivity), eventually_ge_atTop 4000] with N hN hN1 c i j hcij hfar
  have hN0 : (4000 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN' : (0 : ℝ) < N := by linarith
  have hc := sineProduct_pos (N := N) (k := c) (by omega)
  have hi := sineProduct_pos (N := N) (k := i) (by omega)
  have hj := sineProduct_pos (N := N) (k := j) (by omega)
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_inv,
    log_mul hc.ne' (by positivity), log_pow, log_mul hi.ne' hj.ne', log_sineProduct (by omega),
    log_sineProduct (by omega), log_sineProduct (by omega)]
  -- the sums in terms of Lobachevsky's function
  have hF : ∀ k ≤ 2 * N, -VolumeConjecture.logSinFactorial N k ≤
      N / π * lobachevsky (k * (π / N)) + N / 10000 := fun k hk => by
    have h := mul_le_mul_of_nonneg_left ((abs_le.1 (hN k hk)).1)
      (by positivity : 0 ≤ (N : ℝ) / π)
    rw [mul_add, ← mul_assoc, div_mul_div_cancel₀ hπ.ne', div_self hN'.ne', one_mul] at h
    have e : (N : ℝ) / π * -(π / 10000) = -(N / 10000) := by field_simp
    linarith
  have hc1 : -VolumeConjecture.logSinFactorial N c ≤
      -VolumeConjecture.logSinFactorial N (c + 1) + 2 := by
    have h : VolumeConjecture.logSinFactorial N (c + 1) =
        VolumeConjecture.logSinFactorial N c + log |2 * sin (((c : ℝ) + 1) * (π / N))| :=
      Finset.sum_range_succ _ _
    have h2 : log |2 * sin (((c : ℝ) + 1) * (π / N))| ≤ 2 := by
      refine (log_le_self (abs_nonneg _)).trans ?_
      rw [abs_mul, abs_two]
      linarith [abs_sin_le_one (((c : ℝ) + 1) * (π / N))]
    linarith
  have h1 := hF (c + 1) (by omega)
  have h2 := hF i (by omega)
  have h3 := hF j (by omega)
  -- the energy
  suffices lobachevsky (((c + 1 : ℕ) : ℝ) * (π / N)) + 2 * (lobachevsky (i * (π / N)) +
      lobachevsky (j * (π / N))) ≤ 4 * lobachevsky (π / 4) - 71 / 1000 * π by
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (N : ℝ) / π)
    have e : (N : ℝ) / π * (4 * lobachevsky (π / 4) - 71 / 1000 * π) =
      N * tailRate - N / 1000 := by rw [tailRate]; field_simp; ring
    rw [e, mul_add] at h4
    push_cast at h4 h1 ⊢
    linarith
  set a : ℝ := (i + j) * (π / N) / 2 with ha
  set t : ℝ := (i - j) * (π / N) / 2 with ht
  have hsum : (c : ℝ) + i + j + 1 = N := by exact_mod_cast hcij
  have e1 : ((c + 1 : ℕ) : ℝ) * (π / N) = π - 2 * a := by
    rw [ha]
    push_cast
    field_simp
    linear_combination hsum
  rw [e1, lobachevsky_pi_sub, show (i : ℝ) * (π / N) = a + t by rw [ha, ht]; ring,
    show (j : ℝ) * (π / N) = a - t by rw [ha, ht]; ring]
  rcases Nat.eq_zero_or_pos (i + j) with h0 | h0
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have := lobachevsky_pair_le (a := π / 4) (x := π / 4) (by positivity) (by linarith)
      (abs_of_pos (by positivity)).le
    rw [show π / 4 + π / 4 = π / 2 by ring, sub_self, lobachevsky_pi_div_two, lobachevsky_zero,
      cos_pi_div_four, sin_pi_div_four, div_self (by positivity)] at this
    simp only [ha, ht, hi0, hj0, Nat.cast_zero, add_zero, sub_zero, zero_mul, zero_div, mul_zero,
      lobachevsky_zero, neg_zero]
    linarith [mul_nonneg hπ.le (by linarith [pi_gt_three] : 0 ≤ π / 8 - 71 / 1000)]
  have h0' : (1 : ℝ) ≤ i + j := by exact_mod_cast h0
  have hεN : 0 < π / (N : ℝ) := by positivity
  have := energy_le_of_far (a := a) (t := t) (by positivity) ?_ ?_ ?_
  · linarith
  · have h1 : a + c * (π / N) / 2 + π / N / 2 = π / 2 := by
      rw [ha]
      field_simp
      linear_combination hsum
    have h2 : 0 ≤ c * (π / N) / 2 := by positivity
    linarith
  · rw [ht, ha, abs_div, abs_mul, abs_of_pos hεN, abs_two]
    gcongr
    exact abs_le.2 ⟨by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)],
      by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
  · refine hfar.imp (fun h => ?_) fun h => ?_
    · have e2 : a - π / 4 = -(π / 2) * ((2 * (c : ℝ) + 1) / (2 * N) - 1 / 2 + 1 / (2 * N)) := by
        rw [ha]
        field_simp
        linear_combination 8 * hsum
      rw [e2, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π / 2)]
      have h4 := abs_sub_abs_le_abs_sub ((2 * (c : ℝ) + 1) / (2 * N) - 1 / 2) (-(1 / (2 * N)))
      rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * (N : ℝ))), sub_neg_eq_add] at h4
      have h5 : 1 / (2 * (N : ℝ)) ≤ 1 / 1000 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h6 : 119 / 500 ≤ |(2 * (c : ℝ) + 1) / (2 * N) - 1 / 2 + 1 / (2 * N)| := by linarith
      linarith [mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ π / 2)]
    · have e2 : t = π * (((i : ℝ) - j) / (2 * N)) := by
        rw [ht]
        field_simp
      rw [e2, abs_mul, abs_of_pos hπ]
      linarith [mul_le_mul_of_nonneg_left h hπ.le]

end KashaevVolumeConjecture.TwistKnots
