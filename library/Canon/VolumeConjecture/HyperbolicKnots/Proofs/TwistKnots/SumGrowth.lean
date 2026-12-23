import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.InnerIntegral
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.OuterSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.WeightSymmetry

/-!
# The growth of the sum of the twist knots

The sum over the colours of a twist knot has the exponential rate of the saddle of the potential:
the terms away from the centre are smaller, the inner sums are integrals, and the outer sum is a
sum of derivatives of an odd function.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_tendsto_twistSum`
-/

noncomputable section

open Complex Set Filter Topology Hyperbolic
open WRT.FigureEightAsymptotics (height)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {B : ℝ} {N : ℕ} {u₀ : ℂ}

/-- The terms away from the centre are smaller than the saddle. -/
theorem IsSaddle.tailRate_lt (h : IsSaddle B u₀) (hB : 11 ≤ B) :
    tailRate < (potential B u₀).re := by
  have hπ := Real.pi_pos
  have hB0 : 0 < B := by linarith
  set x : ℝ := π / B with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ π / 11 := by rw [hx]; gcongr
  have hmem : 2 / B ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨by linarith [show 0 < 2 / B by positivity], by rw [div_le_div_iff₀ hB0 two_pos]; linarith⟩
  have h1 := h.level_lt hmem (h.re_lt hB0).ne'
  have e : π * (2 / B) / 2 = x := by rw [hx]; ring
  have h2 := WRT.FigureEightAsymptotics.height_zero_le (x := π / 4 + x)
    ⟨by linarith, by linarith⟩ (π * u₀.im / 2)
  have h3 := WRT.FigureEightAsymptotics.height_zero_le (x := π / 4 - x)
    ⟨by linarith, by linarith⟩ (π * u₀.im / 2)
  have h4 := le_lobachevsky_pair hx0.le (by linarith)
  have e2 : level B (2 / B) u₀.im = (height (π / 4 + x) (π * u₀.im / 2) +
      height (π / 4 - x) (π * u₀.im / 2)) / π := by
    rw [level, e]
    field_simp
    ring
  have hcos : 4 / 5 ≤ Real.cos (2 * x) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * x)
    have hπ' := Real.pi_lt_d2
    nlinarith
  have h5 : x ^ 2 / Real.cos (2 * x) ≤ x ^ 2 / (4 / 5) := by gcongr
  have h6 : x ^ 2 / (4 / 5) < 7 / 200 * π := by
    have hπ' := Real.pi_lt_d2
    have : x ^ 2 ≤ (π / 11) ^ 2 := by gcongr
    nlinarith
  have h7 : (4 * lobachevsky (π / 4) - 7 / 100 * π) / π < level B (2 / B) u₀.im := by
    rw [e2]
    exact div_lt_div_of_pos_right (by linarith) hπ
  rw [sub_div, mul_div_cancel_right₀ _ hπ.ne'] at h7
  exact h7.trans h1

/-- The derivative of the product with the even part of the integral. -/
theorem deriv_mul_evenIntegral (hN : 2 ≤ N) {u : ℂ} (hu : u ∈ colourStrip) :
    deriv (fun u => twistPhase B N u * evenIntegral N u) u =
      deriv (fun u => twistPhase B N u * innerIntegral N u) u +
        deriv (fun u => twistPhase B N u * innerIntegral N u) (-u) := by
  have hP : ∀ u, HasDerivAt (twistPhase B N) (deriv (twistPhase B N) u) u := fun u =>
    (hasDerivAt_twistPhase B N u).differentiableAt.hasDerivAt
  have h1 := hasDerivAt_innerIntegral hN hu
  have h2 := hasDerivAt_innerIntegral hN (neg_mem_colourStrip hu)
  have h3 : HasDerivAt (evenIntegral N) _ u := h1.add (h2.comp u (hasDerivAt_neg u))
  rw [((hP u).fun_mul h3).deriv, ((hP u).fun_mul h1).deriv, ((hP (-u)).fun_mul h2).deriv,
    twistPhase_neg, deriv_twistPhase_neg, evenIntegral]
  ring

/-- **The sum over the outer colour** for the integral and for its even part. -/
theorem sum_deriv_mul_evenIntegral (B : ℝ) (hN : 2 ≤ N) {n : ℕ} (hn : N ≤ 4 * n) (hn' : n ≤ N) :
    ∑ c ∈ Finset.Ico n (N - n),
        deriv (fun u => twistPhase B N u * evenIntegral N u) (colour N c) =
      2 * ∑ c ∈ Finset.Ico n (N - n),
        deriv (fun u => twistPhase B N u * innerIntegral N u) (colour N c) := by
  set g : ℂ → ℂ := deriv fun u => twistPhase B N u * innerIntegral N u with hg
  have h1 : ∑ c ∈ Finset.Ico n (N - n), g (-colour N c) =
      ∑ c ∈ Finset.Ico n (N - n), g (colour N c) := by
    have h := Finset.sum_Ico_reflect (fun c => g (colour N c)) n (m := N - n) (n := N - 1)
      (by omega)
    rw [show N - 1 + 1 - (N - n) = n by omega, show N - 1 + 1 - n = N - n by omega] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [colour_reflect (by have := Finset.mem_Ico.1 hc; omega), ofReal_neg]
  rw [two_mul]
  nth_rewrite 2 [← h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => deriv_mul_evenIntegral hN ?_
  obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hc
  have := abs_colour_le (N := N) (by omega) (c := c) (by omega) (by omega)
  show |((colour N c : ℝ) : ℂ).re| < 13 / 50
  rw [ofReal_re]
  linarith

/-- Leaving out small terms of a sum. -/
theorem norm_sum_sub_sum_le {s t : Finset ℕ} (hts : t ⊆ s) {f : ℕ → ℂ} {M b : ℝ} (hb0 : 0 ≤ b)
    (hs : (s.card : ℝ) ≤ M) (hb : ∀ i ∈ s, i ∉ t → ‖f i‖ ≤ b) :
    ‖∑ i ∈ s, f i - ∑ i ∈ t, f i‖ ≤ M * b := by
  rw [← Finset.sum_sdiff hts, add_sub_cancel_right]
  refine (norm_sum_le_of_le _ fun i hi => hb i (Finset.mem_sdiff.1 hi).1
    (Finset.mem_sdiff.1 hi).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hs) hb0
  exact_mod_cast Finset.card_le_card Finset.sdiff_subset

/-- The first colour of the sum about the saddle. -/
def outerStart (N : ℕ) : ℕ := (N + 3) / 4

/-- The colours outside the core. -/
theorem far_of_notMem (hN : 1000 ≤ N) {c i : ℕ} (hc : c < N) (hi : i < N - c)
    (h : c ∉ Finset.Ico (outerStart N) (N - outerStart N) ∨ (4 * c ≤ 3 * N ∧
      i ∉ Finset.Ico (innerStart N c) (N - c - innerStart N c))) :
    (6 / 25 : ℝ) ≤ |colour N c| ∨
      (57 / 500 : ℝ) ≤ |((i : ℝ) - (N - 1 - c - i : ℕ)) / (2 * N)| := by
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  refine h.imp (fun h => ?_) fun ⟨h0, h⟩ => ?_
  · have e : colour N c = (2 * c + 1 - N) / (2 * N) := by rw [colour]; field_simp
    rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * N), le_div_iff₀ (by linarith)]
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt, outerStart] at h
    rcases h with h | h
    · have h1 : 4 * (c : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : 4 * c + 1 ≤ N)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h1 : 3 * (N : ℝ) ≤ 4 * c + 3 := by exact_mod_cast (by omega : 3 * N ≤ 4 * c + 3)
      rw [abs_of_nonneg (by linarith)]
      linarith
  · obtain ⟨b1, b2, -⟩ := innerStart_bounds hN h0
    have e : ((N : ℝ) - c) / (2 * N) - innerStart N c / N =
        (N - c - 2 * innerStart N c) / (2 * N) := by field_simp
    rw [e] at b2
    refine b2.trans ?_
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * N)]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have hj : ((N - 1 - c - i : ℕ) : ℝ) = N - 1 - c - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hj]
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at h
    rcases h with h | h
    · have h1 : (i : ℝ) + 1 ≤ innerStart N c := by exact_mod_cast h
      refine le_trans ?_ (neg_le_abs _)
      linarith
    · have h1 : (N : ℝ) ≤ i + innerStart N c + c := by
        exact_mod_cast (by omega : N ≤ i + innerStart N c + c)
      refine le_trans ?_ (le_abs_self _)
      linarith

/-- The derivative of the product with the inner integral. -/
theorem deriv_mul_innerIntegral (B : ℝ) (hN : 2 ≤ N) {u : ℂ} (hu : u ∈ colourStrip) :
    deriv (fun u => twistPhase B N u * innerIntegral N u) u =
      (N : ℂ) ^ 2 * (N * ∫ τ : ℝ in -(23 / 200 : ℝ)..23 / 200,
        innerFun N u (deriv (twistPhase B N) u) (twistPhase B N u) τ) := by
  have hP := (hasDerivAt_twistPhase B N u).differentiableAt.hasDerivAt
  have hmem : ∀ τ : ℝ, τ ∈ Icc (-(23 / 200)) (23 / 200) → (τ : ℂ) ∈ innerDomain N u := by
    intro τ hτ
    obtain ⟨-, -, m2, m3⟩ := angles_mem (M := |u.im|) (u := u) (τ := (τ : ℂ)) hN (le_of_lt hu)
      le_rfl (by rw [ofReal_re]; exact abs_le.2 hτ) (by simp)
    exact ⟨angleBox_subset _ m2, angleBox_subset _ m3⟩
  have hint : ∀ D E : ℂ, IntervalIntegrable (fun τ : ℝ => innerFun N u D E τ)
      MeasureTheory.volume (-(23 / 200)) (23 / 200) := fun D E => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    exact (differentiableOn_innerFun hN u D E).continuousOn.comp continuous_ofReal.continuousOn
      fun τ hτ => hmem τ hτ
  have h1 := hint 1 0
  have h2 := hint 0 1
  simp only [innerFun, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  rw [(hP.fun_mul (hasDerivAt_innerIntegral hN hu)).deriv, innerIntegral]
  simp only [innerFun]
  rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **The sum is a sum of derivatives**, up to terms of rate `tailRate`. -/
theorem exists_norm_twistSum_sub_le (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ‖(N : ℂ) ^ 2 * twistSum B N - ∑ c ∈ Finset.Ico (outerStart N) (N - outerStart N),
        deriv (fun u => twistPhase B N u * innerIntegral N u) (colour N c)‖ ≤
          C * (N : ℝ) ^ 7 * Real.exp (N * tailRate) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_innerFun_lattice_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_innerSum_sub_le
  set K : ℝ := π * (2 + |B|) + 1 with hK
  refine ⟨K * (2 * C₁ + C₂), by positivity, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_ge_atTop 1000] with N h₁ h₂ hN
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  set X : ℝ := Real.exp (N * tailRate) with hX
  have hX0 : 0 < X := Real.exp_pos _
  -- the coefficients
  have hDE : ∀ c < N, ‖deriv (twistPhase B N) (colour N c)‖ + ‖twistPhase B N (colour N c)‖ ≤
      K * N := fun c hc => by
    have hu : |colour N c| ≤ 1 / 2 := by
      have h1 : (c : ℝ) + 1 ≤ N := by exact_mod_cast hc
      rw [colour, abs_le]
      constructor
      · have : 0 ≤ (2 * (c : ℝ) + 1) / (2 * N) := by positivity
        linarith
      · have : (2 * (c : ℝ) + 1) / (2 * N) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
    obtain ⟨h1, h2⟩ := norm_twistPhase_le B (N := N) (by omega) hu
    rw [hK, add_mul, one_mul]
    linarith
  set f : ℕ → ℕ → ℂ := fun c i => innerFun N (colour N c) (deriv (twistPhase B N) (colour N c))
    (twistPhase B N (colour N c)) ((2 * i + 1 - (N - c)) / (2 * N)) with hf
  set b : ℝ := C₁ * K * (N : ℝ) ^ 3 * X with hb
  have hb0 : 0 ≤ b := by positivity
  have hfar : ∀ c < N, ∀ i < N - c, (c ∉ Finset.Ico (outerStart N) (N - outerStart N) ∨
      (4 * c ≤ 3 * N ∧ i ∉ Finset.Ico (innerStart N c) (N - c - innerStart N c))) →
        ‖f c i‖ ≤ b := fun c hc i hi h => by
    refine (h₁ c i (N - 1 - c - i) (by omega) (far_of_notMem hN hc hi h) _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (hDE c hc) (by positivity : 0 ≤ C₁ * (N : ℝ) ^ 2 * X)
    calc _ = C₁ * (N : ℝ) ^ 2 * X * (‖deriv (twistPhase B N) (colour N c)‖ +
          ‖twistPhase B N (colour N c)‖) := by ring
      _ ≤ _ := this
      _ = b := by rw [hb]; ring
  set J : ℕ → ℂ := fun c => N * ∫ τ : ℝ in -(23 / 200 : ℝ)..23 / 200, innerFun N (colour N c)
    (deriv (twistPhase B N) (colour N c)) (twistPhase B N (colour N c)) τ with hJ
  -- the colours outside the core
  have houter : ‖∑ c ∈ Finset.range N, ∑ i ∈ Finset.range (N - c), f c i -
      ∑ c ∈ Finset.Ico (outerStart N) (N - outerStart N), ∑ i ∈ Finset.range (N - c), f c i‖ ≤
        N * (N * b) := by
    refine norm_sum_sub_sum_le (fun c hc => ?_) (by positivity) (by simp) fun c hc hc' => ?_
    · have := Finset.mem_Ico.1 hc
      exact Finset.mem_range.2 (by omega)
    · have hcN := Finset.mem_range.1 hc
      refine (norm_sum_le_of_le _ fun i hi => hfar c hcN i (Finset.mem_range.1 hi)
        (Or.inl hc')).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      have : ((N - c : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N c
      gcongr
  -- the colours of the core
  have hinner : ∀ c ∈ Finset.Ico (outerStart N) (N - outerStart N),
      ‖∑ i ∈ Finset.range (N - c), f c i - J c‖ ≤ N * b + C₂ * K * (N : ℝ) ^ 3 * X := fun c hc => by
    obtain ⟨hc1, hc2⟩ := Finset.mem_Ico.1 hc
    rw [outerStart] at hc1 hc2
    have hcN : c < N := by omega
    have h3 : ‖∑ i ∈ Finset.range (N - c), f c i -
        ∑ i ∈ Finset.Ico (innerStart N c) (N - c - innerStart N c), f c i‖ ≤ N * b := by
      refine norm_sum_sub_sum_le (fun i hi => ?_) hb0 ?_ fun i hi hi' =>
        hfar c hcN i (Finset.mem_range.1 hi) (Or.inr ⟨by omega, hi'⟩)
      · have := Finset.mem_Ico.1 hi
        exact Finset.mem_range.2 (by omega)
      · rw [Finset.card_range]
        exact_mod_cast Nat.sub_le N c
    have h4 := h₂ c (by omega) (by omega) (deriv (twistPhase B N) (colour N c))
      (twistPhase B N (colour N c))
    have h5 := mul_le_mul_of_nonneg_left (hDE c hcN) (by positivity : 0 ≤ C₂ * (N : ℝ) ^ 2 * X)
    have h6 := norm_add_le_of_le h3 (h4.trans ((le_of_eq (by ring)).trans h5))
    rw [sub_add_sub_cancel] at h6
    refine h6.trans_eq ?_
    ring
  have hcore : ‖∑ c ∈ Finset.Ico (outerStart N) (N - outerStart N),
      ∑ i ∈ Finset.range (N - c), f c i -
        ∑ c ∈ Finset.Ico (outerStart N) (N - outerStart N), J c‖ ≤
          N * (N * b + C₂ * K * (N : ℝ) ^ 3 * X) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ hinner).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have : ((N - outerStart N - outerStart N : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega : N - outerStart N - outerStart N ≤ N)
    gcongr
  have hderiv : ∑ c ∈ Finset.Ico (outerStart N) (N - outerStart N),
      deriv (fun u => twistPhase B N u * innerIntegral N u) (colour N c) =
        (N : ℂ) ^ 2 * ∑ c ∈ Finset.Ico (outerStart N) (N - outerStart N), J c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => deriv_mul_innerIntegral B (by omega) ?_
    obtain ⟨hc1, hc2⟩ := Finset.mem_Ico.1 hc
    rw [outerStart] at hc1 hc2
    have := abs_colour_le (N := N) (by omega) (c := c) (by omega) (by omega)
    show |((colour N c : ℝ) : ℂ).re| < 13 / 50
    rw [ofReal_re]
    linarith
  have htotal := norm_add_le_of_le houter hcore
  rw [sub_add_sub_cancel] at htotal
  rw [twistSum_eq (sum_colourWeight_mul_twistPhase B N), hderiv, ← mul_sub, norm_mul, norm_pow,
    norm_natCast]
  refine (mul_le_mul_of_nonneg_left htotal (by positivity)).trans ?_
  have h7 : (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 7 := pow_le_pow_right₀ hN1 (by norm_num)
  calc _ = K * 2 * C₁ * (N : ℝ) ^ 7 * X + K * C₂ * (N : ℝ) ^ 6 * X := by rw [hb]; ring
    _ ≤ K * 2 * C₁ * (N : ℝ) ^ 7 * X + K * C₂ * (N : ℝ) ^ 7 * X := by gcongr
    _ = _ := by ring

/-- The first colour is about `N / 4`. -/
theorem tendsto_outerStart_div : Tendsto (fun N => (outerStart N : ℝ) / N) atTop (𝓝 (1 / 4)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add (1 / 4)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  · have h1 : (N : ℝ) ≤ 4 * outerStart N := by
      exact_mod_cast (by rw [outerStart]; omega : N ≤ 4 * outerStart N)
    rw [div_le_div_iff₀ (by norm_num) hN']
    linarith
  · have h1 : 4 * (outerStart N : ℝ) ≤ N + 3 := by
      exact_mod_cast (by rw [outerStart]; omega : 4 * outerStart N ≤ N + 3)
    rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    linarith

/-- Powers are beaten by exponentials. -/
theorem tendsto_pow_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ k * Real.exp (-(δ * N))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ)).const_mul (δ ^ k)⁻¹
  rw [mul_zero] at h
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, mul_pow]
  field_simp

/-- **The growth of the sum of the twist knots.** -/
theorem exists_tendsto_twistSum (hB : 11 ≤ B) (h : IsSaddle B u₀) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun N : ℕ => (-1) ^ N * ((N : ℂ) ^ 2 * twistSum B N) /
      (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * cexp (N * potential B u₀))) atTop (𝓝 C) := by
  obtain ⟨C, hC, hlim⟩ := exists_tendsto_sum_deriv (B := B) (by linarith) h (R := evenIntegral)
    tendsto_outerStart_div
    (by filter_upwards [eventually_ge_atTop 2] with N hN using differentiableOn_evenIntegral hN)
    (Eventually.of_forall fun N u _ => evenIntegral_neg N u)
    tendstoLocallyUniformlyOn_evenIntegral (mul_ne_zero two_ne_zero (innerLimit_ne_zero u₀))
  obtain ⟨K, hK0, hK⟩ := exists_norm_twistSum_sub_le B
  refine ⟨C / 2, div_ne_zero hC two_ne_zero, (hlim.div_const 2).congr_dist ?_⟩
  have hδ := sub_pos.2 (h.tailRate_lt hB)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa using (tendsto_pow_mul_exp_neg hδ 7).const_mul K)
  filter_upwards [hK, eventually_ge_atTop 2] with N hN hN2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hsum := sum_deriv_mul_evenIntegral B hN2 (n := outerStart N) (by rw [outerStart]; omega)
    (by rw [outerStart]; omega)
  have hpts : ∀ k : ℕ, ((2 * k + 1) / (2 * N) - 1 / 2 : ℂ) = colour N k := fun k => by
    rw [colour]
    push_cast
    rfl
  set D : ℂ := ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * cexp (N * potential B u₀) with hD
  have hDnorm : Real.exp (N * (potential B u₀).re) ≤ ‖D‖ := by
    rw [hD, norm_mul, norm_real, norm_exp, ← ofReal_natCast, re_ofReal_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hN1 (by norm_num))
  have hD0 : 0 < ‖D‖ := (Real.exp_pos _).trans_le hDnorm
  have hsum' : ∑ k ∈ Finset.Ico (outerStart N) (N - outerStart N),
      deriv (fun u => Complex.sin (2 * π * u) * cexp (I * π * B * N * u ^ 2 / 2) *
        evenIntegral N u) ((2 * k + 1) / (2 * N) - 1 / 2) =
      2 * ∑ c ∈ Finset.Ico (outerStart N) (N - outerStart N),
        deriv (fun u => twistPhase B N u * innerIntegral N u) (colour N c) := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => by rw [hpts]; rfl
  rw [hsum', dist_comm, dist_eq_norm]
  have e : ∀ a b : ℂ, (-1) ^ N * a / D - (-1) ^ N * (2 * b) / D / 2 = (-1) ^ N * ((a - b) / D) :=
    fun a b => by ring
  rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, div_le_iff₀ hD0]
  refine hN.trans ?_
  have h1 : Real.exp (N * tailRate) = Real.exp (-(((potential B u₀).re - tailRate) * N)) *
      Real.exp (N * (potential B u₀).re) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h1, ← mul_assoc, mul_assoc K]
  gcongr

end KashaevVolumeConjecture.TwistKnots
