/-
The set of high real rate for the slope five.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Defs
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential

/-!
# The set of high real rate for the slope five

For `p = 5` the threshold is `193/200` and the collar has width `1/25`.  Where the real rate
reaches the threshold, a coordinate that leaves `[0, π/2]` stays close to it and forces the other
one into `[1/3, π/4]`, and the phase `5 (β - α)` has absolute value at most `2π`.

## Main results

* `WRT.FigureEightAsymptotics.Five.neg_coordinate`, `Five.large_coordinate`: the collar parts.
* `WRT.FigureEightAsymptotics.Five.abs_sub_le`: the strip.
* `WRT.FigureEightAsymptotics.Five.edge`, `Five.outside`, `Five.corner`: the fields of the
  dominance that concern the real rate alone.
-/

noncomputable section

open Set
open scoped Real

namespace WRT.FigureEightAsymptotics.Five

open Hyperbolic (lobachevsky)

/-- `Λ` is concave on `[0, π/2]`. -/
theorem concaveOn_lobachevsky : ConcaveOn ℝ (Icc 0 (π / 2)) lobachevsky := by
  have h := (strictConcaveOn_height 0).concaveOn.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simpa [height_zero_right] using h

/-- The real rate is symmetric. -/
theorem realRate_swap (x : ℝ × ℝ) : realRate (x.2, x.1) = realRate x := by
  simp [realRate, add_comm]

/-- The box is symmetric. -/
theorem swap_mem_box {ρ : ℝ} {x : ℝ × ℝ} (hx : x ∈ box ρ) : (x.2, x.1) ∈ box ρ :=
  ⟨hx.2, hx.1⟩

/-! ### Numerical bounds -/

/-- An upper bound of a logarithm from the Taylor polynomial of the exponential. -/
theorem log_le_of_le_sum {x y : ℝ} (n : ℕ) (hy : 0 < y) (hx : 0 ≤ x)
    (h : y ≤ ∑ i ∈ Finset.range n, x ^ i / i.factorial) : Real.log y ≤ x :=
  (Real.log_le_iff_le_exp hy).2 (h.trans (Real.sum_le_exp_of_nonneg hx n))

/-- `2 Λ ≤ 203/200` on `[0, π/2]`. -/
theorem two_mul_lobachevsky_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    2 * lobachevsky x ≤ 203 / 200 := by
  have := Hyperbolic.lobachevsky_le_pi_div_six h0 h1
  linarith [Hyperbolic.lobachevsky_pi_div_six_lt]

/-- `2 Λ (1/3) ≤ 943/1000`. -/
theorem lobachevsky_one_third_le : 2 * lobachevsky (1 / 3) ≤ 943 / 1000 := by
  have h := (Hyperbolic.lobachevsky_bounds (θ := 1 / 3) (by norm_num) (by norm_num)).2
  have hl : Real.log (3 / 2) ≤ 203 / 500 :=
    log_le_of_le_sum 5 (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  rw [show (2 : ℝ) * (1 / 3) = (3 / 2)⁻¹ by norm_num, Real.log_inv] at h
  norm_num at h ⊢
  linarith

/-- `2 Λ (π/4) ≤ 24/25`. -/
theorem lobachevsky_pi_div_four_le : 2 * lobachevsky (π / 4) ≤ 24 / 25 := by
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have h := (Hyperbolic.lobachevsky_bounds (θ := π / 4) (by positivity) (by linarith)).2
  have hl : (11 / 25 : ℝ) ≤ Real.log (2 * (π / 4)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have h3 : (π / 4) ^ 3 ≤ (79 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h5 : (π / 4) ^ 5 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have h7 : (π / 4) ^ 7 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hm := mul_le_mul (show (785 : ℝ) / 1000 ≤ π / 4 by linarith) hl (by norm_num) (by positivity)
  norm_num at h3 hm
  linarith

/-- The function `Λ` is above the secant of slope `-69/100` to the left of `π/2`. -/
theorem lobachevsky_pi_div_two_sub_ge {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 25) :
    69 / 100 * e ≤ lobachevsky (π / 2 - e) := by
  have hpi := Real.pi_gt_d2
  have hs : ∀ t ∈ Ioo (π / 2 - e) (π / 2), 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hmono : AntitoneOn (fun t => lobachevsky t + 69 / 100 * t) (Icc (π / 2 - e) (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -Real.log (2 * Real.sin t) + 69 / 100) (convex_Icc _ _)
      ((Hyperbolic.lobachevsky_continuous.add (by fun_prop)).continuousOn) (fun t ht => ?_)
      fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (((Hyperbolic.hasDerivAt_lobachevsky_log (hs t ht).ne').add
        (((hasDerivAt_id t).const_mul (69 / 100 : ℝ)).congr_deriv (mul_one _)))).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hcos : 1 - 1 / 1250 ≤ Real.sin t := by
        have h2 := Real.one_sub_sq_div_two_le_cos (x := π / 2 - t)
        rw [Real.cos_pi_div_two_sub] at h2
        nlinarith [ht.1, ht.2, mul_nonneg (show 0 ≤ 1 / 25 - (π / 2 - t) by linarith [ht.1])
          (show 0 ≤ 1 / 25 + (π / 2 - t) by linarith [ht.2])]
      have hlog : 69 / 100 ≤ Real.log (2 * Real.sin t) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by norm_num)).trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      linarith
  have := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [Hyperbolic.lobachevsky_pi_div_two] at this
  linarith

/-- Beyond `π/2` the envelope on the real line is negative, at most `-69/50` times the excess. -/
theorem envelope_large_le {x : ℝ} (h0 : π / 2 ≤ x) (h1 : x ≤ π / 2 + 1 / 25) :
    envelope x 0 ≤ -(69 / 50) * (x - π / 2) := by
  rw [envelope_of_nonneg (by linarith [Real.pi_pos]), height_zero_right,
    show x = π - (π - x) by ring, Hyperbolic.lobachevsky_pi_sub]
  have := lobachevsky_pi_div_two_sub_ge (e := x - π / 2) (by linarith) (by linarith)
  rw [show π / 2 - (x - π / 2) = π - x by ring] at this
  linarith

/-- Left of `0` the envelope on the real line is at most a multiple of the excess, given a bound
of its logarithm. -/
theorem envelope_neg_le {e m : ℝ} (h0 : 0 < e) (h1 : e ≤ 1 / 25)
    (hm : Real.log (2 * e) ≤ -m) :
    envelope (-e) 0 ≤ -(2 * (m - 1 - 1 / 1000)) * e := by
  have h := (Hyperbolic.lobachevsky_bounds (θ := e) h0 (by linarith)).2
  have he : envelope (-e) 0 = 2 * lobachevsky e + 4 * e * Real.log (2 * e) := by
    simp [envelope, abs_of_pos h0, max_eq_left h0.le, Real.sqrt_sq h0.le]
  have h2 : e ^ 2 ≤ 1 / 625 := by nlinarith
  have h3 : e ^ 3 ≤ e * (1 / 625) := by nlinarith
  have h5 : e ^ 5 ≤ e * (1 / 625) := by
    nlinarith [pow_le_one₀ h0.le (h1.trans (by norm_num)) (n := 2)]
  have h7 : e ^ 7 ≤ e * (1 / 625) := by
    nlinarith [pow_le_one₀ h0.le (h1.trans (by norm_num)) (n := 4)]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hm h0.le]

/-- Left of `0` the envelope on the real line is at most `-149/50 e`. -/
theorem envelope_neg_le_two {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1 / 25) :
    envelope (-e) 0 ≤ -(149 / 50) * e := by
  have hm : Real.log (2 * e) ≤ -(5 / 2) := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg, show (5 / 2 : ℝ) = 1 + 1 + 1 / 2 by
      norm_num, Real.exp_add, Real.exp_add]
    have hh : Real.exp (1 / 2) ≤ 33 / 20 :=
      (Real.exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hp : Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) ≤ 25 / 2 := by
      have := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2 : ℝ)]
    have : (2 / 25 : ℝ) ≤ (Real.exp 1 * Real.exp 1 * Real.exp (1 / 2))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]
      linarith
    linarith
  linarith [envelope_neg_le h0 h1 hm]

/-- An envelope on the real line over the box is at most `203/200`. -/
theorem envelope_le {x : ℝ} (h0 : -(1 / 25) ≤ x) (h1 : x ≤ π / 2 + 1 / 25) :
    envelope x 0 ≤ 203 / 200 := by
  rcases lt_or_ge x 0 with hx | hx
  · have := envelope_neg_le_two (e := -x) (by linarith) (by linarith)
    rw [neg_neg] at this
    linarith
  rcases le_or_gt x (π / 2) with hx' | hx'
  · rw [envelope_of_nonneg hx, height_zero_right]
    exact two_mul_lobachevsky_le hx hx'
  · linarith [envelope_large_le hx'.le h1]

/-! ### The parts of the set in the collar -/

/-- A coordinate where twice Lobachevsky's function reaches the threshold lies in `[1/3, π/4]`,
and to the right of `1/3` by a multiple of the surplus. -/
theorem mem_Icc_of_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2)
    (h : 193 / 200 ≤ 2 * lobachevsky x) :
    x ∈ Icc (1 / 3) (π / 4) ∧ 2 * lobachevsky x ≤ 943 / 1000 + 22 / 25 * (x - 1 / 3) := by
  have hpi := Real.pi_gt_d2
  have hlo : 1 / 3 ≤ x := by
    by_contra hlt
    push Not at hlt
    have := Hyperbolic.monotoneOn_lobachevsky ⟨h0, by linarith⟩
      ⟨by norm_num, by linarith⟩ hlt.le
    linarith [lobachevsky_one_third_le]
  have hhi : x ≤ π / 4 := by
    by_contra hlt
    push Not at hlt
    have := Hyperbolic.antitoneOn_lobachevsky ⟨by linarith, by linarith⟩
      ⟨by linarith, h1⟩ hlt.le
    linarith [lobachevsky_pi_div_four_le]
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  have hs : ∀ t ∈ Ioo (1 / 3 : ℝ) (π / 4), 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hmono : AntitoneOn (fun t => lobachevsky t - 11 / 25 * t) (Icc (1 / 3) (π / 4)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -Real.log (2 * Real.sin t) - 11 / 25) (convex_Icc _ _)
      ((Hyperbolic.lobachevsky_continuous.sub (by fun_prop)).continuousOn) (fun t ht => ?_)
      fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (((Hyperbolic.hasDerivAt_lobachevsky_log (hs t ht).ne').sub
        (((hasDerivAt_id t).const_mul (11 / 25 : ℝ)).congr_deriv (mul_one _)))).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have h3 : Real.sin (1 / 3) ≤ Real.sin t :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2]) ht.1.le
      have h4 := Real.sin_gt_sub_cube (x := 1 / 3) (by norm_num)
      have hlog : -(11 / 25) ≤ Real.log (2 * Real.sin t) := by
        rw [Real.le_log_iff_exp_le (by linarith [hs t ht]), Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) (by linarith [hs t ht])]
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
        rw [inv_le_comm₀ (by linarith [hs t ht]) (by positivity)]
        norm_num [Finset.sum_range_succ, Nat.factorial]
        norm_num at h4
        linarith
      linarith
  have := hmono (left_mem_Icc.2 (by linarith)) ⟨hlo, hhi⟩ hlo
  simp only at this
  linarith [lobachevsky_one_third_le]

/-- A coordinate left of `0`: it is near `0`, and the other one lies in `[1/3, π/4]`. -/
theorem neg_coordinate {x : ℝ × ℝ} (hx : x ∈ box (1 / 25))
    (h : 193 / 200 ≤ realRate x) (hneg : x.1 < 0) :
    -(1 / 80) ≤ x.1 ∧ x.2 ∈ Icc (1 / 3) (π / 4) ∧ envelope x.1 0 ≤ 0 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hx
  obtain ⟨e, he, hxe⟩ : ∃ e, 0 < e ∧ x.1 = -e := ⟨-x.1, by linarith, by ring⟩
  rw [hxe] at a0 ⊢
  have hA := envelope_neg_le_two he (by linarith)
  rw [realRate, hxe] at h
  have hb2 : x.2 ∈ Icc (0 : ℝ) (π / 2) := by
    refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
    · have := envelope_neg_le_two (e := -x.2) (by linarith) (by linarith)
      rw [neg_neg] at this
      linarith
    · linarith [envelope_large_le hlt.le b1]
  rw [envelope_of_nonneg hb2.1 0, height_zero_right] at h
  have hb := two_mul_lobachevsky_le hb2.1 hb2.2
  refine ⟨?_, (mem_Icc_of_le hb2.1 hb2.2 (by linarith)).1, by linarith⟩
  have he1 : e ≤ 1 / 59 := by linarith
  have hm : Real.log (2 * e) ≤ -(33 / 10) := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg, show (33 / 10 : ℝ) =
      1 + 1 + 1 + 3 / 10 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
    have hh : Real.exp (3 / 10) ≤ 136 / 100 :=
      (Real.exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hp : Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (3 / 10) ≤ 59 / 2 := by
      have h9 := Real.exp_one_lt_d9
      have hc : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ (272 / 100) ^ 3 := by
        rw [pow_succ, pow_two]
        gcongr <;> linarith
      nlinarith [Real.exp_pos (3 / 10 : ℝ), Real.exp_pos 1]
    have : (2 / 59 : ℝ) ≤ (Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (3 / 10))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]
      linarith
    linarith
  linarith [envelope_neg_le he (by linarith) hm]

/-- A coordinate beyond `π/2`: the other one lies in `[1/3, π/4]`, further to the right than the
excess. -/
theorem large_coordinate {x : ℝ × ℝ} (hx : x ∈ box (1 / 25))
    (h : 193 / 200 ≤ realRate x) (hbig : π / 2 < x.1) :
    x.2 ∈ Icc (1 / 3) (π / 4) ∧ x.1 - π / 2 ≤ x.2 - 1 / 3 ∧
      realRate x ≤ 943 / 1000 + 22 / 25 * (x.2 - 1 / 3) - 69 / 50 * (x.1 - π / 2) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hx
  have hA := envelope_large_le hbig.le a1
  rw [realRate] at h ⊢
  have hb2 : x.2 ∈ Icc (0 : ℝ) (π / 2) := by
    refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
    · have := envelope_neg_le_two (e := -x.2) (by linarith) (by linarith)
      rw [neg_neg] at this
      linarith
    · linarith [envelope_large_le hlt.le b1]
  rw [envelope_of_nonneg hb2.1 0, height_zero_right] at h ⊢
  obtain ⟨hm, ht⟩ := mem_Icc_of_le hb2.1 hb2.2 (by linarith)
  exact ⟨hm, by linarith, by linarith⟩

/-! ### The strip -/

/-- On the line `a = b + 2π/5` of the square twice the sum of the values is below the threshold. -/
theorem line_lt {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ π / 10) :
    2 * lobachevsky (b + 2 * π / 5) + 2 * lobachevsky b < 193 / 200 := by
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  set c := π / 10 - 1 / 4 with hc
  set a₀ := π / 2 - c with ha₀
  have hc0 : 0 < c := by linarith
  have hs : 0 < Real.sin a₀ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs' : 0 < Real.sin (1 / 4) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  set f := fun t => 2 * lobachevsky (t + 2 * π / 5) + 2 * lobachevsky t
  set D := -2 * Real.log (2 * Real.sin a₀) + -2 * Real.log (2 * Real.sin (1 / 4))
  have hshift : (1 / 4 : ℝ) + 2 * π / 5 = a₀ := by rw [ha₀, hc]; ring
  have hder : HasDerivAt f D (1 / 4) := by
    have h1 := ((Hyperbolic.hasDerivAt_lobachevsky_log hs.ne').comp_of_eq (1 / 4)
      ((hasDerivAt_id (1 / 4 : ℝ)).add_const (2 * π / 5)) hshift.symm).const_mul 2
    have h2 := (Hyperbolic.hasDerivAt_lobachevsky_log hs'.ne').const_mul 2
    refine (h1.add h2).congr_deriv ?_
    simp only [D]
    ring
  have hconc : ConcaveOn ℝ (Icc 0 (π / 10)) f := by
    refine ⟨convex_Icc _ _, fun u hu w hw s t hs ht hst => ?_⟩
    have k1 := concaveOn_lobachevsky.2 (x := u + 2 * π / 5) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      (y := w + 2 * π / 5) ⟨by linarith [hw.1], by linarith [hw.2]⟩ hs ht hst
    have k2 := concaveOn_lobachevsky.2 (x := u) ⟨hu.1, by linarith [hu.2]⟩
      (y := w) ⟨hw.1, by linarith [hw.2]⟩ hs ht hst
    simp only [smul_eq_mul, f] at k1 k2 ⊢
    rw [show s * (u + 2 * π / 5) + t * (w + 2 * π / 5) = s * u + t * w + 2 * π / 5 by
      linear_combination (2 * π / 5) * hst] at k1
    linarith
  have hq : (1 / 4 : ℝ) ∈ Icc 0 (π / 10) := ⟨by norm_num, by linarith⟩
  -- the slope at `1/4`
  have hsin : Real.sin a₀ = Real.cos c := by rw [ha₀, Real.sin_pi_div_two_sub]
  have hcl := Real.one_sub_sq_div_two_le_cos (x := c)
  have hsl := Real.sin_gt_sub_cube (x := 1 / 4) (by norm_num)
  have hsu := Real.sin_le (x := 1 / 4) (by norm_num)
  have hD : |D| ≤ 1 / 10 := by
    set P := 2 * Real.sin a₀ * (2 * Real.sin (1 / 4)) with hP
    have hD' : D = -2 * Real.log P := by
      rw [hP, Real.log_mul (by positivity) (by positivity)]
      simp only [D]
      ring
    have hP1 : P ≤ 1 := by
      have := Real.sin_le_one a₀
      rw [hP]
      nlinarith
    have hP2 : 24 / 25 ≤ P := by
      rw [hP, hsin]
      norm_num at hsl
      have : 997 / 1000 ≤ Real.cos c := by nlinarith
      nlinarith
    have hl := Real.one_sub_inv_le_log_of_pos (show 0 < P by linarith)
    have hl' := Real.log_nonpos (show 0 ≤ P by linarith) hP1
    have hinv : P⁻¹ ≤ 25 / 24 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    rw [hD', abs_le]
    constructor <;> linarith
  have htan : f b ≤ f (1 / 4) + D * (b - 1 / 4) := by
    rcases lt_trichotomy b (1 / 4) with hb | hb | hb
    · have h := hconc.le_slope_of_hasDerivAt ⟨h0, h1⟩ hq hb hder
      rw [slope_def_field, le_div_iff₀ (by linarith)] at h
      linarith
    · simp [hb]
    · have h := hconc.slope_le_of_hasDerivAt hq ⟨h0, h1⟩ hb hder
      rw [slope_def_field, div_le_iff₀ (by linarith)] at h
      linarith
  -- the value at `1/4`
  have hval : f (1 / 4) ≤ 469 / 500 := by
    have k1 := (Hyperbolic.lobachevsky_bounds (θ := 1 / 4) (by norm_num) (by norm_num)).2
    rw [show (2 : ℝ) * (1 / 4) = 2⁻¹ by norm_num, Real.log_inv] at k1
    norm_num at k1
    have k2 := (Hyperbolic.lobachevsky_bounds (θ := c) hc0 (by linarith)).2
    have k3 := (Hyperbolic.lobachevsky_bounds (θ := 2 * c) (by linarith) (by linarith)).1
    have k4 := Hyperbolic.two_mul_lobachevsky_sub_two_mul c
    rw [Real.log_mul two_ne_zero (by linarith : 2 * c ≠ 0)] at k3
    have k5 : c ^ 3 ≥ 0 := by positivity
    have k6 : c ^ 7 ≤ c ^ 3 := pow_le_pow_of_le_one hc0.le (by linarith) (by norm_num)
    have k7 : c ^ 5 ≤ c ^ 3 := pow_le_pow_of_le_one hc0.le (by linarith) (by norm_num)
    have k8 : c * Real.log 2 ≤ 1605 / 25000 * 0.6931471808 :=
      mul_le_mul (by linarith) Real.log_two_lt_d9.le (Real.log_nonneg one_le_two) (by norm_num)
    have k9 := Real.log_two_lt_d9
    simp only [f, hshift, ha₀, ← k4]
    norm_num at k8 k9 ⊢
    linarith [pow_nonneg hc0.le 5]
  have hb' : |b - 1 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have := (le_abs_self (D * (b - 1 / 4))).trans_eq (abs_mul _ _)
  have := mul_le_mul hD hb' (abs_nonneg _) (by norm_num)
  simp only [f] at htan hval
  linarith

/-- Inside the square the set of high real rate is in the strip. -/
theorem sub_le_of_square {a b : ℝ} (ha : a ≤ π / 2) (hb : 0 ≤ b)
    (h : 193 / 200 ≤ 2 * lobachevsky a + 2 * lobachevsky b) : a - b ≤ 2 * π / 5 := by
  by_contra hlt
  push Not at hlt
  have hpi := Real.pi_pos
  set d := a - b with hd
  set l := 1 / 2 - π / (5 * d) with hl
  have hd0 : 0 < d := by linarith
  have hl0 : 0 ≤ l := by
    rw [hl, sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hl1 : l ≤ 1 / 2 := by
    have : 0 ≤ π / (5 * d) := by positivity
    linarith
  have hA : a ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, ha⟩
  have hB : b ∈ Icc (0 : ℝ) (π / 2) := ⟨hb, by linarith⟩
  have k1 := concaveOn_lobachevsky.2 hA hB (show 0 ≤ 1 - l by linarith) hl0 (by ring)
  have k2 := concaveOn_lobachevsky.2 hA hB hl0 (show 0 ≤ 1 - l by linarith) (by ring)
  simp only [smul_eq_mul] at k1 k2
  have e : (1 - l) * a + l * b = l * a + (1 - l) * b + 2 * π / 5 := by
    have : (1 - 2 * l) * d = 2 * π / 5 := by rw [hl]; field_simp; ring
    rw [hd] at this
    linarith
  rw [e] at k1
  have hlb : 0 ≤ l * a + (1 - l) * b :=
    add_nonneg (mul_nonneg hl0 hA.1) (mul_nonneg (by linarith) hb)
  have hub : l * a + (1 - l) * b ≤ π / 10 := by
    have := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - l by linarith)
    have := mul_le_mul_of_nonneg_left hB.2 hl0
    linarith
  linarith [line_lt hlb hub]

/-- Over the set the first coordinate exceeds the second by at most `2π/5`. -/
theorem sub_le {x : ℝ × ℝ} (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x) :
    x.1 - x.2 ≤ 2 * π / 5 := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  rcases lt_or_ge x.1 0 with h1 | h1
  · obtain ⟨-, hm, -⟩ := neg_coordinate hx h h1
    linarith [hm.1]
  rcases lt_or_ge (π / 2) x.1 with h2 | h2
  · obtain ⟨hm, he, -⟩ := large_coordinate hx h h2
    linarith
  rcases lt_or_ge x.2 0 with h3 | h3
  · obtain ⟨he, hm, -⟩ := neg_coordinate (swap_mem_box hx) (by rwa [realRate_swap]) h3
    linarith [hm.2]
  rcases lt_or_ge (π / 2) x.2 with h4 | h4
  · linarith
  rw [realRate, envelope_of_nonneg h1, envelope_of_nonneg h3, height_zero_right,
    height_zero_right] at h
  exact sub_le_of_square h2 h3 h

/-- Over the set the phase `5 (β - α)` has absolute value at most `2π`. -/
theorem abs_sub_le {x : ℝ × ℝ} (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x) :
    |((5 : ℤ) : ℝ) * (x.2 - x.1)| ≤ 2 * π := by
  have h1 := sub_le hx h
  have h2 := sub_le (swap_mem_box hx) (by rwa [realRate_swap])
  simp only at h2
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-! ### The fields on the real rate -/

/-- The first coordinate of a point of the set is not at the ends of its interval. -/
theorem fst_mem_Ioo {x : ℝ × ℝ} (hx : x ∈ box (1 / 25)) (h : 193 / 200 ≤ realRate x) :
    x.1 ∈ Ioo (-(1 / 25)) (π / 2 + 1 / 25) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hx
  have hb := envelope_le b0 b1
  rw [realRate] at h
  refine ⟨a0.lt_of_ne fun he => ?_, a1.lt_of_ne fun he => ?_⟩
  · rw [← he] at h
    linarith [envelope_neg_le_two (e := 1 / 25) (by norm_num) le_rfl]
  · rw [he] at h
    linarith [envelope_large_le (x := π / 2 + 1 / 25) (by linarith) le_rfl]

/-- The set stays away from the boundary of the box. -/
theorem edge : ∀ x ∈ box (1 / 25 : ℝ), 193 / 200 ≤ realRate x → x ∈ interior (box (1 / 25)) := by
  intro x hx h
  rw [box, interior_prod_eq, interior_Icc]
  refine ⟨fst_mem_Ioo hx h, ?_⟩
  exact fst_mem_Ioo (swap_mem_box hx) (by rwa [realRate_swap])

/-- Outside the translates of the box the terms are small. -/
theorem outside : ∀ a ∈ Icc (π / 2 + 1 / 25) (π - 1 / 25),
    2 * lobachevsky a + 2 * lobachevsky (π / 6) < 193 / 200 := by
  intro a ha
  have hpi := Real.pi_gt_d2
  have h1 := lobachevsky_pi_div_two_sub_ge (e := 1 / 25) (by norm_num) le_rfl
  have h2 : 69 / 100 * (1 / 25 : ℝ) ≤ lobachevsky (1 / 25) := by
    have h := (Hyperbolic.lobachevsky_bounds (θ := 1 / 25) (by norm_num) (by norm_num)).1
    have hl : Real.log (2 * (1 / 25)) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    norm_num at h hl ⊢
    linarith
  have hseg := concaveOn_lobachevsky.ge_on_segment (x := 1 / 25) (y := π / 2 - 1 / 25) (z := π - a)
    ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩
    (by rw [segment_eq_Icc (by linarith)]; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩)
  rw [show lobachevsky a = -lobachevsky (π - a) by
    rw [Hyperbolic.lobachevsky_pi_sub, neg_neg]]
  have := le_min h2 h1
  linarith [Hyperbolic.lobachevsky_pi_div_six_lt]

/-- Near a corner both factors are small. -/
theorem corner : 4 * lobachevsky (1 / 25) < 193 / 200 := by
  have h := (Hyperbolic.lobachevsky_bounds (θ := 1 / 25) (by norm_num) (by norm_num)).2
  have hl : Real.log (25 / 2) ≤ 3 :=
    log_le_of_le_sum 5 (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  rw [show (2 : ℝ) * (1 / 25) = (25 / 2)⁻¹ by norm_num, Real.log_inv] at h
  norm_num at h ⊢
  linarith

end WRT.FigureEightAsymptotics.Five

end
