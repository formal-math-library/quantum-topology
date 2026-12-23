import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Factor
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Mathlib.Analysis.Complex.Liouville

/-!
# The interpolated products of sines at an even level

At the level `2 N` the function `WRT.FigureEightAsymptotics.factor` interpolates the inverse of
`∏_{k ≤ n} 2 sin (π k / N)` at `π (2 n + 1) / (2 N)`.  On compact subsets of the strip
`0 < Re α < π` its exponent is `N lob / (2 π)` up to `O(1 / N)` and has derivative `O(N)`; at the
lattice points the logarithmic derivative is minus a sum of cotangents, up to a constant.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_norm_factorExponent_sub_le`: the leading term.
* `KashaevVolumeConjecture.TwistKnots.exists_norm_deriv_factorExponent_le`: the derivative.
* `KashaevVolumeConjecture.TwistKnots.deriv_factorExponent_lattice`: the sum of cotangents.
-/

noncomputable section

open Complex Set Filter Topology Metric
open WRT.FigureEightAsymptotics (factor factorExponent factor_eq lob lobDeriv)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

/-- The strip over which the interpolation is holomorphic. -/
def angleStrip : Set ℂ := {α | 0 < α.re ∧ α.re < π}

/-- The strip is open. -/
theorem isOpen_angleStrip : IsOpen angleStrip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

variable {Z : Set ℂ}

/-- The exponent of the interpolation is `N lob / (2 π)` up to `O(1 / N)`. -/
theorem exists_norm_factorExponent_sub_le (hZ : IsCompact Z) (hZs : Z ⊆ angleStrip) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ α ∈ Z,
      ‖factorExponent (2 * N) α - N * lob α / (2 * π)‖ ≤ C / N := by
  obtain ⟨C, hC⟩ :=
    WRT.FigureEightAsymptotics.hasExponentExpansion_factorExponent Z hZs hZ 0
  refine ⟨C / 2, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop' (r := 2) two_pos).eventually hC] with N hN α hα
  have h := hN α hα
  simp only [id, zero_add, Finset.range_one, Finset.sum_singleton,
    WRT.FigureEightAsymptotics.factorCoeff_zero, pow_zero, zero_div, sub_zero, pow_one] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (N : ℂ) * lob α / (2 * π) = ((2 * N : ℕ) : ℂ) * (lob α / (4 * π)) by
    push_cast; field_simp; ring]
  refine h.trans_eq ?_
  push_cast
  ring

/-- The exponent of the interpolation is `O(N)` on a compact part of the strip. -/
theorem exists_norm_factorExponent_le (hZ : IsCompact Z) (hZs : Z ⊆ angleStrip) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ α ∈ Z, ‖factorExponent (2 * N) α‖ ≤ C * N := by
  obtain ⟨C, hC⟩ := exists_norm_factorExponent_sub_le hZ hZs
  have hc : ContinuousOn lob Z := fun α hα =>
    (WRT.FigureEightAsymptotics.hasDerivAt_lob (hZs hα).1
      (hZs hα).2).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hZ.exists_bound_of_continuousOn hc
  refine ⟨|C| + |M| + 1, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1 α hα
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1 : ‖(N : ℂ) * lob α / (2 * π)‖ ≤ N * |M| := by
    rw [norm_div, norm_mul, norm_natCast, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_
    exact mul_le_mul_of_nonneg_left ((hM α hα).trans (le_abs_self M)) (by positivity)
  have h2 : C / N ≤ |C| * N :=
    (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
      ((div_le_self (abs_nonneg C) hN').trans (le_mul_of_one_le_right (abs_nonneg C) hN'))
  have h3 := norm_le_norm_sub_add (factorExponent (2 * N) α) ((N : ℂ) * lob α / (2 * π))
  nlinarith [hN α hα]

/-- The derivative of the exponent is `O(N)` on a compact part of the strip. -/
theorem exists_norm_deriv_factorExponent_le (hZ : IsCompact Z) (hZs : Z ⊆ angleStrip) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ α ∈ Z, ‖deriv (factorExponent (2 * N)) α‖ ≤ C * N := by
  obtain ⟨δ, hδ, hZδ⟩ := hZ.exists_cthickening_subset_open isOpen_angleStrip hZs
  obtain ⟨C, hC0, hC⟩ := exists_norm_factorExponent_le hZ.cthickening hZδ
  refine ⟨C / δ, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1 α hα
  have hball : closedBall α δ ⊆ cthickening δ Z := closedBall_subset_cthickening hα δ
  have hd : DiffContOnCl ℂ (factorExponent (2 * N)) (ball α δ) :=
    ((WRT.FigureEightAsymptotics.differentiableOn_factorExponent (by omega)).mono
      ((hball.trans hZδ))).diffContOnCl_ball subset_rfl
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd fun z hz =>
    hN z (hball (sphere_subset_closedBall hz))).trans_eq ?_
  ring

/-- The derivative of the interpolation. -/
theorem hasDerivAt_factor {r : ℕ} (hr : 2 ≤ r) {α : ℂ} (hα : α ∈ angleStrip) :
    HasDerivAt (factor r) (factor r α * deriv (factorExponent r) α) α := by
  rw [factor_eq, mul_assoc]
  exact ((WRT.FigureEightAsymptotics.differentiableOn_factorExponent hr).differentiableAt
    (isOpen_angleStrip.mem_nhds hα)).hasDerivAt.cexp.const_mul _

/-- The interpolation has no zeros. -/
theorem factor_ne_zero {r : ℕ} (hr : r ≠ 0) (α : ℂ) : factor r α ≠ 0 := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)
  rw [factor_eq]
  exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (exp_ne_zero _)

/-- The difference equation of the derivative of the exponent. -/
theorem deriv_factorExponent_sub {r : ℕ} (hr : 2 ≤ r) {α : ℂ} (h₀ : π / r < α.re)
    (h₁ : α.re < π - π / r) :
    deriv (factorExponent r) (α - π / r) =
      Complex.cot α + deriv (factorExponent r) (α + π / r) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hε : 0 < π / (r : ℝ) := by positivity
  have hre : ((π : ℂ) / r).re = π / r := by rw [← ofReal_natCast, ← ofReal_div, ofReal_re]
  have hm : α - π / r ∈ angleStrip := by
    constructor <;> rw [sub_re, hre] <;> linarith
  have hp : α + π / r ∈ angleStrip := by
    constructor <;> rw [add_re, hre] <;> linarith
  have hsin : Complex.sin α ≠ 0 := fun h => by
    have := WRT.FigureEightAsymptotics.re_sin_pos (α := α) (by linarith) (by linarith)
    rw [h, zero_re] at this
    exact this.false
  have h1 : HasDerivAt (fun z => factor r (z - π / r))
      (factor r (α - π / r) * deriv (factorExponent r) (α - π / r)) α := by
    simpa using (hasDerivAt_factor hr hm).comp_sub_const α (π / r)
  have h2 : HasDerivAt (fun z => 2 * Complex.sin z * factor r (z + π / r))
      (2 * Complex.cos α * factor r (α + π / r) + 2 * Complex.sin α *
        (factor r (α + π / r) * deriv (factorExponent r) (α + π / r))) α :=
    ((Complex.hasDerivAt_sin α).const_mul 2).mul
      ((hasDerivAt_factor hr hp).comp_add_const α (π / r))
  have heq : (fun z => factor r (z - π / r)) =ᶠ[𝓝 α]
      fun z => 2 * Complex.sin z * factor r (z + π / r) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h₀,
      (isOpen_lt continuous_re continuous_const).mem_nhds h₁] with z hz₀ hz₁
    exact WRT.FigureEightAsymptotics.factor_sub hr hz₀ hz₁
  have h := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [WRT.FigureEightAsymptotics.factor_sub hr h₀ h₁] at h
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hsin)
    (factor_ne_zero (by omega) (α + π / r))) (h.trans ?_)
  rw [Complex.cot]
  field_simp

/-- The sum of the cotangents of `π k / N` for `1 ≤ k ≤ n`. -/
def cotSum (N n : ℕ) : ℝ := ∑ k ∈ Finset.range n, Real.cot (π * (k + 1) / N)

/-- At the lattice points the derivative of the exponent is minus a sum of cotangents, up to a
constant. -/
theorem deriv_factorExponent_lattice {N a : ℕ} (ha : a < N) :
    deriv (factorExponent (2 * N)) (π * (2 * a + 1) / (2 * N)) =
      deriv (factorExponent (2 * N)) (π / (2 * N)) - cotSum N a := by
  induction a with
  | zero => simp [cotSum]
  | succ a ih =>
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have haN : (a : ℝ) + 2 ≤ N := by exact_mod_cast ha
    have hπ := Real.pi_pos
    have h := deriv_factorExponent_sub (r := 2 * N) (by omega)
      (α := ((π * (a + 1) / N : ℝ) : ℂ))
      (by rw [ofReal_re, Nat.cast_mul, Nat.cast_ofNat, div_lt_div_iff₀ (by positivity) hN]
          nlinarith [mul_pos hπ hN, mul_nonneg (mul_pos hπ hN).le (Nat.cast_nonneg (α := ℝ) a)])
      (by rw [ofReal_re, Nat.cast_mul, Nat.cast_ofNat,
            show π - π / (2 * (N : ℝ)) = π * (N - 1 / 2) / N by field_simp,
            div_lt_div_iff_of_pos_right hN]
          nlinarith)
    rw [show ((π * (a + 1) / N : ℝ) : ℂ) - π / (2 * N : ℕ) = π * (2 * a + 1) / (2 * N) by
        push_cast; field_simp; ring,
      show ((π * (a + 1) / N : ℝ) : ℂ) + π / (2 * N : ℕ) = π * (2 * (a + 1 : ℕ) + 1) / (2 * N) by
        push_cast; field_simp, ih (by omega), ← ofReal_cot] at h
    rw [cotSum, Finset.sum_range_succ, ← cotSum]
    push_cast at h ⊢
    linear_combination -h

/-- The sines of the multiples of `π / N` are at least `2 / N`. -/
theorem two_div_le_sin {N m : ℕ} (h₀ : 0 < m) (h₁ : m < N) : 2 / N ≤ Real.sin (π * m / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hπ := Real.pi_pos
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h₀
  have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast h₁
  rcases le_total (π * m / N) (π / 2) with h | h
  · refine le_trans ?_ (Real.mul_le_sin (by positivity) h)
    rw [show 2 / π * (π * m / N) = 2 * m / N by field_simp]
    gcongr
    linarith
  · rw [← Real.sin_pi_sub]
    have h' : π - π * m / N = π * (N - m) / N := by field_simp
    have h0 : 0 ≤ π - π * m / N := by
      rw [h']
      exact div_nonneg (mul_nonneg hπ.le (by linarith)) hN.le
    refine le_trans ?_ (Real.mul_le_sin h0 (by linarith))
    rw [h', show 2 / π * (π * (N - m) / N) = 2 * (N - m) / N by field_simp]
    gcongr
    linarith

/-- The sums of cotangents are at most `N ^ 2`. -/
theorem abs_cotSum_le {N n : ℕ} (hn : n < N) : |cotSum N n| ≤ (N : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (N : ℝ)
    fun k hk => ?_).trans ?_)
  · have hk' := Finset.mem_range.1 hk
    have h := two_div_le_sin (N := N) (m := k + 1) (by omega) (by omega)
    push_cast at h
    have hs : 0 < Real.sin (π * (k + 1) / N) := (by positivity : (0 : ℝ) < 2 / N).trans_le h
    rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    refine (Real.abs_cos_le_one _).trans ?_
    calc (1 : ℝ) ≤ N * (2 / N) := by rw [mul_div_cancel₀ _ hN.ne']; norm_num
      _ ≤ _ := by gcongr
  · rw [Finset.card_range, nsmul_eq_mul, sq]
    have : (n : ℝ) ≤ N := by exact_mod_cast hn.le
    gcongr

/-- The derivative of the exponent at the first lattice point is `O(N ^ 2)`. -/
theorem exists_norm_deriv_factorExponent_pi_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ‖deriv (factorExponent (2 * N)) (π / (2 * N))‖ ≤ C * (N : ℝ) ^ 2 := by
  have hπ := Real.pi_pos
  have hZ : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (π / 4) (3 * π / 4)) :=
    isCompact_Icc.image continuous_ofReal
  have hZs : (fun x : ℝ => (x : ℂ)) '' Icc (π / 4) (3 * π / 4) ⊆ angleStrip := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by rw [ofReal_re]; linarith [hx.1], by rw [ofReal_re]; linarith [hx.2]⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_deriv_factorExponent_le hZ hZs
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 4] with N hN hN4
  have hN0 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have h := deriv_factorExponent_lattice (N := N) (a := N / 2) (by omega)
  have hmem : (π * (2 * (N / 2 : ℕ) + 1) / (2 * N) : ℂ) ∈
      (fun x : ℝ => (x : ℂ)) '' Icc (π / 4) (3 * π / 4) := by
    have h1 : (N : ℝ) ≤ 2 * (N / 2 : ℕ) + 1 := by exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    have h2 : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
    refine ⟨π * (2 * (N / 2 : ℕ) + 1) / (2 * N), ⟨?_, ?_⟩, by push_cast; rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  have h1 := hN _ hmem
  rw [h] at h1
  have h2 := norm_le_norm_sub_add (deriv (factorExponent (2 * N)) (π / (2 * N)))
    ((cotSum N (N / 2) : ℝ) : ℂ)
  have h3 : ‖((cotSum N (N / 2) : ℝ) : ℂ)‖ ≤ (N : ℝ) ^ 2 := by
    rw [norm_real]
    exact abs_cotSum_le (by omega)
  have h4 : C * (N : ℝ) ≤ C * (N : ℝ) ^ 2 := by
    gcongr
    exact le_self_pow₀ (by linarith) two_ne_zero
  linarith

end KashaevVolumeConjecture.TwistKnots
