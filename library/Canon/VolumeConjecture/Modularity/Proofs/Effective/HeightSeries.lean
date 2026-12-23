/-
The Fourier series of the height of the classical dilogarithm.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.UpperRate
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The series of the height

For `0 < a < 1` and `0 ≤ b` the height is
`π (1/2 - a) b + ∑ exp (-2π k b) sin (2π k a) / (2π k²)`: on the real line this is the Fourier
series of Lobachevsky's function, and the derivatives in `b` agree by the series of the logarithm.
By summation by parts the tail from `K` on is at most `exp (-2π K b) / (2π K² sin (π a))`.

## Main results

* `VolumeConjecture.ModularityAux.termHeight_eq_tsum`: the series.
* `VolumeConjecture.ModularityAux.abs_termHeight_sub_sum_le`: the bound of the tail.
-/

open Complex Set Filter
open WRT.FigureEightAsymptotics (log_one_sub_exp)
open VolumeConjecture.Expansion
open scoped Real Topology

namespace VolumeConjecture.ModularityAux

/-- A term of the series of the height. -/
noncomputable def heightMode (a b : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(2 * π * b)) ^ k * Real.sin (2 * π * k * a) / (2 * π * k ^ 2)

variable {a b : ℝ}

theorem exp_neg_le_one (hb : 0 ≤ b) : Real.exp (-(2 * π * b)) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

theorem norm_heightMode_le (hb : 0 ≤ b) (k : ℕ) : ‖heightMode a b k‖ ≤ 1 / (k : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [heightMode]
  have hk' : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [heightMode, norm_div, Real.norm_of_nonneg (show 0 ≤ 2 * π * (k : ℝ) ^ 2 by positivity),
    norm_mul, Real.norm_of_nonneg (show 0 ≤ Real.exp (-(2 * π * b)) ^ k by positivity),
    div_le_div_iff₀ (by positivity) hk', one_mul]
  have h1 := pow_le_one₀ (n := k) (Real.exp_pos _).le (exp_neg_le_one hb)
  have h2 := Real.abs_sin_le_one (2 * π * k * a)
  rw [Real.norm_eq_abs]
  calc _ ≤ 1 * 1 * (k : ℝ) ^ 2 := by gcongr
    _ ≤ 2 * π * (k : ℝ) ^ 2 := by nlinarith [Real.pi_gt_three]

theorem summable_heightMode (hb : 0 ≤ b) : Summable (heightMode a b) :=
  .of_norm_bounded (Real.summable_one_div_nat_pow.2 one_lt_two) (norm_heightMode_le hb)

/-- The derivatives agree. -/
theorem arg_sin_eq_tsum (ha : a ∈ Ioo 0 1) (hb : 0 < b) :
    arg (Complex.sin ((π * a : ℝ) + (π * b : ℝ) * I)) = π * (1 / 2 - a) +
      ∑' k : ℕ, -(Real.exp (-(2 * π * b)) ^ k * Real.sin (2 * π * k * a) / k) := by
  set α : ℂ := (π * a : ℝ) + (π * b : ℝ) * I with hα
  have hre : α.re = π * a := by simp [hα]
  have hlog := log_one_sub_exp (α := α) (hre ▸ mul_pos Real.pi_pos ha.1)
    (hre ▸ mul_lt_of_lt_one_right Real.pi_pos ha.2)
  set w : ℂ := cexp (2 * I * α) with hw
  have e : w = (Real.exp (-(2 * π * b)) : ℝ) * cexp (((2 * π * a : ℝ) : ℂ) * I) := by
    rw [hw, ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hα]
    push_cast
    linear_combination (2 * (π : ℂ) * b) * I_sq
  have hn : ‖w‖ < 1 := by
    rw [e, norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hsum := Complex.hasSum_im (hasSum_taylorSeries_neg_log hn)
  have hterm : ∀ k : ℕ, (w ^ k / k).im =
      Real.exp (-(2 * π * b)) ^ k * Real.sin (2 * π * k * a) / k := fun k => by
    rw [e, mul_pow, ← Complex.exp_nat_mul, ← ofReal_pow, div_natCast_im, im_ofReal_mul,
      show (k : ℂ) * (((2 * π * a : ℝ) : ℂ) * I) = ((2 * π * k * a : ℝ) : ℂ) * I by
        push_cast; ring, exp_ofReal_mul_I_im]
  simp only [hterm, hlog] at hsum
  have h2 : arg (2 * Complex.sin α) = arg (Complex.sin α) := by
    rw [← ofReal_ofNat, arg_real_mul _ two_pos]
  rw [tsum_neg, hsum.tsum_eq]
  simp [log_im, h2, hre]
  ring

/-- The height and the series have the same derivative. -/
theorem hasDerivAt_tsum_heightMode (ha : a ∈ Ioo 0 1) (hb : 0 < b) :
    HasDerivAt (fun u => termHeight a u - (π * (1 / 2 - a) * u + ∑' k, heightMode a u k)) 0 b := by
  have hu : Summable fun k : ℕ => Real.exp (-(π * b)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun k u => heightMode a u k)
    (g' := fun k u => -(Real.exp (-(2 * π * u)) ^ k * Real.sin (2 * π * k * a) / k)) hu
    isOpen_Ioi isPreconnected_Ioi (t := Ioi (b / 2)) (y := b) (y₀ := b)
    (fun k u _ => ?_) (fun k u hu => ?_) (mem_Ioi.2 (by linarith)) (summable_heightMode hb.le)
    (mem_Ioi.2 (by linarith))
  · refine ((hasDerivAt_termHeight_snd ha.1 ha.2 b).sub
      (((hasDerivAt_id b).const_mul _).add hd)).congr_deriv ?_
    rw [arg_sin_eq_tsum ha hb]
    simp
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [heightMode] using hasDerivAt_const u (0 : ℝ)
    refine (((((hasDerivAt_id u).const_mul (2 * π)).neg.exp.pow k).mul_const
      (Real.sin (2 * π * k * a))).div_const (2 * π * k ^ 2)).congr_deriv ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [id_eq, mul_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_left, Pi.neg_apply]
    field_simp
    ring
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rw [norm_neg, norm_div, Real.norm_natCast, norm_mul,
      Real.norm_of_nonneg (show 0 ≤ Real.exp (-(2 * π * u)) ^ k by positivity)]
    refine (div_le_self (by positivity) (Nat.one_le_cast.2 hk)).trans
      ((mul_le_of_le_one_right (by positivity) ?_).trans ?_)
    · exact Real.abs_sin_le_one _
    · exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, mem_Ioi.1 hu])) _

/-- **The series of the height.** -/
theorem termHeight_eq_tsum (ha : a ∈ Ioo 0 1) (hb : 0 ≤ b) :
    termHeight a b = π * (1 / 2 - a) * b + ∑' k, heightMode a b k := by
  set g : ℝ → ℝ := fun u => termHeight a u - (π * (1 / 2 - a) * u + ∑' k, heightMode a u k)
  have hmode : ∀ k, Continuous fun u => heightMode a u k := fun k => by
    unfold heightMode
    fun_prop
  have hc : ContinuousOn g (Ici 0) := by
    refine (continuousOn_termHeight.comp (f := fun u => (a, u)) (by fun_prop) fun u _ =>
      ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, mem_univ _⟩).sub
        ((continuous_const.mul continuous_id).continuousOn.add ?_)
    exact continuousOn_tsum (fun k => (hmode k).continuousOn)
      (Real.summable_one_div_nat_pow.2 one_lt_two) fun k u hu => norm_heightMode_le hu k
  have hd : ∀ u ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt g 0 (interior (Ici 0)) u :=
    fun u hu => (hasDerivAt_tsum_heightMode ha (interior_Ici.subset hu)).hasDerivWithinAt
  have h1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hc hd (fun _ _ => le_rfl)
    self_mem_Ici hb hb
  have h2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc hd (fun _ _ => le_rfl)
    self_mem_Ici hb hb
  have h0 : g 0 = 0 := by
    have hs := Hyperbolic.hasSum_lobachevsky (π * a)
    simp only [g, mul_zero, zero_add, sub_eq_zero, termHeight_zero_right,
      show Canon.lobachevsky (π * a) = Hyperbolic.lobachevsky (π * a) from rfl, ← hs.tsum_eq,
      ← tsum_div_const]
    refine tsum_congr fun k => ?_
    simp [heightMode]
    field_simp
  simp only [g] at h1 h2 h0
  linarith

/-- Summation by parts against a telescoping sequence bounded by one. -/
theorem abs_sum_mul_sub_le {A c : ℕ → ℝ} {K : ℕ} (hA : ∀ k, K ≤ k → A (k + 1) ≤ A k)
    (hA0 : ∀ k, K ≤ k → 0 ≤ A k) (hc : ∀ k, |c k| ≤ 1) {M : ℕ} (hM : K ≤ M) :
    |∑ k ∈ Finset.Ico K M, A k * (c k - c (k + 1))| ≤ 2 * A K := by
  have key : |(∑ k ∈ Finset.Ico K M, A k * (c k - c (k + 1))) + A M * c M - A K * c K| ≤
      A K - A M := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM]
      rw [abs_le] at ih ⊢
      have h := abs_le.1 (hc (M + 1))
      constructor <;> nlinarith [hA M hM, mul_le_mul_of_nonneg_left h.1 (sub_nonneg.2 (hA M hM)),
        mul_le_mul_of_nonneg_left h.2 (sub_nonneg.2 (hA M hM))]
  have h1 := abs_le.1 (hc K)
  have h2 := abs_le.1 (hc M)
  have h3 := hA0 K le_rfl
  have h4 := hA0 M hM
  rw [abs_le] at key ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 h3, mul_le_mul_of_nonneg_left h1.2 h3,
    mul_le_mul_of_nonneg_left h2.1 h4, mul_le_mul_of_nonneg_left h2.2 h4]

/-- **The tail of the series.** -/
theorem abs_termHeight_sub_sum_le (ha : a ∈ Ioo 0 1) (hb : 0 ≤ b) {K : ℕ} (hK : 0 < K) :
    |termHeight a b - (π * (1 / 2 - a) * b + ∑ k ∈ Finset.range K, heightMode a b k)| ≤
      Real.exp (-(2 * π * b)) ^ K / (2 * π * K ^ 2 * Real.sin (π * a)) := by
  have hs : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1)
    (mul_lt_of_lt_one_right Real.pi_pos ha.2)
  set A : ℕ → ℝ := fun k => Real.exp (-(2 * π * b)) ^ k / (k : ℝ) ^ 2
  set c : ℕ → ℝ := fun k => Real.cos (2 * π * k * a - π * a)
  have hq := exp_neg_le_one hb
  have hpart : ∀ M, K ≤ M →
      |∑ k ∈ Finset.Ico K M, heightMode a b k| ≤ A K / (2 * π * Real.sin (π * a)) := by
    intro M hM
    have e : ∑ k ∈ Finset.Ico K M, heightMode a b k =
        (∑ k ∈ Finset.Ico K M, A k * (c k - c (k + 1))) / (4 * π * Real.sin (π * a)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : (k : ℝ) ≠ 0 := by
        have := (Finset.mem_Ico.1 hk).1
        exact Nat.cast_ne_zero.2 (by omega)
      have hcc : c k - c (k + 1) = 2 * Real.sin (π * a) * Real.sin (2 * π * k * a) := by
        simp only [c]
        rw [show 2 * π * ((k + 1 : ℕ) : ℝ) * a - π * a = 2 * π * k * a + π * a by push_cast; ring,
          Real.cos_sub, Real.cos_add]
        ring
      rw [hcc, heightMode]
      simp only [A]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (show 0 < 4 * π * Real.sin (π * a) by positivity)]
    refine (div_le_div_of_nonneg_right (abs_sum_mul_sub_le (fun k hk => ?_) (fun k _ => ?_)
      (fun k => Real.abs_cos_le_one _) hM) (by positivity)).trans_eq (by field_simp; ring)
    · have : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      simp only [A]
      gcongr ?_ / ?_
      · exact pow_le_pow_of_le_one (Real.exp_pos _).le hq k.le_succ
      · gcongr
        omega
    · positivity
  have hlim : Tendsto (fun M => |∑ k ∈ Finset.Ico K M, heightMode a b k|) atTop
      (𝓝 |(∑' k, heightMode a b k) - ∑ k ∈ Finset.range K, heightMode a b k|) := by
    refine (((summable_heightMode hb).hasSum.tendsto_sum_nat.sub_const _).congr' ?_).abs
    filter_upwards [eventually_ge_atTop K] with M hM
    rw [Finset.sum_Ico_eq_sub _ hM]
  rw [termHeight_eq_tsum ha hb, add_sub_add_left_eq_sub]
  refine (le_of_tendsto hlim ((eventually_ge_atTop K).mono hpart)).trans_eq ?_
  simp only [A]
  field_simp

end VolumeConjecture.ModularityAux
