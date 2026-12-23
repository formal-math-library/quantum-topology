import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The coordinates of the smoothed cross

The cross of the two axes of a torus, smoothed at its centre by the arcs of the model smoothing, is
one closed curve of length two that turns once along each axis. `cornerY` is its second
coordinate at the parameter `s`, and the first is `s - cornerY`: along each axis one of them is
constant. `slabHeight` is a periodic height that rests near the integers and increases elsewhere.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter

namespace Canon.Skein

/-- The second coordinate of the smoothed cross at the parameter `s`. -/
def cornerY (δ s : ℝ) : ℝ :=
  let m := ⌊s + 1 / 2⌋
  let x := s - m
  if Even m then (x + δ * smoothingWidth (x / δ)) / 2 + (m : ℝ) / 2
  else (x - δ * smoothingWidth (x / δ)) / 2 + ((m : ℝ) + 1) / 2

variable {δ : ℝ}

lemma mul_smoothingWidth_of_half_le (hδ : 0 < δ) {x : ℝ} (hx : δ / 2 ≤ |x|) :
    δ * smoothingWidth (x / δ) = |x| := by
  rw [smoothingWidth_of_half_le_abs, abs_div, abs_of_pos hδ, mul_div_cancel₀ _ hδ.ne']
  rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
  linarith

variable (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
include hδ hδ'

/-- Near an even centre the second coordinate follows the first arc. -/
lemma cornerY_even {s : ℝ} (k : ℤ) (h : |s - 2 * k| ≤ 3 / 4) :
    cornerY δ s = (s - 2 * k + δ * smoothingWidth ((s - 2 * k) / δ)) / 2 + k := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy ⌊s + 1 / 2⌋ (2 * k) with hm | hm | hm
  · have hm' : ⌊s + 1 / 2⌋ = 2 * k - 1 := by
      have : (2 * k - 1 : ℤ) ≤ ⌊s + 1 / 2⌋ := Int.le_floor.2 (by push_cast; linarith)
      omega
    have hs : s + 1 / 2 < (2 * k : ℤ) := by
      have := Int.lt_floor_add_one (s + 1 / 2)
      rw [hm'] at this
      push_cast at this ⊢; linarith
    push_cast at hs
    have ho : ¬Even ⌊s + 1 / 2⌋ := by rw [hm']; exact Int.not_even_iff.2 (by omega)
    simp only [cornerY, ho, if_false]
    rw [hm', mul_smoothingWidth_of_half_le hδ, mul_smoothingWidth_of_half_le hδ,
      abs_of_neg (show s - 2 * k < 0 by linarith),
      abs_of_pos (show 0 < s - ((2 * k - 1 : ℤ) : ℝ) by push_cast; linarith)]
    · push_cast; ring
    · rw [abs_of_neg (by linarith)]; linarith
    · push_cast; rw [abs_of_pos (by linarith)]; linarith
  · have he : Even ⌊s + 1 / 2⌋ := by rw [hm]; exact even_two_mul k
    simp only [cornerY, he, if_true]
    rw [hm]
    push_cast; ring
  · have hm' : ⌊s + 1 / 2⌋ = 2 * k + 1 := by
      have : ⌊s + 1 / 2⌋ < 2 * k + 2 := Int.floor_lt.2 (by push_cast; linarith)
      omega
    have hs : ((2 * k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 := hm' ▸ Int.floor_le (s + 1 / 2)
    push_cast at hs
    have ho : ¬Even ⌊s + 1 / 2⌋ := by rw [hm']; exact Int.not_even_iff.2 (by omega)
    simp only [cornerY, ho, if_false]
    rw [hm', mul_smoothingWidth_of_half_le hδ, mul_smoothingWidth_of_half_le hδ,
      abs_of_pos (show 0 < s - 2 * k by linarith),
      abs_of_neg (show s - ((2 * k + 1 : ℤ) : ℝ) < 0 by push_cast; linarith)]
    · push_cast; ring
    · rw [abs_of_pos (by linarith)]; linarith
    · push_cast; rw [abs_of_neg (by linarith)]; linarith

omit hδ hδ' in
lemma cornerY_add_two (s : ℝ) : cornerY δ (s + 2) = cornerY δ s + 1 := by
  have e : ⌊s + 2 + 1 / 2⌋ = ⌊s + 1 / 2⌋ + 2 := by
    rw [show s + 2 + 1 / 2 = s + 1 / 2 + ((2 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
  simp only [cornerY, e, Int.even_add, even_two, iff_true]
  rw [show s + 2 - ((⌊s + 1 / 2⌋ + 2 : ℤ) : ℝ) = s - ⌊s + 1 / 2⌋ by push_cast; ring]
  split_ifs <;> push_cast <;> ring

/-- Near an odd centre the second coordinate follows the second arc. -/
lemma cornerY_odd {s : ℝ} (k : ℤ) (h : |s - (2 * k + 1)| ≤ 3 / 4) :
    cornerY δ s =
      (s - (2 * k + 1) - δ * smoothingWidth ((s - (2 * k + 1)) / δ)) / 2 + (k + 1) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy ⌊s + 1 / 2⌋ (2 * k + 1) with hm | hm | hm
  · rw [cornerY_even hδ hδ' k (abs_le.2 ⟨by linarith, by
      have := Int.floor_lt.1 (show ⌊s + 1 / 2⌋ < 2 * k + 1 from hm)
      push_cast at this; linarith⟩)]
    have hs : s + 1 / 2 < ((2 * k + 1 : ℤ) : ℝ) := Int.floor_lt.1 hm
    push_cast at hs
    rw [mul_smoothingWidth_of_half_le hδ (x := s - 2 * k) (by rw [abs_of_pos] <;> linarith),
      mul_smoothingWidth_of_half_le hδ (x := s - (2 * k + 1)) (by rw [abs_of_neg] <;> linarith),
      abs_of_pos (show 0 < s - 2 * k by linarith),
      abs_of_neg (show s - (2 * k + 1) < 0 by linarith)]
    ring
  · have ho : ¬Even ⌊s + 1 / 2⌋ := by rw [hm]; exact Int.not_even_iff.2 (by omega)
    simp only [cornerY, ho, if_false]
    rw [hm]
    push_cast; ring
  · have hs : ((2 * k + 2 : ℤ) : ℝ) ≤ s + 1 / 2 :=
      le_trans (by exact_mod_cast (show 2 * k + 2 ≤ ⌊s + 1 / 2⌋ by omega)) (Int.floor_le _)
    push_cast at hs
    rw [cornerY_even hδ hδ' (k + 1) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)]
    push_cast
    rw [mul_smoothingWidth_of_half_le hδ (x := s - 2 * (k + 1)) (by rw [abs_of_neg] <;> linarith),
      mul_smoothingWidth_of_half_le hδ (x := s - (2 * k + 1)) (by rw [abs_of_pos] <;> linarith),
      abs_of_pos (show 0 < s - (2 * k + 1) by linarith),
      abs_of_neg (show s - 2 * (k + 1) < 0 by linarith)]
    ring

omit hδ hδ' in
lemma exists_abs_sub_le (s : ℝ) :
    ∃ k : ℤ, |s - 2 * k| ≤ 1 / 2 ∨ |s - (2 * k + 1)| ≤ 1 / 2 := by
  have h1 := Int.floor_le (s + 1 / 2)
  have h2 := Int.lt_floor_add_one (s + 1 / 2)
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := Int.even_or_odd ⌊s + 1 / 2⌋ <;> rw [hj] at h1 h2 <;>
    push_cast at h1 h2 <;> refine ⟨j, ?_⟩
  · exact .inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact .inr (abs_le.2 ⟨by linarith, by linarith⟩)

lemma contDiff_cornerY : ContDiff ℝ ∞ (cornerY δ) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  have := contDiff_smoothingWidth
  obtain ⟨k, hk | hk⟩ := exists_abs_sub_le s
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun t : ℝ =>
      (t - 2 * k + δ * smoothingWidth ((t - 2 * k) / δ)) / 2 + k) (by fun_prop) ?_
    filter_upwards [(show Continuous fun t : ℝ => |t - 2 * (k : ℝ)| by fun_prop).continuousAt
      |>.eventually_lt continuousAt_const (show |s - 2 * (k : ℝ)| < 3 / 4 by linarith)] with t ht
    exact cornerY_even hδ hδ' k ht.le
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun t : ℝ =>
      (t - (2 * k + 1) - δ * smoothingWidth ((t - (2 * k + 1)) / δ)) / 2 + (k + 1)) (by fun_prop) ?_
    filter_upwards [(show Continuous fun t : ℝ => |t - (2 * (k : ℝ) + 1)| by fun_prop).continuousAt
      |>.eventually_lt continuousAt_const (show |s - (2 * (k : ℝ) + 1)| < 3 / 4 by linarith)]
        with t ht
    exact cornerY_odd hδ hδ' k ht.le

omit hδ hδ' in
/-- The profile of the smoothing has slope at most one. -/
lemma abs_deriv_smoothingWidth_le (w : ℝ) : |deriv smoothingWidth w| ≤ 1 := by
  have hW := smoothingWidth_pos w
  have hST : HasDerivAt (fun v : ℝ => smoothTransition (1 - 4 * v ^ 2))
      (deriv smoothTransition (1 - 4 * w ^ 2) * -(8 * w)) w :=
    (smoothTransition.contDiff.differentiable (n := 1) (by simp) _).hasDerivAt.comp w
      ((((hasDerivAt_id' w).fun_pow 2).const_mul 4).const_sub 1 |>.congr_deriv (by simp; ring))
  have hsq : HasDerivAt (fun v => smoothingWidth v * smoothingWidth v)
      (2 * w * (1 - deriv smoothTransition (1 - 4 * w ^ 2))) w := by
    rw [show (fun v => smoothingWidth v * smoothingWidth v) =
      fun v => v ^ 2 + smoothTransition (1 - 4 * v ^ 2) / 4 from funext fun v => by
        rw [← sq, sq_smoothingWidth, bend]; ring]
    exact (((hasDerivAt_id' w).fun_pow 2).add (hST.div_const 4)).congr_deriv (by simp; ring)
  have hd := (contDiff_smoothingWidth.differentiable (by simp) w).hasDerivAt
  have e := (hd.mul hd).unique hsq
  have hb : |1 - deriv smoothTransition (1 - 4 * w ^ 2)| ≤ 1 := abs_le.2
    ⟨by linarith [deriv_smoothTransition_le_two (1 - 4 * w ^ 2)],
      by linarith [smoothTransition.monotone.deriv_nonneg (x := 1 - 4 * w ^ 2)]⟩
  have hw : |w| ≤ smoothingWidth w :=
    Real.abs_le_sqrt (show w ^ 2 ≤ w ^ 2 + 4 * bend (w ^ 2) by linarith [bend_nonneg (w ^ 2)])
  refine le_of_mul_le_mul_left ?_ hW
  calc smoothingWidth w * |deriv smoothingWidth w|
      = |w * (1 - deriv smoothTransition (1 - 4 * w ^ 2))| := by
        rw [show (w * (1 - deriv smoothTransition (1 - 4 * w ^ 2))) =
          smoothingWidth w * deriv smoothingWidth w by linarith, abs_mul, abs_of_pos hW]
    _ ≤ smoothingWidth w * 1 := by
        rw [abs_mul]; exact mul_le_mul hw hb (abs_nonneg _) hW.le

/-- The second coordinate never decreases, and never faster than the parameter. -/
theorem deriv_cornerY_mem (s : ℝ) : deriv (cornerY δ) s ∈ Icc (0 : ℝ) 1 := by
  have hd : ∀ a : ℝ, HasDerivAt (fun t : ℝ => δ * smoothingWidth ((t - a) / δ))
      (deriv smoothingWidth ((s - a) / δ)) s := fun a =>
    (((contDiff_smoothingWidth.differentiable (by simp) _).hasDerivAt.comp s
      (((hasDerivAt_id' s).sub_const a).div_const δ)).const_mul δ).congr_deriv (by field_simp)
  obtain ⟨k, hk | hk⟩ := exists_abs_sub_le s
  · have h : cornerY δ =ᶠ[𝓝 s] fun t : ℝ =>
        (t - 2 * k + δ * smoothingWidth ((t - 2 * k) / δ)) / 2 + k := by
      filter_upwards [(show Continuous fun t : ℝ => |t - 2 * (k : ℝ)| by fun_prop).continuousAt
        |>.eventually_lt continuousAt_const (show |s - 2 * (k : ℝ)| < 3 / 4 by linarith)] with t ht
      exact cornerY_even hδ hδ' k ht.le
    rw [h.deriv_eq, ((((hasDerivAt_id' s).sub_const _).fun_add (hd (2 * k))).div_const 2
      |>.add_const (k : ℝ)).deriv]
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_deriv_smoothingWidth_le ((s - 2 * k) / δ))
    constructor <;> linarith
  · have h : cornerY δ =ᶠ[𝓝 s] fun t : ℝ =>
        (t - (2 * k + 1) - δ * smoothingWidth ((t - (2 * k + 1)) / δ)) / 2 + (k + 1) := by
      filter_upwards [(show Continuous fun t : ℝ => |t - (2 * (k : ℝ) + 1)| by fun_prop
        ).continuousAt.eventually_lt continuousAt_const
        (show |s - (2 * (k : ℝ) + 1)| < 3 / 4 by linarith)] with t ht
      exact cornerY_odd hδ hδ' k ht.le
    rw [h.deriv_eq, ((((hasDerivAt_id' s).sub_const _).fun_sub (hd (2 * k + 1))).div_const 2
      |>.add_const ((k : ℝ) + 1)).deriv]
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_deriv_smoothingWidth_le ((s - (2 * k + 1)) / δ))
    constructor <;> linarith

omit hδ' in
lemma abs_le_mul_smoothingWidth (x : ℝ) : |x| ≤ δ * smoothingWidth (x / δ) := by
  have h : |x / δ| ≤ smoothingWidth (x / δ) := by
    rw [smoothingWidth, Real.le_sqrt (abs_nonneg _) (by positivity [bend_nonneg ((x / δ) ^ 2)]),
      sq_abs]
    linarith [bend_nonneg ((x / δ) ^ 2)]
  have := mul_le_mul_of_nonneg_left h hδ.le
  rwa [abs_div, abs_of_pos hδ, mul_div_cancel₀ _ hδ.ne'] at this

omit hδ' in
lemma mul_width_lt {x : ℝ} (hx : |x| < δ) : δ * smoothingWidth (x / δ) < δ :=
  mul_lt_of_lt_one_right hδ
    (smoothingWidth_lt_one (by rwa [abs_div, abs_of_pos hδ, div_lt_one hδ]))

/-- Each point of the smoothed cross is on an axis or in the corner: either the second coordinate
is an integer `k`, with zero derivative, and the first lies in `(k - 1, k)`, or the second lies
strictly between `k` and `k + 1` and the first is within `δ` of `k`, equal to it away from the
corner. -/
theorem cornerY_cases (s : ℝ) : ∃ k : ℤ,
    (cornerY δ s = k ∧ deriv (cornerY δ) s = 0 ∧ (k : ℝ) - 1 < s - k ∧ s - k < k) ∨
      ((k : ℝ) < cornerY δ s ∧ cornerY δ s < k + 1 ∧ |s - cornerY δ s - k| ≤ δ ∧
        (δ ≤ cornerY δ s - k → cornerY δ s - k ≤ 1 - δ → s - cornerY δ s = k)) := by
  obtain ⟨j, hj | hj⟩ := exists_abs_sub_le s
  · obtain ⟨h1, h2⟩ := abs_le.1 hj
    have hY := cornerY_even hδ hδ' j (hj.trans (by norm_num))
    set x := s - 2 * (j : ℝ)
    rcases eq_or_lt_of_le ((neg_le_abs x).trans (abs_le_mul_smoothingWidth hδ x)) with he | he
    · refine ⟨j, .inl ⟨by rw [hY]; linarith, ?_, by linarith,
        by linarith [mul_pos hδ (smoothingWidth_pos (x / δ))]⟩⟩
      refine IsLocalMin.deriv_eq_zero (f := cornerY δ) ?_
      filter_upwards [(show Continuous fun t : ℝ => |t - 2 * (j : ℝ)| by fun_prop).continuousAt
        |>.eventually_lt continuousAt_const (show |x| < 3 / 4 by linarith)] with t ht
      rw [cornerY_even hδ hδ' j ht.le, hY]
      linarith [(neg_le_abs _).trans (abs_le_mul_smoothingWidth hδ (t - 2 * (j : ℝ)))]
    · rcases lt_or_ge |x| δ with hx | hx
      · have hw := mul_width_lt hδ hx
        obtain ⟨x1, x2⟩ := abs_lt.1 hx
        refine ⟨j, .inr ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩, fun h3 _ => ?_⟩⟩ <;> rw [hY] at * <;>
          linarith [(le_abs_self x).trans (abs_le_mul_smoothingWidth hδ x)]
      · rw [mul_smoothingWidth_of_half_le hδ (by linarith)] at hY he
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0] at hY hx
          refine ⟨j, .inr ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩, fun _ _ => ?_⟩⟩ <;> rw [hY] <;> linarith
        · rw [abs_of_nonpos h0] at he
          linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 hj
    have hY := cornerY_odd hδ hδ' j (hj.trans (by norm_num))
    set x := s - (2 * (j : ℝ) + 1)
    rcases eq_or_lt_of_le ((le_abs_self x).trans (abs_le_mul_smoothingWidth hδ x)) with he | he
    · refine ⟨j + 1, .inl ⟨by rw [hY]; push_cast; linarith, ?_, ?_, by push_cast; linarith⟩⟩
      · refine IsLocalMax.deriv_eq_zero (f := cornerY δ) ?_
        filter_upwards [(show Continuous fun t : ℝ => |t - (2 * (j : ℝ) + 1)| by fun_prop
          ).continuousAt.eventually_lt continuousAt_const (show |x| < 3 / 4 by linarith)] with t ht
        rw [cornerY_odd hδ hδ' j ht.le, hY]
        linarith [(le_abs_self _).trans (abs_le_mul_smoothingWidth hδ (t - (2 * (j : ℝ) + 1)))]
      · push_cast
        linarith [mul_pos hδ (smoothingWidth_pos (x / δ))]
    · rcases lt_or_ge |x| δ with hx | hx
      · have hw := mul_width_lt hδ hx
        obtain ⟨x1, x2⟩ := abs_lt.1 hx
        refine ⟨j, .inr ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩, fun _ h4 => ?_⟩⟩ <;> rw [hY] at * <;>
          linarith [(neg_le_abs x).trans (abs_le_mul_smoothingWidth hδ x)]
      · rw [mul_smoothingWidth_of_half_le hδ (by linarith)] at hY he
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0] at he
          linarith
        · rw [abs_of_nonpos h0] at hY hx
          refine ⟨j, .inr ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩, fun _ _ => ?_⟩⟩ <;> rw [hY] <;> linarith

omit hδ hδ'

/-- A height of period one, zero within `c / 2` of the integers and increasing with slope one
further than `3 c / 4` from them. -/
def slabHeight (c t : ℝ) : ℝ :=
  smoothTransition ((Int.fract t - c / 2) / (c / 4)) *
    smoothTransition ((1 - Int.fract t - c / 2) / (c / 4)) * (Int.fract t - 1 / 2)

variable {c : ℝ}

lemma slabHeight_periodic : Function.Periodic (slabHeight c) 1 := fun t => by simp [slabHeight]

lemma abs_slabHeight_le (t : ℝ) : |slabHeight c t| ≤ 1 / 2 := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  have a1 := smoothTransition.nonneg ((Int.fract t - c / 2) / (c / 4))
  have a2 := smoothTransition.le_one ((Int.fract t - c / 2) / (c / 4))
  have b1 := smoothTransition.nonneg ((1 - Int.fract t - c / 2) / (c / 4))
  have b2 := smoothTransition.le_one ((1 - Int.fract t - c / 2) / (c / 4))
  rw [slabHeight, abs_mul, abs_of_nonneg (mul_nonneg a1 b1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ a2 b1 b2)).trans
    (abs_le.2 ⟨by linarith, by linarith⟩)

lemma slabHeight_eq_zero (hc : 0 < c) (hc' : c ≤ 1) {t : ℝ} {k : ℤ} (h : |t - k| ≤ c / 2) :
    slabHeight c t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_or_ge t (k : ℝ) with hk | hk
  · have hf : Int.fract t = t - k + 1 := Int.fract_eq_iff.2
      ⟨by linarith, by linarith, k - 1, by push_cast; ring⟩
    have h0 : smoothTransition ((1 - Int.fract t - c / 2) / (c / 4)) = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by rw [hf]; linarith)
        (by linarith))
    simp [slabHeight, h0]
  · have hf : Int.fract t = t - k := Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by ring⟩
    have h0 : smoothTransition ((Int.fract t - c / 2) / (c / 4)) = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by rw [hf]; linarith)
        (by linarith))
    simp [slabHeight, h0]

lemma slabHeight_eq (hc : 0 < c) {t : ℝ} {k : ℤ} (h1 : k + 3 * c / 4 ≤ t)
    (h2 : t ≤ k + 1 - 3 * c / 4) : slabHeight c t = t - k - 1 / 2 := by
  have hf : Int.fract t = t - k := Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by ring⟩
  rw [slabHeight, hf, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul,
    one_mul] <;> rw [le_div_iff₀ (by linarith)] <;> linarith

lemma contDiff_slabHeight (hc : 0 < c) (hc' : c ≤ 1) : ContDiff ℝ ∞ (slabHeight c) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  set k := ⌊t⌋
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rcases eq_or_lt_of_le h1 with hk | hk
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds t (show 0 < c / 2 by linarith)] with u hu
    rw [Real.ball_eq_Ioo, mem_Ioo] at hu
    exact slabHeight_eq_zero hc hc' (k := k) (abs_le.2 ⟨by linarith, by linarith⟩)
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun u : ℝ =>
      smoothTransition ((u - k - c / 2) / (c / 4)) *
        smoothTransition ((1 - (u - k) - c / 2) / (c / 4)) * (u - k - 1 / 2))
      (((smoothTransition.contDiffAt.comp t (by fun_prop)).mul
        (smoothTransition.contDiffAt.comp t (by fun_prop))).mul (by fun_prop)) ?_
    filter_upwards [Ioo_mem_nhds hk h2] with u hu
    rw [slabHeight, show Int.fract u = u - k from
      Int.fract_eq_iff.2 ⟨by linarith [hu.1], by linarith [hu.2], k, by ring⟩]

end Canon.Skein

end
