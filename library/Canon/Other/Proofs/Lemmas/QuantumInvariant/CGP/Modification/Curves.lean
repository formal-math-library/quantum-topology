import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SwellStep
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The curves of a closed diagram with two coupons one over the other

The closed diagram made of a minimum, a coupon with one end below and two above, a coupon with two
ends below and one above and a maximum has a long arc, which is a graph over the height except at
the two turns, and two short arcs between the coupons. Here are these curves: the long arc is
parametrised by an angle, as is the round curve that runs straight past both coupons.

## Main definitions

* `Canon.ModifiedStrand.height`, `Canon.ModifiedStrand.oval`, `Canon.ModifiedStrand.outer`
* `Canon.ModifiedStrand.shortLeft`, `Canon.ModifiedStrand.shortRight`
-/

noncomputable section

open Set Real Filter Canon.SlicedTangle
open scoped Topology ContDiff

namespace Canon.ModifiedStrand

/-- Up from `0` to `1` on `[0, 1]` and down again on `[1, 2]`. -/
def bulge (u : ℝ) : ℝ := swellStep u * swellStep (2 - u)

/-- How far a strand has turned at height `z`. -/
def bend (z : ℝ) : ℝ :=
  swellStep (arcsin (4 * (z - 3)) / π) + swellStep (arcsin (4 * (1 - z)) / π)

/-- How far the left strand is pushed to the left to reach the coupons. -/
def dent (z : ℝ) : ℝ := swellStep (3 * (z - 1)) * swellStep (3 * (3 - z)) / 2

/-- The height at the angle `θ`. -/
def height (θ : ℝ) : ℝ := 2 - 5 / 4 * sin θ

/-- The cosine of the parameter of a turn, as a function of the angle. -/
def turnArg (θ : ℝ) : ℝ := cos θ * √(5 * (5 * |sin θ| - 3) / (1 + |sin θ|))

open Classical in
/-- `0` on the left strand, `1` on the right one, and in between on the turns. -/
def side (θ : ℝ) : ℝ :=
  if 4 / 5 < |sin θ| then smoothTransition ((1 + turnArg θ) / 2)
  else if 0 ≤ cos θ then 1 else 0

/-- The curve that runs straight past the coupons, in the coordinate `x₀`. -/
def oval (θ : ℝ) : ℝ := 1 + side θ * (1 + bulge (height θ - 1))

/-- The long arc, in the coordinate `x₀`. -/
def outer (θ : ℝ) : ℝ := oval θ - dent (height θ) * (1 - side θ)

/-- The left one of the short arcs, as a function of the height. -/
def shortLeft (z : ℝ) : ℝ := 5 / 12 + 7 / 12 * bulge (3 * z - 5)

/-- The right one of the short arcs, as a function of the height. -/
def shortRight (z : ℝ) : ℝ := 7 / 12 + 17 / 12 * bulge (3 * z - 5)

lemma swellStep_nonneg (u : ℝ) : 0 ≤ swellStep u := by
  rcases le_or_gt u 0 with h | h
  · rw [swellStep_of_nonpos h]
  rcases le_or_gt 1 u with h1 | h1
  · rw [swellStep_of_one_le h1]; exact zero_le_one
  · rw [swellStep_of_mem ⟨h.le, h1.le⟩]; exact smoothTransition.nonneg _

lemma swellStep_le_one (u : ℝ) : swellStep u ≤ 1 := by
  linarith [swellStep_nonneg (1 - u), swellStep_one_sub u]

lemma swellStep_monotone : Monotone swellStep := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · rw [swellStep_of_nonpos ha]; exact swellStep_nonneg b
  rcases le_or_gt 1 b with hb | hb
  · rw [swellStep_of_one_le hb]; exact swellStep_le_one a
  rw [swellStep_of_mem ⟨ha.le, by linarith⟩, swellStep_of_mem ⟨by linarith, hb.le⟩]
  refine smoothTransition.monotone ?_
  have : cos (π * b) ≤ cos (π * a) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  linarith

lemma bulge_of_notMem {u : ℝ} (h : u ∉ Ioo (0 : ℝ) 2) : bulge u = 0 := by
  rcases le_or_gt u 0 with h0 | h0
  · rw [bulge, swellStep_of_nonpos h0, zero_mul]
  · rw [bulge, swellStep_of_nonpos (u := 2 - u) (by linarith [le_of_not_gt fun h2 => h ⟨h0, h2⟩]),
      mul_zero]

lemma bulge_of_le_one {u : ℝ} (h : u ≤ 1) : bulge u = swellStep u := by
  rw [bulge, swellStep_of_one_le (u := 2 - u) (by linarith), mul_one]

lemma bulge_of_one_le {u : ℝ} (h : 1 ≤ u) : bulge u = swellStep (2 - u) := by
  rw [bulge, swellStep_of_one_le h, one_mul]

lemma bulge_mem (u : ℝ) : bulge u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (swellStep_nonneg _) (swellStep_nonneg _),
    mul_le_one₀ (swellStep_le_one _) (swellStep_nonneg _) (swellStep_le_one _)⟩

lemma contDiff_bulge : ContDiff ℝ ∞ bulge :=
  contDiff_swellStep.mul (contDiff_swellStep.comp (contDiff_const.sub contDiff_id))

lemma contDiff_dent : ContDiff ℝ ∞ dent :=
  ((contDiff_swellStep.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (contDiff_swellStep.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))).div_const _

lemma dent_mem (z : ℝ) : dent z ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold dent
  have := swellStep_nonneg (3 * (z - 1))
  have := swellStep_nonneg (3 * (3 - z))
  have := mul_le_one₀ (swellStep_le_one (3 * (z - 1))) (swellStep_nonneg _)
    (swellStep_le_one (3 * (3 - z)))
  constructor <;> first | positivity | linarith

lemma dent_of_notMem {z : ℝ} (h : z ∉ Ioo (1 : ℝ) 3) : dent z = 0 := by
  rcases le_or_gt z 1 with h0 | h0
  · rw [dent, swellStep_of_nonpos (u := 3 * (z - 1)) (by linarith), zero_mul, zero_div]
  · rw [dent, swellStep_of_nonpos (u := 3 * (3 - z))
      (by linarith [le_of_not_gt fun h2 => h ⟨h0, h2⟩]), mul_zero, zero_div]

lemma dent_of_mem {z : ℝ} (h : z ∈ Icc (4 / 3 : ℝ) (8 / 3)) : dent z = 1 / 2 := by
  rw [dent, swellStep_of_one_le (u := 3 * (z - 1)) (by linarith [h.1]),
    swellStep_of_one_le (u := 3 * (3 - z)) (by linarith [h.2]), mul_one]

/-! ### The bend -/

lemma continuous_bend : Continuous bend := by
  have h := contDiff_swellStep.continuous
  exact (h.comp ((continuous_arcsin.comp (by fun_prop)).div_const π)).add
    (h.comp ((continuous_arcsin.comp (by fun_prop)).div_const π))

lemma bend_of_mem {z : ℝ} (h : z ∈ Icc (1 : ℝ) 3) : bend z = 0 := by
  rw [bend, swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith [h.2])) pi_pos.le),
    swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith [h.1])) pi_pos.le), add_zero]

lemma bend_nonneg (z : ℝ) : 0 ≤ bend z := add_nonneg (swellStep_nonneg _) (swellStep_nonneg _)

lemma step_arcsin_le_half (y : ℝ) : swellStep (arcsin y / π) ≤ 1 / 2 := by
  refine (swellStep_monotone ((div_le_iff₀ pi_pos).2
    (show arcsin y ≤ 1 / 2 * π by linarith [arcsin_le_pi_div_two y]))).trans_eq ?_
  rw [swellStep_of_mem ⟨by norm_num, by norm_num⟩]
  linarith [swell_one_sub (1 / 2), show swell (1 - 1 / 2) = swell (1 / 2) by norm_num]

lemma step_arcsin_lt_half {y : ℝ} (h : y < 1) : swellStep (arcsin y / π) < 1 / 2 := by
  rcases le_or_gt y 0 with h0 | h0
  · rw [swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (arcsin_nonpos.2 h0) pi_pos.le)]
    norm_num
  have hm : arcsin y / π ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (arcsin_nonneg.2 h0.le) pi_pos.le,
      (div_le_one pi_pos).2 (by linarith [arcsin_le_pi_div_two y, pi_pos])⟩
  rw [swellStep_of_mem hm, swell, mul_div_cancel₀ _ pi_ne_zero, cos_arcsin]
  have hs : 0 < √(1 - y ^ 2) := sqrt_pos.2 (by nlinarith)
  have hs1 : √(1 - y ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith)
  calc smoothTransition ((1 - √(1 - y ^ 2)) / 2) < smoothTransition (1 / 2) :=
        smoothTransition_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
          (by linarith)
    _ = 1 / 2 := by
        have := smoothTransition_one_sub (1 / 2)
        norm_num at this
        linarith

lemma bend_le_half (z : ℝ) : bend z ≤ 1 / 2 := by
  rcases le_or_gt z 3 with h | h
  · rw [bend, swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith)) pi_pos.le), zero_add]
    exact step_arcsin_le_half _
  · rw [bend, swellStep_of_nonpos (u := arcsin (4 * (1 - z)) / π) (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith)) pi_pos.le), add_zero]
    exact step_arcsin_le_half _

lemma bend_lt_half {z : ℝ} (h : z ∈ Ioo (3 / 4 : ℝ) (13 / 4)) : bend z < 1 / 2 := by
  rcases le_or_gt z 3 with h3 | h3
  · rw [bend, swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith)) pi_pos.le), zero_add]
    exact step_arcsin_lt_half (by linarith [h.1])
  · rw [bend, swellStep_of_nonpos (u := arcsin (4 * (1 - z)) / π) (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith)) pi_pos.le), add_zero]
    exact step_arcsin_lt_half (by linarith [h.2])

lemma bend_eq_half {z : ℝ} (h : z ∉ Ioo (3 / 4 : ℝ) (13 / 4)) : bend z = 1 / 2 := by
  have hh : swellStep (π / 2 / π) = 1 / 2 := by
    rw [div_right_comm, div_self pi_ne_zero, swellStep_of_mem ⟨by norm_num, by norm_num⟩]
    linarith [swell_one_sub (1 / 2), show swell (1 - 1 / 2) = swell (1 / 2) by norm_num]
  rcases le_or_gt z (3 / 4) with h0 | h0
  · rw [bend, swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith)) pi_pos.le), zero_add,
      arcsin_of_one_le (show 1 ≤ 4 * (1 - z) by linarith), hh]
  · have h1 : 13 / 4 ≤ z := le_of_not_gt fun h2 => h ⟨h0, h2⟩
    rw [bend, swellStep_of_nonpos (u := arcsin (4 * (1 - z)) / π) (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith)) pi_pos.le), add_zero,
      arcsin_of_one_le (show 1 ≤ 4 * (z - 3) by linarith), hh]

lemma contDiffAt_bend {z : ℝ} (h : z ∈ Ioo (3 / 4 : ℝ) (13 / 4)) : ContDiffAt ℝ ∞ bend z := by
  have key : ∀ k : ℝ → ℝ, ContDiff ℝ ∞ k → k z < 1 →
      ContDiffAt ℝ ∞ (fun w => swellStep (arcsin (k w) / π)) z := fun k hk h1 => by
    rcases lt_or_ge (k z) 0 with h0 | h0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hk.continuous.continuousAt.eventually (eventually_lt_nhds h0)] with w hw
      exact swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (arcsin_nonpos.2 hw.le) pi_pos.le)
    · exact contDiff_swellStep.contDiffAt.comp z
        (((contDiffAt_arcsin (by linarith) h1.ne).comp z hk.contDiffAt).div_const π)
  exact (key (fun w => 4 * (w - 3)) (by fun_prop) (by linarith [h.2])).add
    (key (fun w => 4 * (1 - w)) (by fun_prop) (by linarith [h.1]))

/-! ### The side -/

lemma height_mem (θ : ℝ) : height θ ∈ Icc (3 / 4 : ℝ) (13 / 4) := by
  unfold height
  constructor <;> linarith [neg_one_le_sin θ, sin_le_one θ]

lemma height_mem_Ioo {θ : ℝ} (h : cos θ ≠ 0) : height θ ∈ Ioo (3 / 4 : ℝ) (13 / 4) := by
  have hs : sin θ ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_ne_zero h]
  unfold height
  constructor <;> nlinarith

lemma bend_height (θ : ℝ) : bend (height θ) = swellStep (arcsin (5 * |sin θ| - 4) / π) := by
  rw [bend, height, show 4 * (2 - 5 / 4 * sin θ - 3) = -5 * sin θ - 4 by ring,
    show 4 * (1 - (2 - 5 / 4 * sin θ)) = 5 * sin θ - 4 by ring]
  rcases le_total 0 (sin θ) with h | h
  · rw [abs_of_nonneg h, swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith)) pi_pos.le), zero_add]
  · rw [abs_of_nonpos h, swellStep_of_nonpos (u := arcsin (5 * sin θ - 4) / π)
      (div_nonpos_of_nonpos_of_nonneg (arcsin_nonpos.2 (by linarith)) pi_pos.le), add_zero,
      mul_neg, neg_mul]

lemma side_eq (θ : ℝ) :
    side θ = if 0 ≤ cos θ then 1 - bend (height θ) else bend (height θ) := by
  rw [bend_height, side]
  by_cases hs : 4 / 5 < |sin θ|
  · rw [if_pos hs]
    set s := |sin θ| with hsdef
    have hy0 : 0 ≤ 5 * s - 4 := by linarith
    have hy1 : 5 * s - 4 ≤ 1 := by linarith [abs_sin_le_one θ]
    have hm : arcsin (5 * s - 4) / π ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (arcsin_nonneg.2 hy0) pi_pos.le,
        (div_le_one pi_pos).2 (by linarith [arcsin_le_pi_div_two (5 * s - 4), pi_pos])⟩
    have hsq : turnArg θ ^ 2 = 1 - (5 * s - 4) ^ 2 := by
      rw [turnArg, ← hsdef, mul_pow, sq_sqrt (div_nonneg (by linarith) (by linarith)),
        show cos θ ^ 2 = (1 - s) * (1 + s) by
          rw [hsdef]; nlinarith [sin_sq_add_cos_sq θ, sq_abs (sin θ)]]
      have : (1 : ℝ) + s ≠ 0 := by linarith
      field_simp
      ring
    rw [swellStep_of_mem hm, swell, mul_div_cancel₀ _ pi_ne_zero, cos_arcsin, ← hsq,
      sqrt_sq_eq_abs]
    split_ifs with hc
    · rw [abs_of_nonneg (show 0 ≤ turnArg θ from mul_nonneg hc (sqrt_nonneg _)),
        ← smoothTransition_one_sub]
      ring_nf
    · rw [abs_of_nonpos (show turnArg θ ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc).le (sqrt_nonneg _)), sub_neg_eq_add]
  · rw [if_neg hs, swellStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (arcsin_nonpos.2 (by linarith [not_lt.1 hs])) pi_pos.le), sub_zero]

lemma contDiff_height : ContDiff ℝ ∞ height :=
  contDiff_const.sub (contDiff_const.mul contDiff_sin)

lemma hasDerivAt_height (θ : ℝ) : HasDerivAt height (-(5 / 4) * cos θ) θ := by
  refine (((hasDerivAt_sin θ).const_mul (5 / 4 : ℝ)).const_sub 2).congr_deriv ?_
  ring

lemma contDiffAt_turnRoot {θ : ℝ} (h : 4 / 5 < |sin θ|) :
    ContDiffAt ℝ ∞ (fun t => √(5 * (5 * |sin t| - 3) / (1 + |sin t|))) θ := by
  have hs : ContDiffAt ℝ ∞ (fun t => |sin t|) θ :=
    contDiff_sin.contDiffAt.abs (abs_pos.1 (show 0 < |sin θ| by linarith))
  refine ((contDiffAt_const.mul ((contDiffAt_const.mul hs).sub contDiffAt_const)).div
    (contDiffAt_const.add hs) (by linarith)).sqrt (ne_of_gt ?_)
  exact div_pos (by linarith) (by linarith)

lemma contDiff_side : ContDiff ℝ ∞ side := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  by_cases h : cos θ = 0
  · have hs : 4 / 5 < |sin θ| := by
      have : |sin θ| ^ 2 = 1 := by rw [sq_abs]; nlinarith [sin_sq_add_cos_sq θ]
      nlinarith [abs_nonneg (sin θ)]
    have ht : ContDiffAt ℝ ∞ turnArg θ :=
      contDiff_cos.contDiffAt.mul (contDiffAt_turnRoot hs)
    refine (smoothTransition.contDiff.contDiffAt.comp θ
      (((contDiffAt_const (c := (1 : ℝ))).add ht).div_const 2)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_sin.abs.continuousAt).eventually (eventually_gt_nhds hs)] with t ht
    exact if_pos ht
  · have hb : ContDiffAt ℝ ∞ (fun t => bend (height t)) θ :=
      (contDiffAt_bend (height_mem_Ioo h)).comp θ contDiff_height.contDiffAt
    rcases lt_or_gt_of_ne h with hc | hc
    · refine hb.congr_of_eventuallyEq ?_
      filter_upwards [continuous_cos.continuousAt.eventually (eventually_lt_nhds hc)] with t ht
      rw [side_eq t, if_neg ht.not_ge]
    · refine ((contDiffAt_const (c := (1 : ℝ))).sub hb).congr_of_eventuallyEq ?_
      filter_upwards [continuous_cos.continuousAt.eventually (eventually_gt_nhds hc)] with t ht
      rw [side_eq t, if_pos ht.le]

lemma contDiff_oval : ContDiff ℝ ∞ oval :=
  contDiff_const.add (contDiff_side.mul (contDiff_const.add
    (contDiff_bulge.comp (contDiff_height.sub contDiff_const))))

lemma contDiff_outer : ContDiff ℝ ∞ outer :=
  contDiff_oval.sub ((contDiff_dent.comp contDiff_height).mul (contDiff_const.sub contDiff_side))

lemma side_eq_turn {θ : ℝ} (h : 4 / 5 ≤ |sin θ|) :
    side θ = smoothTransition ((1 + turnArg θ) / 2) := by
  rcases h.lt_or_eq with h' | h'
  · exact if_pos h'
  · have hc : cos θ ≠ 0 := fun e => by
      have : |sin θ| ^ 2 = 1 := by rw [sq_abs]; nlinarith [sin_sq_add_cos_sq θ]
      rw [← h'] at this
      norm_num at this
    have ht : turnArg θ = if 0 ≤ cos θ then 1 else -1 := by
      rw [turnArg, ← h',
        show (5 * (5 * (4 / 5 : ℝ) - 3) / (1 + 4 / 5)) = (5 / 3) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
      have : cos θ ^ 2 = (3 / 5) ^ 2 := by nlinarith [sin_sq_add_cos_sq θ, sq_abs (sin θ)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e <;> rw [e] <;> norm_num
    rw [side, if_neg (not_lt.2 h'.ge), ht]
    split_ifs <;> norm_num

lemma periodic_height : Function.Periodic height (2 * π) := fun θ => by simp [height]

lemma periodic_oval : Function.Periodic oval (2 * π) := fun θ => by
  simp [oval, side, turnArg, height]

lemma rightward {θ : ℝ} (h : 0 < cos θ) :
    oval θ = 2 + bulge (height θ - 1) - bend (height θ) ∧ outer θ = oval θ := by
  rw [outer, oval, side_eq θ, if_pos h.le, sub_sub_cancel]
  by_cases hz : height θ ∈ Icc (1 : ℝ) 3
  · rw [bend_of_mem hz]; constructor <;> ring
  · rw [bulge_of_notMem (u := height θ - 1)
      fun hu => hz ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      dent_of_notMem fun hu => hz (Ioo_subset_Icc_self hu)]
    constructor <;> ring

lemma leftward {θ : ℝ} (h : cos θ < 0) :
    oval θ = 1 + bend (height θ) ∧ outer θ = 1 + bend (height θ) - dent (height θ) := by
  rw [outer, oval, side_eq θ, if_neg h.not_ge]
  by_cases hz : height θ ∈ Icc (1 : ℝ) 3
  · rw [bend_of_mem hz]; constructor <;> ring
  · rw [bulge_of_notMem (u := height θ - 1)
      fun hu => hz ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      dent_of_notMem fun hu => hz (Ioo_subset_Icc_self hu)]
    constructor <;> ring

/-- At the two turns the long arc and the round curve run sideways. -/
lemma deriv_at_turn {θ : ℝ} (h : cos θ = 0) : deriv oval θ ≠ 0 ∧ deriv outer θ ≠ 0 := by
  have hs1 : |sin θ| = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs]
    nlinarith [sin_sq_add_cos_sq θ]
  have hs : 4 / 5 < |sin θ| := by rw [hs1]; norm_num
  have hd : HasDerivAt (fun t => smoothTransition ((1 + turnArg t) / 2))
      (2 * (-sin θ * √5 / 2)) θ := by
    have hr := ((contDiffAt_turnRoot hs).differentiableAt (by simp)).hasDerivAt
    have ht : HasDerivAt turnArg (-sin θ * √5) θ := by
      refine ((hasDerivAt_cos θ).mul hr).congr_deriv ?_
      rw [h, hs1]
      norm_num
    refine HasDerivAt.comp θ (h₂ := smoothTransition) ?_ ((ht.const_add 1).div_const 2)
    rw [turnArg, h, zero_mul, add_zero]
    exact smoothTransition_hasDerivAt_half
  have hev : ∀ᶠ t in 𝓝 θ, bulge (height t - 1) = 0 ∧ dent (height t) = 0 ∧
      4 / 5 < |sin t| := by
    filter_upwards [(continuous_sin.abs.continuousAt).eventually (eventually_gt_nhds hs)] with t ht
    rcases le_total 0 (sin t) with ht' | ht'
    · rw [abs_of_nonneg ht'] at ht
      exact ⟨bulge_of_notMem fun hu => by simp [height] at hu; linarith [hu.1],
        dent_of_notMem fun hu => by simp [height] at hu; linarith [hu.1],
        by rw [abs_of_nonneg ht']; exact ht⟩
    · rw [abs_of_nonpos ht'] at ht
      exact ⟨bulge_of_notMem fun hu => by simp [height] at hu; linarith [hu.2],
        dent_of_notMem fun hu => by simp [height] at hu; linarith [hu.2],
        by rw [abs_of_nonpos ht']; exact ht⟩
  have ho : HasDerivAt oval (2 * (-sin θ * √5 / 2)) θ := by
    refine (hd.const_add 1).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    rw [oval, ht.1, side, if_pos ht.2.2, add_zero, mul_one]
  have hout : HasDerivAt outer (2 * (-sin θ * √5 / 2)) θ := by
    refine ho.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    rw [outer, ht.2.1, zero_mul, sub_zero]
  have hne : 2 * (-sin θ * √5 / 2) ≠ 0 := by
    simp [abs_ne_zero.1 (hs1 ▸ one_ne_zero : |sin θ| ≠ 0)]
  exact ⟨ho.deriv ▸ hne, hout.deriv ▸ hne⟩

lemma shortLeft_lt_shortRight (z : ℝ) : shortLeft z < shortRight z := by
  unfold shortLeft shortRight
  linarith [(bulge_mem (3 * z - 5)).1]

lemma shortLeft_le_one (z : ℝ) : shortLeft z ≤ 1 := by
  unfold shortLeft
  linarith [(bulge_mem (3 * z - 5)).2]

lemma shortRight_le {z : ℝ} : shortRight z ≤ 1 + bulge (z - 1) := by
  unfold shortRight
  by_cases hz : 3 * z - 5 ∈ Ioo (0 : ℝ) 2
  · have h : bulge (3 * z - 5) ≤ bulge (z - 1) := by
      rcases le_total z 2 with h2 | h2
      · rw [bulge_of_le_one (by linarith), bulge_of_le_one (by linarith)]
        exact swellStep_monotone (by linarith)
      · rw [bulge_of_one_le (by linarith), bulge_of_one_le (by linarith)]
        exact swellStep_monotone (by linarith)
    linarith [(bulge_mem (3 * z - 5)).2]
  · rw [bulge_of_notMem hz]
    linarith [(bulge_mem (z - 1)).1]

end Canon.ModifiedStrand

end
