import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.Stated.Turnback
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary functions for local moves in the bigon

Two smooth odd ramps that are the identity near zero — one bounded with positive slope, one
constant far out — and the profile of a turnback, with its monotonicity.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Skein

open Real (smoothTransition)

/-- The smooth transition does not decrease. -/
lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  smoothTransition.monotone.deriv_nonneg

/-! ### The width of a turnback -/

lemma deriv_turnWidth_pos {v : ℝ} (h : |v| < 1) : 0 < deriv turnWidth v := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hi : HasDerivAt (fun v : ℝ => (v + 1) / 2) (1 / 2) v :=
    ((hasDerivAt_id' v).add_const 1).div_const 2
  have hc : HasDerivAt (fun v : ℝ => smoothTransition ((v + 1) / 2))
      (deriv smoothTransition ((v + 1) / 2) * (1 / 2)) v :=
    (hasDerivAt_smoothTransition ((v + 1) / 2)).comp_of_eq v hi rfl
  have hd : HasDerivAt turnWidth (deriv smoothTransition ((v + 1) / 2) / 4) v :=
    (((hc.const_mul 2).sub_const 1).div_const 4).congr_deriv (by ring)
  rw [hd.deriv]
  exact div_pos (deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num)

lemma deriv_turnWidth_nonneg (v : ℝ) : 0 ≤ deriv turnWidth v :=
  monotone_turnWidth.deriv_nonneg

namespace Bigon

/-! ### Primitives -/

/-- The primitive that vanishes at zero. -/
def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

lemma hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (primitive f) := by
  have h := fun x => hasDerivAt_primitive hf.continuous x
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (h x).differentiableAt, ?_⟩
  rwa [show deriv (primitive f) = f from funext fun x => (h x).deriv]

lemma primitive_eq_self {f : ℝ → ℝ} {x K : ℝ} (hx : |x| ≤ K) (h : ∀ t, |t| ≤ K → f t = 1) :
    primitive f x = x := by
  rw [primitive, intervalIntegral.integral_congr (g := fun _ => 1), intervalIntegral.integral_const]
  · simp
  · intro t ht
    refine h t ((abs_le.2 ?_).trans hx)
    rcases mem_uIcc.1 ht with ⟨a, b⟩ | ⟨a, b⟩
    exacts [⟨by linarith [abs_nonneg x], b.trans (le_abs_self x)⟩,
      ⟨(neg_abs_le x).trans a, by linarith [abs_nonneg x]⟩]

lemma primitive_neg {f : ℝ → ℝ} (hf : ∀ t, f (-t) = f t) (x : ℝ) :
    primitive f (-x) = -primitive f x := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
  simp only [hf, neg_zero] at this
  rw [primitive, primitive, intervalIntegral.integral_symm, ← this]

/-! ### The ramp that becomes constant -/

/-- The slope of `flatRamp`. -/
def flatWeight (t : ℝ) : ℝ := smoothTransition ((4 - t ^ 2) / 3)

/-- An odd non-decreasing ramp, the identity on `[-1,1]` and constant outside `(-2,2)`. -/
def flatRamp : ℝ → ℝ := primitive flatWeight

/-- The final value of `flatRamp`. -/
def flatTop : ℝ := flatRamp 2

lemma contDiff_flatWeight : ContDiff ℝ ∞ flatWeight :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

lemma contDiff_flatRamp : ContDiff ℝ ∞ flatRamp := contDiff_primitive contDiff_flatWeight

lemma hasDerivAt_flatRamp (x : ℝ) : HasDerivAt flatRamp (flatWeight x) x :=
  hasDerivAt_primitive contDiff_flatWeight.continuous x

lemma deriv_flatRamp (x : ℝ) : deriv flatRamp x = flatWeight x := (hasDerivAt_flatRamp x).deriv

lemma monotone_flatRamp : Monotone flatRamp :=
  monotone_of_deriv_nonneg (contDiff_flatRamp.differentiable (by simp)) fun x => by
    rw [deriv_flatRamp]; exact smoothTransition.nonneg _

lemma flatWeight_eq_zero_iff {t : ℝ} : flatWeight t = 0 ↔ 2 ≤ |t| := by
  rw [flatWeight, smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> nlinarith [sq_abs t, abs_nonneg t]

lemma flatRamp_of_abs_le {x : ℝ} (h : |x| ≤ 1) : flatRamp x = x :=
  primitive_eq_self h fun t ht => smoothTransition.one_of_one_le (by
    have := mul_le_mul ht ht (abs_nonneg t) zero_le_one
    rw [abs_mul_abs_self] at this
    nlinarith)

lemma flatRamp_neg (x : ℝ) : flatRamp (-x) = -flatRamp x :=
  primitive_neg (fun t => by simp [flatWeight]) x

lemma flatRamp_of_two_le {x : ℝ} (h : 2 ≤ x) : flatRamp x = flatTop := by
  have hz : ∫ t in (2 : ℝ)..x, flatWeight t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le h] at ht
    exact flatWeight_eq_zero_iff.2 (by rw [abs_of_pos] <;> linarith [ht.1])
  have hc := contDiff_flatWeight.continuous
  have := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 2) (c := x)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hc.intervalIntegrable _ _)
  simp only [flatTop, flatRamp, primitive]
  linarith

lemma one_le_flatTop : 1 ≤ flatTop := by
  have := monotone_flatRamp (one_le_two : (1 : ℝ) ≤ 2)
  rwa [flatRamp_of_abs_le (by norm_num)] at this

lemma abs_flatRamp_le (x : ℝ) : |flatRamp x| ≤ flatTop := by
  have hu : ∀ y, flatRamp y ≤ flatTop := fun y =>
    (monotone_flatRamp (le_max_left y 2)).trans (flatRamp_of_two_le (le_max_right y 2)).le
  refine abs_le.2 ⟨?_, hu x⟩
  linarith [hu (-x), flatRamp_neg x]

lemma one_le_abs_flatRamp {x : ℝ} (h : 1 ≤ |x|) : 1 ≤ |flatRamp x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    have := monotone_flatRamp h
    rw [flatRamp_of_abs_le (by norm_num)] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_neg hx] at h
    have := monotone_flatRamp h
    rw [flatRamp_of_abs_le (by norm_num), flatRamp_neg] at this
    exact this.trans (neg_le_abs _)

lemma flatRamp_eq_zero {x : ℝ} (h : flatRamp x = 0) : x = 0 := by
  by_contra hx
  rcases le_or_gt |x| 1 with h1 | h1
  · exact hx (by rwa [flatRamp_of_abs_le h1] at h)
  · have := one_le_abs_flatRamp h1.le
    rw [h, abs_zero] at this
    linarith

/-! ### The bounded ramp -/

/-- The slope of `wideRamp`. -/
def wideWeight (t : ℝ) : ℝ :=
  smoothTransition ((25 - t ^ 2) / 16) +
    (1 - smoothTransition ((25 - t ^ 2) / 16)) / (1 + t ^ 2)

/-- An increasing ramp, the identity on `[-3,3]` and bounded by `48`. -/
def wideRamp : ℝ → ℝ := primitive wideWeight

lemma contDiff_wideWeight : ContDiff ℝ ∞ wideWeight := by
  have h : ContDiff ℝ ∞ fun t : ℝ => smoothTransition ((25 - t ^ 2) / 16) :=
    smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 16)
  exact h.add ((contDiff_const.sub h).div (contDiff_const.add (contDiff_id.pow 2))
    fun t => by positivity)

lemma contDiff_wideRamp : ContDiff ℝ ∞ wideRamp := contDiff_primitive contDiff_wideWeight

lemma hasDerivAt_wideRamp (x : ℝ) : HasDerivAt wideRamp (wideWeight x) x :=
  hasDerivAt_primitive contDiff_wideWeight.continuous x

lemma wideWeight_pos (t : ℝ) : 0 < wideWeight t := by
  have h0 := smoothTransition.nonneg ((25 - t ^ 2) / 16)
  have h1 := smoothTransition.le_one ((25 - t ^ 2) / 16)
  have hd : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rcases eq_or_lt_of_le h0 with e | e
  · simp only [wideWeight, ← e, zero_add, sub_zero]; positivity
  · exact add_pos_of_pos_of_nonneg e (div_nonneg (by linarith) hd.le)

lemma strictMono_wideRamp : StrictMono wideRamp :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_wideRamp x).deriv]; exact wideWeight_pos x

lemma wideRamp_of_abs_le {x : ℝ} (h : |x| ≤ 3) : wideRamp x = x :=
  primitive_eq_self h fun t ht => by
    have e : smoothTransition ((25 - t ^ 2) / 16) = 1 := smoothTransition.one_of_one_le (by
      have := mul_le_mul ht ht (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 3)
      rw [abs_mul_abs_self] at this
      nlinarith)
    simp [wideWeight, e]

lemma wideRamp_zero : wideRamp 0 = 0 := wideRamp_of_abs_le (by norm_num)

lemma abs_wideRamp_lt (x : ℝ) : |wideRamp x| < 48 := by
  have hb : ∀ t, wideWeight t ≤ 26 / (1 + t ^ 2) := fun t => by
    have h0 := smoothTransition.nonneg ((25 - t ^ 2) / 16)
    have h1 := smoothTransition.le_one ((25 - t ^ 2) / 16)
    rw [le_div_iff₀ (by positivity), wideWeight, add_mul, div_mul_cancel₀ _ (by positivity)]
    rcases le_or_gt (t ^ 2) 25 with h | h
    · nlinarith
    · rw [smoothTransition.zero_of_nonpos (by linarith)]; linarith
  have hg : ∀ t, HasDerivAt (fun t => 26 * Real.arctan t - wideRamp t)
      (26 / (1 + t ^ 2) - wideWeight t) t := fun t => by
    exact (((Real.hasDerivAt_arctan t).const_mul 26).sub (hasDerivAt_wideRamp t)).congr_deriv
      (by ring)
  have hm : Monotone fun t => 26 * Real.arctan t - wideRamp t :=
    monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt) fun t => by
      rw [(hg t).deriv]; linarith [hb t]
  have hπ := Real.pi_lt_d2
  have := Real.arctan_lt_pi_div_two x
  have := Real.neg_pi_div_two_lt_arctan x
  rw [abs_lt]
  rcases le_total 0 x with hx | hx
  · have := strictMono_wideRamp.monotone hx
    have := hm hx
    simp only [wideRamp_zero, Real.arctan_zero] at *
    constructor <;> linarith
  · have := strictMono_wideRamp.monotone hx
    have := hm hx
    simp only [wideRamp_zero, Real.arctan_zero] at *
    constructor <;> linarith

/-! ### The turnback -/

/-- The part `1 - √(1 - s²) / 2` of the turnback. -/
def turnArc (s : ℝ) : ℝ := 1 - √(1 - s ^ 2) / 2

/-- The blend of `turnArc` into `s² + 1`. -/
def turnBlend (s : ℝ) : ℝ := smoothTransition ((9 / 16 - s ^ 2) * (16 / 5))

/-- How far a turnback has got from the edge: `turnArc` on `[-1/2,1/2]`, and `s² + 1` outside
`[-3/4,3/4]`. -/
def turnX (s : ℝ) : ℝ := s ^ 2 + 1 - turnBlend s * (s ^ 2 + 1 - turnArc s)

lemma contDiff_turnBlend : ContDiff ℝ ∞ turnBlend :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)

lemma turnBlend_of_le {s : ℝ} (h : |s| ≤ 1 / 2) : turnBlend s = 1 :=
  smoothTransition.one_of_one_le (by
    have := mul_le_mul h h (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [abs_mul_abs_self] at this
    nlinarith)

lemma turnBlend_of_ge {s : ℝ} (h : 3 / 4 ≤ |s|) : turnBlend s = 0 :=
  smoothTransition.zero_of_nonpos (by
    have := mul_le_mul h h (by norm_num : (0 : ℝ) ≤ 3 / 4) (abs_nonneg s)
    rw [abs_mul_abs_self] at this
    nlinarith)

lemma turnX_of_le {s : ℝ} (h : |s| ≤ 1 / 2) : turnX s = turnArc s := by
  simp [turnX, turnBlend_of_le h]

lemma turnX_of_ge {s : ℝ} (h : 3 / 4 ≤ |s|) : turnX s = s ^ 2 + 1 := by
  simp [turnX, turnBlend_of_ge h]

lemma turnX_neg (s : ℝ) : turnX (-s) = turnX s := by simp [turnX, turnBlend, turnArc]

lemma turnArc_le_one (s : ℝ) : turnArc s ≤ 1 := by
  rw [turnArc]; linarith [Real.sqrt_nonneg (1 - s ^ 2)]

lemma half_le_turnArc (s : ℝ) : 1 / 2 ≤ turnArc s := by
  have : √(1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  rw [turnArc]; linarith

lemma half_le_turnX (s : ℝ) : 1 / 2 ≤ turnX s := by
  have h0 := smoothTransition.nonneg ((9 / 16 - s ^ 2) * (16 / 5))
  have h1 := smoothTransition.le_one ((9 / 16 - s ^ 2) * (16 / 5))
  have := half_le_turnArc s
  simp only [turnX, turnBlend]
  nlinarith

lemma eventually_turnX_eq {s : ℝ} (h : 3 / 4 < |s|) :
    turnX =ᶠ[𝓝 s] fun s => s ^ 2 + 1 := by
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with t ht
  exact turnX_of_ge (le_of_lt ht)

lemma contDiff_turnX : ContDiff ℝ ∞ turnX := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  have hp : ContDiffAt ℝ ∞ (fun s : ℝ => s ^ 2 + 1) s := by fun_prop
  rcases lt_or_ge (3 / 4) |s| with h | h
  · exact hp.congr_of_eventuallyEq (eventually_turnX_eq h)
  · have hq : 1 - s ^ 2 ≠ 0 := by
      have := mul_le_mul h h (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [abs_mul_abs_self] at this
      nlinarith
    exact hp.sub (contDiff_turnBlend.contDiffAt.mul (hp.sub (contDiffAt_const.sub
      (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hq).div_const 2))))

lemma mul_deriv_turnX_pos {s : ℝ} (hs : s ≠ 0) : 0 < s * deriv turnX s := by
  have hs2 : 0 < s ^ 2 := by positivity
  rcases lt_or_ge (3 / 4) |s| with h | h
  · rw [(eventually_turnX_eq h).deriv_eq]
    have : deriv (fun s : ℝ => s ^ 2 + 1) s = 2 * s := by
      simp
    rw [this]; nlinarith
  · have hq : 0 < 1 - s ^ 2 := by
      have := mul_le_mul h h (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [abs_mul_abs_self] at this
      nlinarith
    have hw := Real.sqrt_pos.2 hq
    have dQ : HasDerivAt turnArc (s / (2 * √(1 - s ^ 2))) s :=
      (((((hasDerivAt_pow 2 s).const_sub 1).sqrt hq.ne').div_const 2).const_sub 1).congr_deriv
        (by field_simp; simp)
    have dL : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const 1
    have dB : HasDerivAt turnBlend
        (deriv smoothTransition ((9 / 16 - s ^ 2) * (16 / 5)) * (-(2 * s) * (16 / 5))) s :=
      (hasDerivAt_smoothTransition _).comp s
        ((((hasDerivAt_pow 2 s).const_sub (9 / 16)).mul_const (16 / 5)).congr_deriv (by simp))
    have d : HasDerivAt turnX _ s := dL.sub (dB.mul (dL.sub dQ))
    rw [d.deriv]
    set D := deriv smoothTransition ((9 / 16 - s ^ 2) * (16 / 5))
    have hD : 0 ≤ D := deriv_smoothTransition_nonneg _
    have hG : 0 ≤ s ^ 2 + 1 - turnArc s := by nlinarith [turnArc_le_one s]
    have h0 : 0 ≤ turnBlend s := smoothTransition.nonneg _
    have h1 : turnBlend s ≤ 1 := smoothTransition.le_one _
    have key : s * (2 * s - (D * (-(2 * s) * (16 / 5)) * (s ^ 2 + 1 - turnArc s) +
        turnBlend s * (2 * s - s / (2 * √(1 - s ^ 2))))) =
        (1 - turnBlend s) * (2 * s ^ 2) + turnBlend s * (s ^ 2 / (2 * √(1 - s ^ 2))) +
          D * (32 / 5 * s ^ 2) * (s ^ 2 + 1 - turnArc s) := by
      field_simp
      ring
    rw [key]
    have e1 : 0 ≤ D * (32 / 5 * s ^ 2) * (s ^ 2 + 1 - turnArc s) := by positivity
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e] at *; nlinarith
    · have : 0 < turnBlend s * (s ^ 2 / (2 * √(1 - s ^ 2))) := by positivity
      nlinarith

lemma strictMonoOn_turnX : StrictMonoOn turnX (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_turnX.continuous.continuousOn fun s hs => by
    rw [interior_Ici] at hs
    exact pos_of_mul_pos_right (mul_deriv_turnX_pos (ne_of_gt hs)) (le_of_lt hs)

lemma strictAntiOn_turnX : StrictAntiOn turnX (Iic 0) := fun a ha b hb hab => by
  rw [← turnX_neg a, ← turnX_neg b]
  exact strictMonoOn_turnX (neg_nonneg.2 (mem_Iic.1 hb)) (neg_nonneg.2 (mem_Iic.1 ha))
    (neg_lt_neg hab)

end Bigon

end Canon.Skein

end
