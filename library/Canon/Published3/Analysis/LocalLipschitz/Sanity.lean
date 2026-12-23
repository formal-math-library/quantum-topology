/-
Tests for the local Lipschitz constant.
-/
import Canon.Published3.Analysis.LocalLipschitz
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Tests for `Published3.localLipschitz`

* It is at most `c` exactly when `f` is Lipschitz at `x` up to first order with every constant
  larger than `c` (`localLipschitz_le_iff`).
* For a differentiable map it is the norm of the derivative (`localLipschitz_eq_nnnorm`).
* Examples: the absolute value has the slope `1` at `0` (`localLipschitz_abs`), the square root has
  an infinite slope at `0` (`localLipschitz_sqrt`).
* It is at most the Lipschitz constant (`localLipschitz_le`), and `0` at isolated points
  (`localLipschitz_of_isOpen`).
-/

namespace Published3

open Filter Topology
open scoped ENNReal NNReal

/-- Property. The constant is at most `c` when `f` is Lipschitz at `x` up to first order with every
constant larger than `c`. -/
theorem localLipschitz_le_iff {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (x : X) (c : ℝ≥0) :
    localLipschitz f x ≤ c ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ (c + ε) * dist y x := by
  have key : ∀ (r : ℝ≥0) (y : X), y ≠ x →
      (edist (f y) (f x) / edist y x ≤ r ↔ dist (f y) (f x) ≤ r * dist y x) := fun r y hy => by
    rw [ENNReal.div_le_iff (by simpa using hy) (edist_ne_top _ _), edist_nndist, edist_nndist,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    rfl
  rw [localLipschitz, limsup_le_iff]
  constructor
  · intro h ε hε
    have h1 := h ((c + ⟨ε, hε.le⟩ : ℝ≥0) : ℝ≥0∞)
      (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right c hε))
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · exact (key _ y hyx).1 (hy hyx).le
  · intro h b hb
    obtain ⟨r, hcr, hrb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    have h1 : (c : ℝ) < r := ENNReal.coe_lt_coe.1 hcr
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [h (r - c) (sub_pos.2 h1)] with y hy hyx
    rw [add_sub_cancel] at hy
    exact ((key r y hyx).2 hy).trans_lt hrb

/-- Property. A Lipschitz map has a local Lipschitz constant that is not larger. -/
theorem localLipschitz_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y}
    {K : ℝ≥0} (hf : LipschitzWith K f) (x : X) : localLipschitz f x ≤ K := by
  refine limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall fun y => ?_)
  exact ENNReal.div_le_of_le_mul (hf y x)

/-- Value. For a differentiable map it is the norm of the derivative. -/
theorem localLipschitz_eq_nnnorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) : localLipschitz f x = ‖f'‖₊ := by
  refine le_antisymm ((localLipschitz_le_iff f x _).2 fun ε hε => ?_) ?_
  · filter_upwards [hf.isLittleO.def hε] with y hy
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := f'.le_opNorm (y - x)
    have h2 : f y - f x = (f y - f x - f' (y - x)) + f' (y - x) := by abel
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    show _ ≤ (‖f'‖ + ε) * ‖y - x‖
    linarith
  · rcases eq_or_ne (localLipschitz f x) ⊤ with h | h
    · rw [h]
      exact le_top
    lift localLipschitz f x to ℝ≥0 using h with c hc
    rw [ENNReal.coe_le_coe]
    refine NNReal.coe_le_coe.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    refine hf.le_of_lip' (by positivity) ?_
    simpa only [dist_eq_norm] using (localLipschitz_le_iff f x c).1 hc.ge ε hε

/-- Example. The absolute value has the slope `1` at `0`, where it is not differentiable. -/
theorem localLipschitz_abs : localLipschitz (fun t : ℝ => |t|) 0 = 1 := by
  have h : ∀ᶠ t : ℝ in 𝓝[≠] 0, edist |t| |0| / edist t 0 = 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, abs_zero, sub_zero, sub_zero, abs_abs]
    exact ENNReal.div_self (by simpa using ht) ENNReal.ofReal_ne_top
  exact (limsup_congr h).trans (limsup_const 1)

/-- Example. The square root has an infinite slope at `0`. -/
theorem localLipschitz_sqrt : localLipschitz Real.sqrt 0 = ⊤ := by
  by_contra h
  lift localLipschitz Real.sqrt 0 to ℝ≥0 using h with c hc
  have h1 := (localLipschitz_le_iff Real.sqrt 0 c).1 hc.ge 1 one_pos
  have h2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have h3 : Tendsto (fun t : ℝ => (c + 1) * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ((c : ℝ) + 1)).tendsto (0 : ℝ)
  have h4 := ((h2.eventually h1).and (h3.eventually_lt_const one_pos)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ⟨h5, h6⟩, ht : 0 < t⟩ := (h4.and self_mem_nhdsWithin).exists
  rw [Real.sqrt_zero, dist_zero_right, dist_zero_right, Real.sqrt_sq ht.le,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (sq_nonneg t)] at h5
  nlinarith

/-- Property. At an isolated point every map has the constant `0`. -/
theorem localLipschitz_of_isOpen {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) {x : X} (hx : IsOpen {x}) : localLipschitz f x = 0 := by
  rw [localLipschitz, (isOpen_singleton_iff_punctured_nhds x).1 hx, limsup_bot]
  rfl

end Published3
