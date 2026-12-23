/-
Tests for the extension by reflection.
-/
import Canon.Lemmas.Links2.Analysis.OffRealAxis
import Canon.Published3.Complex.SchwarzReflection
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for `Published3.schwarzExtension`

* Properties: the extension commutes with conjugation; the reflection principle, by which the
  extension of a function that is real on the real axis is holomorphic; it is the only holomorphic
  extension; only the values on the closed upper half-plane are used.
* Examples: the exponential function and the principal branch of the logarithm are the extensions
  of their restrictions to the closed upper half-plane.
* Values: the extension of `z ↦ I * z`, which is not real on the real axis, is `-I * z` below the
  axis and is not continuous.
-/

namespace Published3

namespace SchwarzReflectionSanity

open Complex ComplexConjugate Set
open scoped Topology

variable {f g : ℂ → ℂ} {U : Set ℂ}

/-- The extension commutes with conjugation off the real axis. -/
theorem schwarzExtension_conj {z : ℂ} (hz : z.im ≠ 0) :
    schwarzExtension f (conj z) = conj (schwarzExtension f z) := by
  rcases hz.lt_or_gt with h | h
  · simp [schwarzExtension, h.not_ge, h.le]
  · simp [schwarzExtension, h.le, h.not_ge]

/-- At a real point the extension has the value of the function. -/
theorem schwarzExtension_ofReal (x : ℝ) : schwarzExtension f x = f x := by
  simp [schwarzExtension]

/-- Only the values on the closed upper half-plane are used. -/
theorem schwarzExtension_congr (h : ∀ z : ℂ, 0 ≤ z.im → f z = g z) :
    schwarzExtension f = schwarzExtension g := by
  funext z
  rcases le_or_gt 0 z.im with hz | hz
  · simp [schwarzExtension, hz, h z hz]
  · simp [schwarzExtension, hz.not_ge, h (conj z) (by simpa using hz.le)]

/-- The **reflection principle**.  Let `U` be an open set that is symmetric in the real axis, and
`f` a function that is continuous on the part of `U` in the closed upper half-plane, holomorphic
on the part in the open upper half-plane and real on the part on the real axis.  Then the
extension of `f` by reflection is holomorphic on `U`. -/
theorem differentiableOn_schwarzExtension (hU : IsOpen U) (hconj : ∀ z ∈ U, conj z ∈ U)
    (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im})) (hd : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ U, z.im = 0 → (f z).im = 0) : DifferentiableOn ℂ (schwarzExtension f) U := by
  refine Published2.Links.Analysis.differentiableOn_of_off_real hU ?_ fun z hz h0 => ?_
  · refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · rw [frontier_setOfPred_le_im] at hz
      have h0 : z.im = 0 := hz.2
      rw [conj_eq_iff_im.2 h0, conj_eq_iff_im.2 (hr z hz.1 h0)]
    · rwa [(isClosed_le continuous_const continuous_im).closure_eq]
    · simp only [not_le, closure_setOfPred_im_lt]
      refine continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn ?_)
      exact fun z hz => ⟨hconj z hz.1, by simpa using hz.2⟩
  · have hpos : ∀ w ∈ U, 0 < w.im → DifferentiableAt ℂ f w := fun w hw h =>
      hd.differentiableAt ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hw, h⟩)
    rcases h0.lt_or_gt with h | h
    · have e : schwarzExtension f =ᶠ[𝓝 z] conj ∘ f ∘ conj := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
        exact if_neg (not_le.2 hw)
      rw [e.differentiableAt_iff, differentiableAt_conj_conj_iff]
      exact hpos _ (hconj z hz) (by simpa using h)
    · have e : schwarzExtension f =ᶠ[𝓝 z] f := by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
        exact if_pos hw.le
      rw [e.differentiableAt_iff]
      exact hpos z hz h

/-- The extension by reflection is the only holomorphic extension: a holomorphic function on a
connected symmetric open set `U` that agrees with `f` on the part of `U` in the closed upper
half-plane, where `f` is real on the real axis, is the extension of `f` on `U`. -/
theorem eqOn_schwarzExtension (hU : IsOpen U) (hUc : IsPreconnected U)
    (hconj : ∀ z ∈ U, conj z ∈ U) (hg : DifferentiableOn ℂ g U)
    (hgf : ∀ z ∈ U, 0 ≤ z.im → g z = f z) (hr : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    EqOn g (schwarzExtension f) U := by
  intro z hz
  -- the set has a real point
  obtain ⟨w, hw, hw0⟩ : (0 : ℝ) ∈ im '' U := by
    have hc := (hUc.image im continuous_im.continuousOn).ordConnected
    have h1 : z.im ∈ im '' U := mem_image_of_mem _ hz
    have h2 : -z.im ∈ im '' U := ⟨_, hconj z hz, by simp⟩
    rcases le_total 0 z.im with h | h
    · exact hc.out h2 h1 ⟨by linarith, h⟩
    · exact hc.out h1 h2 ⟨h, by linarith⟩
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, by apply Complex.ext <;> simp [hw0]⟩
  have hg' : DifferentiableOn ℂ (conj ∘ g ∘ conj) U := fun v hv =>
    (differentiableAt_conj_conj_iff.2
      (hg.differentiableAt (hU.mem_nhds (hconj v hv)))).differentiableWithinAt
  have key : EqOn g (conj ∘ g ∘ conj) U := by
    refine (hg.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg'.analyticOnNhd hU) hUc
      hw (Filter.Tendsto.frequently (f := ((↑) : ℝ → ℂ)) (l₁ := 𝓝[≠] x) ?_
        (Filter.Eventually.frequently ?_))
    · exact tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun y hy => by simpa using hy⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hw))] with y hy
      rw [Function.comp_apply, Function.comp_apply, conj_ofReal, hgf y hy (by simp), eq_comm,
        conj_eq_iff_im]
      exact hr y hy (by simp)
  rcases le_or_gt 0 z.im with h | h
  · rw [schwarzExtension, if_pos h, hgf z hz h]
  · rw [schwarzExtension, if_neg h.not_ge, ← hgf _ (hconj z hz) (by simpa using h.le)]
    exact key hz

/-- Example. The exponential function is the extension of its restriction to the closed upper
half-plane. -/
theorem schwarzExtension_exp : schwarzExtension exp = exp := by
  funext z
  rcases le_or_gt 0 z.im with h | h
  · simp [schwarzExtension, h]
  · simp [schwarzExtension, h.not_ge, ← exp_conj]

/-- Example. The principal branch of the logarithm is the extension of its restriction to the
closed upper half-plane. -/
theorem schwarzExtension_log : schwarzExtension log = log := by
  funext z
  rcases le_or_gt 0 z.im with h | h
  · simp [schwarzExtension, h]
  · have hz : z.arg ≠ Real.pi := fun h' => h.ne (arg_eq_pi_iff.1 h').2
    simp [schwarzExtension, h.not_ge, log_conj z hz]

/-- Value. The function `z ↦ I * z` is not real on the real axis; its extension is `-I * z` below
the axis. -/
theorem schwarzExtension_I_mul {z : ℂ} (hz : z.im < 0) :
    schwarzExtension (fun w => I * w) z = -I * z := by
  simp [schwarzExtension, hz.not_ge]

/-- Non-example. For the function `z ↦ I * z`, which is not real on the real axis, the extension is
not continuous at the point `1`. -/
theorem not_continuousAt_schwarzExtension :
    ¬ ContinuousAt (schwarzExtension fun w => I * w) 1 := by
  intro h
  have h1 : Filter.Tendsto (fun t : ℝ => (1 : ℂ) - t * I) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun t : ℝ => (1 : ℂ) - t * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := h.tendsto.comp h1
  have h3 : Filter.Tendsto (fun t : ℝ => -I * ((1 : ℂ) - t * I)) (𝓝[>] 0) (𝓝 (-I)) := by
    have : Continuous fun t : ℝ => -I * ((1 : ℂ) - t * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := tendsto_nhds_unique h2 (h3.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (schwarzExtension_I_mul (by simpa using ht)).symm))
  have h5 : schwarzExtension (fun w => I * w) 1 = I := by simp [schwarzExtension]
  rw [h5] at h4
  have h6 := congrArg im h4
  norm_num at h6

end SchwarzReflectionSanity

end Published3
