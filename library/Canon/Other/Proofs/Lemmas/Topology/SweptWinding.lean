import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Canon.Other.Proofs.Lemmas.Topology.WindingJump

/-!
# The swept angle of a loop is its winding

For a continuously differentiable loop of period one the angle swept out as seen from a point off
it is `2π` times the number of times the loop winds around the point.

## Main results

* `Canon.HasLogShift.sweptAngle_eq`.
-/

noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology

namespace Canon

/-- A continuous logarithm of a differentiable map is differentiable. -/
lemma hasDerivAt_of_exp_eq {f θ : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hθ : Continuous θ)
    (he : ∀ t, exp (θ t) = f t) (hf : HasDerivAt f f' s) : HasDerivAt θ (f' / f s) s := by
  have h0 : f s ≠ 0 := he s ▸ exp_ne_zero _
  have hd : HasDerivAt (fun t => θ s + log (f t / f s)) (f' / f s) s := by
    refine (((hf.div_const (f s)).clog_real ?_).const_add (θ s)).congr_deriv ?_
    · rw [div_self h0]; exact one_mem_slitPlane
    · rw [div_self h0, div_one]
  refine hd.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ t in 𝓝 s, |(θ t - θ s).im| < Real.pi := by
    have hc : Tendsto (fun t => |(θ t - θ s).im|) (𝓝 s) (𝓝 0) := by
      have h := (continuous_abs.comp
        (continuous_im.comp (hθ.sub continuous_const))).tendsto (f := fun t => |(θ t - θ s).im|) s
      simpa using h
    exact hc.eventually (eventually_lt_nhds Real.pi_pos)
  filter_upwards [hnear] with t ht
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rw [← he t, ← he s, ← exp_sub, log_exp h1 h2.le, add_sub_cancel]

/-- **The swept angle is `2π` times the winding.** -/
theorem HasLogShift.sweptAngle_eq {g : ℝ → ℂ} {p : ℂ} {k : ℤ}
    (h : HasLogShift (fun t => g t - p) k) (hg : ContDiff ℝ 1 g) :
    sweptAngle g p = 2 * Real.pi * k := by
  obtain ⟨θ, hθ, he, hp⟩ := h
  have hd : ∀ s, HasDerivAt θ (deriv g s / (g s - p)) s := fun s =>
    hasDerivAt_of_exp_eq hθ he (((hg.differentiable one_ne_zero s).hasDerivAt).sub_const p)
  have hne : ∀ s, g s - p ≠ 0 := fun s e => exp_ne_zero _ ((he s).trans e)
  have hI : IntervalIntegrable (fun s => deriv g s / (g s - p)) volume 0 1 :=
    ((hg.continuous_deriv le_rfl).div (hg.continuous.sub continuous_const) hne).intervalIntegrable
      _ _
  have hi := imCLM.intervalIntegral_comp_comm hI
  simp only [imCLM_apply] at hi
  rw [sweptAngle, hi, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hI]
  have h1 := hp 0
  rw [zero_add] at h1
  rw [h1, add_sub_cancel_left]
  simp
  ring

end Canon

end
