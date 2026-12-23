import Canon.TangleGeneral.Generation.Proofs.Chart
import Canon.TangleGeneral.Generation.Proofs.Classes.Jets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Parameters run through their members nearby

Where some derivative of order at most three of a function does not vanish, the value there is
not taken again nearby.  A parameter of a member of a family of curves runs through all of its
points nearby, and at a point which is not horizontal some parameter moves the height.

## Main results

* `TangleGeneral.Generation.eventually_ne_of_iteratedDeriv`: a nonzero derivative isolates.
* `TangleGeneral.Generation.IsCurveAt.eventually_exists`: a parameter covers its member nearby.
* `TangleGeneral.Generation.exists_isCurveAt_of_not_isHorizontal`: the height moves.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

/-- Where the derivative of a function has no zero on either side, the value is not repeated. -/
theorem eventually_ne_of_deriv {f : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), deriv f t ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ f 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hf.and (eventually_nhdsWithin_iff.1 h))
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht ht0 e ↦ ?_⟩)
  rw [dist_zero_right, Real.norm_eq_abs] at ht
  have hI : ∀ u ∈ uIcc 0 t, dist u 0 < ε := fun u hu ↦ by
    rw [dist_zero_right, Real.norm_eq_abs]
    refine lt_of_le_of_lt ?_ ht
    have := Set.abs_sub_left_of_mem_uIcc hu
    simpa using this
  rcases lt_or_gt_of_ne (ht0 : t ≠ 0) with htn | htp
  · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero htn (continuousOn_of_forall_continuousAt
      fun u hu ↦ (hball (hI u (by rw [uIcc_of_ge htn.le]; exact hu))).1.continuousAt) e
    exact (hball (hI c (by rw [uIcc_of_ge htn.le]; exact Ioo_subset_Icc_self hc))).2 hc.2.ne hc0
  · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero htp (continuousOn_of_forall_continuousAt
      fun u hu ↦ (hball (hI u (by rw [uIcc_of_le htp.le]; exact hu))).1.continuousAt) e.symm
    exact (hball (hI c (by rw [uIcc_of_le htp.le]; exact Ioo_subset_Icc_self hc))).2 hc.1.ne' hc0

/-- A smooth function with a nonvanishing derivative of order at most three at `0` does not repeat
its value nearby. -/
theorem eventually_ne_of_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (h : deriv f 0 ≠ 0 ∨ iteratedDeriv 2 f 0 ≠ 0 ∨ iteratedDeriv 3 f 0 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ f 0 := by
  have hd : ∀ j : ℕ, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv j f) t := fun j ↦
    ((hf.of_le (m := ((j + 1 : ℕ) : WithTop ℕ∞)) (mod_cast le_top)).eventually (by simp)).mono
      fun t ht ↦ by
        have h := (ht.contDiffWithinAt (s := univ)).differentiableWithinAt_iteratedDerivWithin
          (m := j) (by exact_mod_cast Nat.lt_succ_self j) (by simp [uniqueDiffOn_univ])
        rwa [iteratedDerivWithin_univ, differentiableWithinAt_univ] at h
  have hne : ∀ j : ℕ, iteratedDeriv (j + 1) f 0 ≠ 0 →
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), iteratedDeriv j f t ≠ iteratedDeriv j f 0 := fun j hj ↦
    (hd j).self_of_nhds.hasDerivAt.eventually_ne (by rwa [← iteratedDeriv_succ])
  by_cases h1 : deriv f 0 = 0
  · refine eventually_ne_of_deriv (by simpa using hd 0) ?_
    suffices ∀ᶠ t in 𝓝[≠] (0 : ℝ), iteratedDeriv 1 f t ≠ iteratedDeriv 1 f 0 by
      simpa [h1] using this
    by_cases h2 : iteratedDeriv 2 f 0 = 0
    · refine eventually_ne_of_deriv (hd 1) ?_
      have h' := hne 2 ((h.resolve_left (· h1)).resolve_left (· h2))
      rw [h2, iteratedDeriv_succ] at h'
      exact h'
    · exact hne 1 h2
  · simpa using hne 0 (by simpa using h1)

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {σ : PBordSimplex 0 1 (k + 1) kk l}
  {x : Total 0 (k + 1) l} {c : ℝ → Fin (k + 1) → ℝ}

/-- A parameter of the member through a point runs through all of its points nearby. -/
theorem IsCurveAt.eventually_exists (hx : x ∈ σ.M) (hc : IsCurveAt σ.M x c)
    {T : Set ℝ} (hT : T ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ y in 𝓝 x, y ∈ σ.M → y.2.2 = x.2.2 → ∃ t ∈ T, c t = y.2.1 := by
  have hv : ((0 : Fin 0 → ℝ), deriv c 0) ∈ verticalSpace σ.M x := hc.mem_verticalSpace
  set w := deriv c 0
  have hww : w ⬝ᵥ w ≠ 0 := fun h ↦ hc.deriv_ne_zero (dotProduct_self_eq_zero.1 h)
  obtain ⟨δ, ε, g, hg, hgu⟩ := exists_isChart σ hx (u := w) hv hww
  have hδ : 0 < δ := hg.pos.trans_le hg.le
  have hp : ∀ v : Fin (k + 1) → ℝ,
      g.param (v, x.2.2.1) = (w ⬝ᵥ v, x.2.2.1) := fun v ↦ by simp [Graph.param, hgu]
  -- the parameter of the chart along the curve covers a neighbourhood
  have hdot : ContDiffAt ℝ ∞ (fun t ↦ w ⬝ᵥ c t) 0 := by
    simp only [dotProduct]
    exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_pi.1 hc.contDiffAt i)
  have hder : HasDerivAt (fun t ↦ w ⬝ᵥ c t) (w ⬝ᵥ w) 0 := by
    simp only [dotProduct]
    exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.1
      (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt i).const_mul _
  have hmap := (hdot.hasStrictDerivAt' hder (by simp)).map_nhds_eq hww
  rw [hc.apply_zero] at hmap
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ T ∧ g.curve (w ⬝ᵥ c t, x.2.2.1) = c t := by
    have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), dist (c t) x.2.1 < δ := by
      have := Metric.tendsto_nhds.1 hc.contDiffAt.continuousAt δ hδ
      simpa only [hc.apply_zero] using this
    have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), g.param (c t, x.2.2.1) ∈ g.dom := by
      simp only [hp]
      refine (hdot.continuousAt.prodMk continuousAt_const).eventually
        (g.isOpen_dom.mem_nhds ?_)
      change (w ⬝ᵥ c 0, x.2.2.1) ∈ g.dom
      rw [hc.apply_zero, ← hp]
      exact hg.param_mem
    filter_upwards [hT, h₁, h₂, hc.eventually_mem] with t ht hd hdom hM
    refine ⟨ht, ?_⟩
    have := (hg.mem_iff (x.1, c t, x.2.2) hdom hd).1 hM
    rw [← hp]
    exact this.2.symm
  have hA : (fun t ↦ w ⬝ᵥ c t) '' {t | t ∈ T ∧ g.curve (w ⬝ᵥ c t, x.2.2.1) = c t} ∈
      𝓝 (w ⬝ᵥ x.2.1) := hmap ▸ image_mem_map hgood
  have hcont : Continuous fun y : Total 0 (k + 1) l ↦ w ⬝ᵥ y.2.1 := by
    simp only [dotProduct]; fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hA,
    ((continuous_fst.comp continuous_snd).continuousAt (x := x)).preimage_mem_nhds
      (Metric.ball_mem_nhds x.2.1 hδ),
    ((hcont.prodMk (continuous_const (y := x.2.2.1))).continuousAt (x := x)).preimage_mem_nhds
      (g.isOpen_dom.mem_nhds (by rw [← hp]; exact hg.param_mem))] with y hyA hyd hydom hy hs
  obtain ⟨t, ⟨ht, htc⟩, hte⟩ := hyA
  refine ⟨t, ht, ?_⟩
  have hdom : g.param (y.2.1, y.2.2.1) ∈ g.dom := by rw [hs, hp]; exact hydom
  have := (hg.mem_iff y hdom hyd).1 hy
  rw [← htc, show w ⬝ᵥ c t = w ⬝ᵥ y.2.1 from hte, ← hp, ← hs]
  exact this.2.symm

/-- At a point which is not horizontal some parameter has nonvanishing first derivative of the
height. -/
theorem exists_isCurveAt_of_not_isHorizontal (hx : x ∈ σ.M) (h : ¬ IsHorizontal σ.M x) :
    ∃ c, IsCurveAt σ.M x c ∧ deriv (fun t ↦ c t (Fin.last k)) 0 ≠ 0 := by
  obtain ⟨c, hc, -⟩ := exists_isCurveAt_factor σ hx
  refine ⟨c, hc, fun h0 ↦ h fun v hv ↦ ?_⟩
  rw [verticalSpace_eq_span σ hx hc.mem_verticalSpace fun e ↦
    hc.deriv_ne_zero (congrArg Prod.snd e)] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hd := (hasDerivAt_pi.1 (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt
    (Fin.last k)).deriv
  simp [← hd, h0]

end TangleGeneral.Generation
