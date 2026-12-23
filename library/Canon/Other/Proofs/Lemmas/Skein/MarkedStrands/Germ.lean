import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Sequences

/-!
# Germs of regular paths on a marked surface

A regular path is a smooth path on the unit interval with velocity nowhere zero. If a sequence of
points of one regular path lies on another, the velocities at the limit are proportional, and the
factor is the limit of the quotients of the parameters.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A smooth path on the unit interval whose velocity vanishes nowhere. -/
structure IsRegularPath (S : MarkedSurface) (c : ℝ → S.carrier) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1)
  velocity_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true c t ≠ 0

namespace IsRegularPath

variable {c γ : ℝ → S.carrier} {x : S.carrier}

lemma continuousOn (hc : IsRegularPath S c) : ContinuousOn c (Icc 0 1) :=
  hc.contMDiffOn.continuousOn

/-- The derivative of a path in a chart is the velocity moved by the differential of the chart. -/
lemma hasDerivWithinAt_extChartAt (hc : IsRegularPath S c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : c t ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    HasDerivWithinAt (extChartAt (𝓡∂ 2) x ∘ c)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) (c t)
        (curveVelocityWithin S true c t) : EuclideanSpace ℝ (Fin 2)) (Icc 0 1) t :=
  by
  have h : HasFDerivWithinAt (extChartAt (𝓡∂ 2) x ∘ c)
      (_ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (Icc (0 : ℝ) 1) t :=
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hx).hasMFDerivAt.comp_hasMFDerivWithinAt t
      ((hc.contMDiffOn t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
  exact h.hasDerivWithinAt

/-- The derivative of a path in a chart is continuous where the chart is defined. -/
lemma continuousWithinAt_derivWithin (hc : IsRegularPath S c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : c t ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    ContinuousWithinAt (derivWithin (extChartAt (𝓡∂ 2) x ∘ c) (Icc 0 1)) (Icc 0 1) t := by
  have h : ContDiffWithinAt ℝ ∞ (extChartAt (𝓡∂ 2) x ∘ c) (Icc 0 1) t :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' hx).comp_contMDiffWithinAt t (hc.contMDiffOn t ht))
  obtain ⟨u, hu, -, hu'⟩ := h.contDiffOn (m := 1) (by simp) (by simp)
  rw [insert_eq_of_mem ht] at hu
  obtain ⟨V, hV, htV, hVu⟩ := mem_nhdsWithin.1 hu
  have hd : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ∩ V) := (uniqueDiffOn_Icc zero_lt_one).inter hV
  have h1 := ((hu'.mono fun y hy => hVu ⟨hy.2, hy.1⟩).continuousOn_derivWithin hd le_rfl) t
    ⟨ht, htV⟩
  have h2 : ContinuousWithinAt (derivWithin (extChartAt (𝓡∂ 2) x ∘ c) (Icc 0 1))
      (Icc 0 1 ∩ V) t :=
    h1.congr (fun y hy => (derivWithin_inter (hV.mem_nhds hy.2)).symm)
      (derivWithin_inter (hV.mem_nhds htV)).symm
  exact (continuousWithinAt_inter (hV.mem_nhds htV)).1 h2

/-- If points of `γ` at parameters tending to `s` lie on `c` at parameters tending to `t`, the
velocity of `γ` at `s` is that of `c` at `t` times the limit of the quotients of the parameters;
it has any sign that the factors along the sequence have. -/
theorem exists_smul_velocity (hγ : IsRegularPath S γ) (hc : IsRegularPath S c) {σ τ : ℕ → ℝ}
    {s t : ℝ} (hσ : ∀ n, σ n ∈ Icc (0 : ℝ) 1) (hτ : ∀ n, τ n ∈ Icc (0 : ℝ) 1)
    (hσs : ∀ n, σ n ≠ s) (hs : Tendsto σ atTop (𝓝 s)) (ht : Tendsto τ atTop (𝓝 t))
    (he : ∀ n, γ (σ n) = c (τ n)) :
    γ s = c t ∧ ∃ ρ : ℝ, ρ ≠ 0 ∧
      curveVelocityWithin S true γ s = ρ • curveVelocityWithin S true c t ∧
      Tendsto (fun n => (τ n - t) / (σ n - s)) atTop (𝓝 ρ) ∧
      ∀ k : ℝ, (∀ n, ∃ r : ℝ, 0 < k * r ∧ curveVelocityWithin S true γ (σ n) =
        r • curveVelocityWithin S true c (τ n)) → 0 < k * ρ := by
  have hsI : s ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hs (.of_forall hσ)
  have htI : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto ht (.of_forall hτ)
  have hs' : Tendsto σ atTop (𝓝[Icc 0 1] s) := tendsto_nhdsWithin_iff.2 ⟨hs, .of_forall hσ⟩
  have ht' : Tendsto τ atTop (𝓝[Icc 0 1] t) := tendsto_nhdsWithin_iff.2 ⟨ht, .of_forall hτ⟩
  have hxeq : γ s = c t := tendsto_nhds_unique
    ((hγ.continuousOn s hsI).tendsto.comp hs')
    (((hc.continuousOn t htI).tendsto.comp ht').congr fun n => (he n).symm)
  refine ⟨hxeq, ?_⟩
  set x := γ s with hx
  have hxs : γ s ∈ (chartAt (EuclideanHalfSpace 2) x).source := mem_chart_source _ _
  have hxt : c t ∈ (chartAt (EuclideanHalfSpace 2) x).source := hxeq ▸ hxs
  set L := mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x with hL
  have hLi : Function.Injective L :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective
  set G := extChartAt (𝓡∂ 2) x ∘ γ with hG
  set C := extChartAt (𝓡∂ 2) x ∘ c with hC
  set a : EuclideanSpace ℝ (Fin 2) := L (curveVelocityWithin S true γ s) with ha
  set b : EuclideanSpace ℝ (Fin 2) := L (curveVelocityWithin S true c t) with hb
  have hGd : HasDerivWithinAt G a (Icc 0 1) s := hγ.hasDerivWithinAt_extChartAt hsI hxs
  have hCd : HasDerivWithinAt C b (Icc 0 1) t := by
    have := hc.hasDerivWithinAt_extChartAt htI hxt
    rwa [← hxeq] at this
  have hb0 : b ≠ 0 := fun h => hc.velocity_ne_zero t htI (hLi (h.trans (map_zero L).symm))
  have ha0 : a ≠ 0 := fun h => hγ.velocity_ne_zero s hsI (hLi (h.trans (map_zero L).symm))
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := not_forall.1 fun h => hb0 (by ext i; simpa using h i)
  let l : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => u i / b i
  have hl : Continuous l := by fun_prop
  have hlb : l b = 1 := div_self hi
  -- the chord of `c` from `t`, continued by the derivative
  classical
  set D := Function.update (slope C t) t b with hD
  have hDc : Tendsto (fun n => D (τ n)) atTop (𝓝 b) := by
    have h : ContinuousWithinAt D (Icc 0 1) t :=
      continuousWithinAt_update_same.2 (hasDerivWithinAt_iff_tendsto_slope.1 hCd)
    simpa [D, Function.comp_def] using h.tendsto.comp ht'
  have hGs : Tendsto (fun n => slope G s (σ n)) atTop (𝓝 a) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hGd).comp
      (tendsto_nhdsWithin_iff.2 ⟨hs, .of_forall fun n => ⟨hσ n, hσs n⟩⟩)
  have hq : ∀ n, slope G s (σ n) = ((τ n - t) / (σ n - s)) • D (τ n) := fun n => by
    have e : G (σ n) - G s = (τ n - t) • D (τ n) := by
      by_cases h : τ n = t
      · simp only [G, Function.comp_apply, he n, h, ← hxeq, ← hx, sub_self, zero_smul]
      · rw [hD, Function.update_of_ne h, sub_smul_slope]
        simp only [G, C, Function.comp_apply, he n, ← hxeq, ← hx, vsub_eq_sub]
    rw [slope, vsub_eq_sub, e, smul_smul, inv_mul_eq_div]
  have hlq : ∀ n, l (slope G s (σ n)) = (τ n - t) / (σ n - s) * l (D (τ n)) := fun n => by
    simp [l, hq n, mul_div_assoc]
  have hlD : Tendsto (fun n => l (D (τ n))) atTop (𝓝 1) := hlb ▸ (hl.tendsto b).comp hDc
  have hρ : Tendsto (fun n => (τ n - t) / (σ n - s)) atTop (𝓝 (l a)) := by
    have h1 := ((hl.tendsto a).comp hGs).div hlD one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hlD.eventually_ne one_ne_zero] with n hn
    simp only [Pi.div_apply, Function.comp_apply, hlq, mul_div_cancel_right₀ _ hn]
  have hab : a = l a • b := tendsto_nhds_unique hGs
    ((hρ.smul hDc).congr fun n => (hq n).symm)
  have hρ0 : l a ≠ 0 := fun h => ha0 (by rw [hab, h, zero_smul])
  refine ⟨l a, hρ0, hLi (Eq.trans hab (map_smul L (l a) _).symm), hρ, fun k hpos => ?_⟩
  choose r hr hrv using hpos
  have hne : ∀ᶠ n in atTop, γ (σ n) ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    ((hγ.continuousOn s hsI).tendsto.comp hs').eventually
      ((chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds hxs)
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) u :=
    uniqueDiffOn_Icc zero_lt_one
  have hG' : Tendsto (fun n => derivWithin G (Icc 0 1) (σ n)) atTop (𝓝 a) :=
    hGd.derivWithin (hu s hsI) ▸ (hγ.continuousWithinAt_derivWithin hsI hxs).tendsto.comp hs'
  have hC' : Tendsto (fun n => derivWithin C (Icc 0 1) (τ n)) atTop (𝓝 b) :=
    hCd.derivWithin (hu t htI) ▸ (hc.continuousWithinAt_derivWithin htI hxt).tendsto.comp ht'
  have hGl : Tendsto (fun n => l (derivWithin G (Icc 0 1) (σ n))) atTop (𝓝 (l a)) :=
    (hl.tendsto a).comp hG'
  have hCl : Tendsto (fun n => l (derivWithin C (Icc 0 1) (τ n))) atTop (𝓝 1) :=
    by simpa only [hlb, Function.comp_def] using (hl.tendsto b).comp hC'
  have hk : k ≠ 0 := fun h => by simpa [h] using hr 0
  refine lt_of_le_of_ne (ge_of_tendsto (hGl.const_mul k) ?_) (mul_ne_zero hk hρ0).symm
  filter_upwards [hne, hCl.eventually (eventually_gt_nhds zero_lt_one)] with n hn hpos'
  have e : derivWithin G (Icc 0 1) (σ n) = r n • derivWithin C (Icc 0 1) (τ n) := by
    have hn' : c (τ n) ∈ (chartAt (EuclideanHalfSpace 2) x).source := he n ▸ hn
    rw [(hγ.hasDerivWithinAt_extChartAt (hσ n) hn).derivWithin (hu _ (hσ n)),
      (hc.hasDerivWithinAt_extChartAt (hτ n) hn').derivWithin (hu _ (hτ n)), hrv n, he n]
    exact map_smul _ _ _
  have e' : l (derivWithin G (Icc 0 1) (σ n)) = r n * l (derivWithin C (Icc 0 1) (τ n)) := by
    simp [l, e, mul_div_assoc]
  rw [e', ← mul_assoc]
  exact (mul_pos (hr n) hpos').le

end IsRegularPath

end Canon.MarkedSurface
