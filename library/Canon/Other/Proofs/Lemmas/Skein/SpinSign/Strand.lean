import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.Basic

/-!
# A short strand is a graph over the axis

A curve in `ℂ × ℝ` that passes near the origin with nearly vertical velocity is, over a short
interval of heights, the graph of a smooth function of the height.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.Skein

/-- A curve in `ℂ × ℝ` passes within `η / 100` of the origin and is nearly vertical for times up
to `h`, long enough to cross all heights up to `η`. -/
structure IsVerticalStrand (h η : ℝ) (c : ℝ → ℂ × ℝ) : Prop where
  /-- The scale is positive. -/
  pos : 0 < η
  /-- The time is long for the scale. -/
  le : 8 * η ≤ h
  /-- The curve is smooth. -/
  contDiffAt : ∀ u ∈ Icc (-h) h, ContDiffAt ℝ ∞ c u
  /-- The height increases at a definite rate. -/
  half_le : ∀ u ∈ Icc (-h) h, 1 / 2 ≤ (deriv c u).2
  /-- The horizontal part moves slowly. -/
  norm_le : ∀ u ∈ Icc (-h) h, ‖(deriv c u).1‖ ≤ 1 / 16
  /-- The curve passes near the origin. -/
  norm_zero : ‖c 0‖ ≤ η / 100

/-- The time at which a strand has a given height. -/
def strandTime (h : ℝ) (c : ℝ → ℂ × ℝ) : ℝ → ℝ := invFunOn (fun u => (c u).2) (Icc (-h) h)

/-- The horizontal position of a strand at a given height. -/
def strandGraph (h : ℝ) (c : ℝ → ℂ × ℝ) (v : ℝ) : ℂ := (c (strandTime h c v)).1

namespace IsVerticalStrand

variable {h η : ℝ} {c : ℝ → ℂ × ℝ}

lemma hasDerivAt_fst (hc : IsVerticalStrand h η c) {u : ℝ} (hu : u ∈ Icc (-h) h) :
    HasDerivAt (fun u => (c u).1) (deriv c u).1 u :=
  ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u
    ((hc.contDiffAt u hu).differentiableAt (by simp)).hasDerivAt)

lemma hasDerivAt_snd (hc : IsVerticalStrand h η c) {u : ℝ} (hu : u ∈ Icc (-h) h) :
    HasDerivAt (fun u => (c u).2) (deriv c u).2 u :=
  ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u
    ((hc.contDiffAt u hu).differentiableAt (by simp)).hasDerivAt)

lemma zero_mem (hc : IsVerticalStrand h η c) : (0 : ℝ) ∈ Icc (-h) h :=
  ⟨by linarith [hc.le, hc.pos], by linarith [hc.le, hc.pos]⟩

lemma mul_sub_le (hc : IsVerticalStrand h η c) {u u' : ℝ} (hu : u ∈ Icc (-h) h)
    (hu' : u' ∈ Icc (-h) h)
    (hle : u ≤ u') : 1 / 2 * (u' - u) ≤ (c u').2 - (c u).2 :=
  (convex_Icc (-h) h).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hc.hasDerivAt_snd hx).continuousAt.continuousWithinAt)
    (fun x hx => (hc.hasDerivAt_snd (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hc.hasDerivAt_snd (interior_subset hx)).deriv]
      exact hc.half_le x (interior_subset hx))
    u hu u' hu' hle

lemma injOn (hc : IsVerticalStrand h η c) : InjOn (fun u => (c u).2) (Icc (-h) h) := by
  intro u hu u' hu' e
  rcases le_total u u' with hle | hle
  · have := hc.mul_sub_le hu hu' hle; simp only at e; linarith
  · have := hc.mul_sub_le hu' hu hle; simp only at e; linarith

lemma abs_le_of_abs_lt (hc : IsVerticalStrand h η c) {u : ℝ} (hu : u ∈ Icc (-h) h)
    (hl : |(c u).2| < η) : |u| ≤ 3 * η := by
  have h0 : |(c 0).2| ≤ η / 100 := by
    rw [← Real.norm_eq_abs]; exact (norm_snd_le (c 0)).trans hc.norm_zero
  rw [abs_le] at h0 ⊢
  rw [abs_lt] at hl
  rcases le_total u 0 with hle | hle
  · have := hc.mul_sub_le hu hc.zero_mem hle; constructor <;> linarith [hc.pos]
  · have := hc.mul_sub_le hc.zero_mem hu hle; constructor <;> linarith [hc.pos]

lemma norm_fst_lt (hc : IsVerticalStrand h η c) {u : ℝ} (hu : u ∈ Icc (-h) h) (hl : |(c u).2| < η) :
    ‖(c u).1‖ < η / 4 := by
  have h1 := (convex_Icc (-h) h).norm_image_sub_le_of_norm_deriv_le
    (f := fun u => (c u).1) (C := 1 / 16) (fun x hx => (hc.hasDerivAt_fst hx).differentiableAt)
    (fun x hx => by rw [(hc.hasDerivAt_fst hx).deriv]; exact hc.norm_le x hx) hc.zero_mem hu
  simp only [sub_zero, Real.norm_eq_abs] at h1
  have h2 := (norm_fst_le (c 0)).trans hc.norm_zero
  have h3 := norm_le_norm_add_norm_sub' (c u).1 (c 0).1
  linarith [hc.abs_le_of_abs_lt hu hl, hc.pos]

lemma exists_time (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    ∃ u ∈ Ioo (-h) h, (c u).2 = v := by
  have hh : 0 ≤ h := by linarith [hc.le, hc.pos]
  have hmem : ∀ x, |x| = h → x ∈ Icc (-h) h := fun x hx => abs_le.1 hx.le
  have h0 : |(c 0).2| ≤ η / 100 := by
    rw [← Real.norm_eq_abs]; exact (norm_snd_le (c 0)).trans hc.norm_zero
  rw [abs_le] at h0
  rw [abs_lt] at hv
  have h1 := hc.mul_sub_le (hmem (-h) (by rw [abs_neg, abs_of_nonneg hh])) hc.zero_mem (by linarith)
  have h2 := hc.mul_sub_le hc.zero_mem (hmem h (abs_of_nonneg hh)) hh
  obtain ⟨u, hu, huv⟩ := intermediate_value_Ioo (by linarith : -h ≤ h)
    (fun x hx => (hc.hasDerivAt_snd hx).continuousAt.continuousWithinAt)
    (show v ∈ Ioo _ _ from ⟨by linarith [hc.le, hc.pos], by linarith [hc.le, hc.pos]⟩)
  exact ⟨u, hu, huv⟩

lemma strandTime_apply (hc : IsVerticalStrand h η c) {u : ℝ} (hu : u ∈ Icc (-h) h) :
    strandTime h c (c u).2 = u :=
  hc.injOn.leftInvOn_invFunOn hu

lemma strandTime_mem (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    strandTime h c v ∈ Ioo (-h) h := by
  obtain ⟨u, hu, rfl⟩ := hc.exists_time hv
  rwa [hc.strandTime_apply (Ioo_subset_Icc_self hu)]

lemma snd_strandTime (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    (c (strandTime h c v)).2 = v := by
  obtain ⟨u, hu, rfl⟩ := hc.exists_time hv
  rw [hc.strandTime_apply (Ioo_subset_Icc_self hu)]

lemma apply_strandTime (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    c (strandTime h c v) = (strandGraph h c v, v) :=
  Prod.ext rfl (hc.snd_strandTime hv)

lemma norm_strandGraph_lt (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    ‖strandGraph h c v‖ < η / 4 :=
  hc.norm_fst_lt (Ioo_subset_Icc_self (hc.strandTime_mem hv)) (by rwa [hc.snd_strandTime hv])

lemma contDiffAt_strandTime (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    ContDiffAt ℝ ∞ (strandTime h c) v := by
  set u := strandTime h c v
  have hu := hc.strandTime_mem hv
  have hu' := Ioo_subset_Icc_self hu
  set l : ℝ → ℝ := fun u => (c u).2
  have hl : ContDiffAt ℝ ∞ l u :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).contDiff.contDiffAt.comp u (hc.contDiffAt u hu')
  have hpos : (deriv c u).2 ≠ 0 := by have := hc.half_le u hu'; linarith
  have hd : HasFDerivAt l
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) u := by
    refine (hc.hasDerivAt_snd hu').hasFDerivAt.congr_fderiv ?_
    ext; simp [u]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hback := hl.to_localInverse hd hn
  have hlu : l u = v := hc.snd_strandTime hv
  rw [hlu] at hback
  refine hback.congr_of_eventuallyEq ?_
  have h0 : hl.localInverse hd hn (l u) = u := hl.localInverse_apply_image hd hn
  rw [hlu] at h0
  have hmem : ∀ᶠ y in 𝓝 v, hl.localInverse hd hn y ∈ Ioo (-h) h :=
    hback.continuousAt.eventually_mem (by rw [h0]; exact isOpen_Ioo.mem_nhds hu)
  have hright : ∀ᶠ y in 𝓝 v, l (hl.localInverse hd hn y) = y := by
    rw [← hlu]; exact (hl.hasStrictFDerivAt' hd hn).eventually_right_inverse
  filter_upwards [hmem, hright] with y hy hy'
  conv_lhs => rw [← hy']
  exact hc.strandTime_apply (Ioo_subset_Icc_self hy)

lemma contDiffAt_strandGraph (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    ContDiffAt ℝ ∞ (strandGraph h c) v :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contDiffAt.comp v
    ((hc.contDiffAt _ (Ioo_subset_Icc_self (hc.strandTime_mem hv))).comp v
      (hc.contDiffAt_strandTime hv))

/-- The slope of the graph is the ratio of the two components of the velocity. -/
lemma hasDerivAt_strandGraph (hc : IsVerticalStrand h η c) {v : ℝ} (hv : |v| < η) :
    HasDerivAt (strandGraph h c)
      ((deriv c (strandTime h c v)).2⁻¹ • (deriv c (strandTime h c v)).1) v := by
  have hu := Ioo_subset_Icc_self (hc.strandTime_mem hv)
  have hne : (deriv c (strandTime h c v)).2 ≠ 0 := by have := hc.half_le _ hu; linarith
  have ht : HasDerivAt (strandTime h c) (deriv c (strandTime h c v)).2⁻¹ v := by
    refine HasDerivAt.of_local_left_inverse (hc.contDiffAt_strandTime hv).continuousAt
      (hc.hasDerivAt_snd hu) hne ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hv] with y hy
      using hc.snd_strandTime hy
  exact (hc.hasDerivAt_fst hu).scomp v ht

end IsVerticalStrand

end Canon.Skein
