import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootAtlas
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A framed link near one of its points

Near a point of a component the image of a link is the curve of that component near the parameter.
A function that cuts out the link has a derivative killing exactly the velocity, so it does not
kill the framing, and the direction of the derivative along the framing varies continuously.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : FramedLink I M}

lemma curve_mem_image (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) :
    L.curve i t ∈ L.image :=
  L.proj_band_mem_image i t

lemma band_mem_support (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) :
    L.band i t ∈ L.support :=
  mem_iUnion.2 ⟨i, t, rfl⟩

/-- A point of a link carries one framing vector. -/
lemma eq_band_of_proj_eq {p : TangentBundle I M} (hp : p ∈ L.support) {i : Fin L.numComponents}
    {t : ℝ} (h : p.proj = L.curve i t) : p = L.band i t := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp
  obtain ⟨s, rfl⟩ := hj
  obtain ⟨rfl, k, rfl⟩ := L.isFramedLinkBand.injective j i s t h
  have := (L.isFramedLinkBand.periodic j).int_mul k s
  rw [mul_one] at this
  exact this.symm

/-- Near a parameter a component is injective. -/
lemma eventually_curve_ne (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] t, L.curve i u ≠ L.curve i t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t one_pos)] with u hu hd h
  obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i t u h.symm
  rw [hk, Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, ← Int.cast_abs, ← Int.cast_one,
    Int.cast_lt, Int.abs_lt_one_iff] at hd
  exact hu (by simp [hk, hd])

/-- Near a point of a component the image of the link is the curve near the parameter. -/
theorem map_curve_nhds [T2Space M] (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) :
    map (L.curve i) (𝓝 t) = 𝓝[L.image] (L.curve i t) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨(L.contMDiff_curve i).continuous.continuousAt,
    Eventually.of_forall (curve_mem_image L i)⟩) fun s hs => ?_
  obtain ⟨ε, hε, hs'⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hs)
  let C : Fin L.numComponents → Set M := fun j =>
    L.curve j '' (if j = i then Icc (t - 1 / 2) (t + 1 / 2) \ Metric.ball t ε else Icc 0 1)
  have hC : IsClosed (⋃ j, C j) := isClosed_iUnion_of_finite fun j => by
    refine (IsCompact.image ?_ (L.contMDiff_curve j).continuous).isClosed
    split
    · exact isCompact_Icc.diff Metric.isOpen_ball
    · exact isCompact_Icc
  have hz : L.curve i t ∉ ⋃ j, C j := fun h => by
    obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 h
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i j t u he.symm
    rw [if_pos rfl] at hu
    have hu1 := hu.1.1
    have hu2 := hu.1.2
    have : k = 0 := by
      rw [hk] at hu1 hu2
      have a : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have b : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at a b
      omega
    exact hu.2 (by simpa [hk, this] using hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hz)]
    with y hy hy'
  obtain ⟨j, u, rfl⟩ := FramedLink.mem_image.1 hy
  rcases eq_or_ne j i with rfl | hji
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, u + (m : ℝ) ∈ Icc (t - 1 / 2) (t + 1 / 2) := by
      refine ⟨⌊t + 1 / 2 - u⌋, ?_, ?_⟩
      · linarith [Int.lt_floor_add_one (t + 1 / 2 - u)]
      · linarith [Int.floor_le (t + 1 / 2 - u)]
    have he : L.curve j (u + m) = L.curve j u := by
      simpa using (L.periodic_curve j).int_mul m u
    refine (show L.curve j u ∈ s from ?_)
    rw [← he]
    by_contra hns
    have hmem : u + m ∈ if j = j then Icc (t - 1 / 2) (t + 1 / 2) \ Metric.ball t ε else Icc 0 1 :=
        by
      rw [if_pos rfl]; exact ⟨hm, fun hb => hns (hs' hb)⟩
    exact hy' (mem_iUnion.2 ⟨j, show L.curve j u ∈ C j from ⟨u + m, hmem, he⟩⟩)
  · refine absurd (mem_iUnion.2 ⟨j, show L.curve j u ∈ C j from ⟨Int.fract u, ?_, ?_⟩⟩) hy'
    · rw [if_neg hji]; exact ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    · have := (L.periodic_curve j).sub_int_mul_eq ⌊u⌋ (x := u)
      simpa [Int.self_sub_floor] using! this

/-- Near a point of a component the link punctured there is the punctured curve. -/
theorem map_curve_nhdsWithin_ne [T2Space M] (L : FramedLink I M) (i : Fin L.numComponents)
    (t : ℝ) : map (L.curve i) (𝓝[≠] t) = 𝓝[L.image \ {L.curve i t}] (L.curve i t) := by
  refine le_antisymm ?_ fun s hs => ?_
  · refine tendsto_nhdsWithin_iff.2
      ⟨(L.contMDiff_curve i).continuous.continuousWithinAt, ?_⟩
    filter_upwards [eventually_curve_ne L i t] with u hu
    exact ⟨curve_mem_image L i u, hu⟩
  · rw [mem_map, mem_nhdsWithin_iff_eventually] at hs
    have h := image_mem_map (m := L.curve i) hs
    rw [map_curve_nhds] at h
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [mem_nhdsWithin_iff_eventually.1 h] with y hy hy'
    obtain ⟨u, hu, rfl⟩ := hy hy'.1
    exact hu fun e => hy'.2 (by simp [show u = t from e])

section Slope

variable {c : RootChart M}

/-- The derivative of the function of a chart along the framing varies continuously. -/
theorem IsRootChart.continuousAt_slope_band (hc : IsRootChart L c) {i : Fin L.numComponents}
    {t : ℝ} (ht : L.curve i t ∈ c.domain) :
    ContinuousAt (fun u => c.slope I (L.curve i u) (L.band i u).2) t := by
  have hcont := hc.contMDiffOn.continuousOn_tangentMapWithin le_rfl
    c.domain.isOpen.uniqueMDiffOn
  have hb : ContinuousAt (L.band i) t := (L.isFramedLinkBand.smooth i).continuous.continuousAt
  have hev : ∀ᶠ u in 𝓝 t, L.curve i u ∈ c.domain :=
    (L.contMDiff_curve i).continuous.continuousAt.eventually_mem (c.domain.isOpen.mem_nhds ht)
  have hnhds : Bundle.TotalSpace.proj ⁻¹' (c.domain : Set M) ∈ 𝓝 (L.band i t) :=
    (c.domain.isOpen.preimage
        (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))).mem_nhds
      ht
  have h₁ : ContinuousAt (tangentMapWithin I 𝓘(ℝ, ℂ) c.fn c.domain ∘ L.band i) t :=
    (hcont.continuousAt hnhds).comp hb
  have h₂ : ContinuousAt (fun u => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ))
      (tangentMapWithin I 𝓘(ℝ, ℂ) c.fn c.domain (L.band i u))).2) t :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).continuousAt.comp
      h₁
  refine h₂.congr ?_
  filter_upwards [hev] with u hu
  show mfderivWithin I 𝓘(ℝ, ℂ) c.fn c.domain (L.curve i u) (L.band i u).2 = _
  rw [mfderivWithin_of_isOpen c.domain.isOpen hu]
  rfl

/-- The derivative of the function of a chart kills the velocity of the link. -/
theorem IsRootChart.slope_velocity (hc : IsRootChart L c) {i : Fin L.numComponents}
    {t : ℝ} (ht : L.curve i t ∈ c.domain) :
    c.slope I (L.curve i t) (curveVelocity I (L.curve i) t) = 0 := by
  have hγ := (L.contMDiff_curve i).mdifferentiableAt (x := t) (by simp)
  have hF : MDifferentiableAt I 𝓘(ℝ, ℂ) c.fn (L.curve i t) :=
    ((hc.contMDiffOn _ ht).contMDiffAt (c.domain.isOpen.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hzero : c.fn ∘ L.curve i =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.eventually_mem
      (c.domain.isOpen.mem_nhds ht)] with u hu
    exact (hc.fn_eq_zero_iff _ hu).2 (curve_mem_image L i u)
  have h := mfderiv_comp t hF hγ
  rw [hzero.mfderiv_eq, mfderiv_const] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

variable [FiniteDimensional ℝ E]

/-- On the link the derivative of the function of a chart kills the velocities only. -/
theorem IsRootChart.ker_slope (hE : finrank ℝ E = 3) (hc : IsRootChart L c)
    {i : Fin L.numComponents} {t : ℝ} (ht : L.curve i t ∈ c.domain) :
    (c.slope I (L.curve i t)).toLinearMap.ker =
      (Submodule.span ℝ {(show E from curveVelocity I (L.curve i) t)} : Submodule ℝ E) := by
  set D := (c.slope I (L.curve i t)).toLinearMap
  have hle : Submodule.span ℝ {(show E from curveVelocity I (L.curve i) t)} ≤ D.ker :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_ker.2 (hc.slope_velocity ht))
  have h1 := LinearMap.finrank_range_add_finrank_ker D
  rw [LinearMap.range_eq_top.2 (hc.surjective _ ht (curve_mem_image L i t)), finrank_top,
    Complex.finrank_real_complex, hE] at h1
  have h2 : finrank ℝ (Submodule.span ℝ {(show E from curveVelocity I (L.curve i) t)}) = 1 :=
    finrank_span_singleton (L.curveVelocity_ne_zero i t)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [h2]; omega)).symm

/-- On the link the derivative of the function of a chart does not kill the framing. -/
theorem IsRootChart.slope_band_ne_zero (hE : finrank ℝ E = 3) (hc : IsRootChart L c)
    {i : Fin L.numComponents} {t : ℝ} (ht : L.curve i t ∈ c.domain) :
    c.slope I (L.curve i t) (L.band i t).2 ≠ 0 := fun h => by
  have hmem : (show E from (L.band i t).2) ∈
      Submodule.span ℝ {(show E from curveVelocity I (L.curve i) t)} := by
    rw [← hc.ker_slope hE ht]; exact h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have hli := LinearIndependent.pair_iff.1 (L.isFramedLinkBand.independent i t) a (-1)
  have := hli (by
    rw [neg_one_smul]
    exact add_neg_eq_zero.2 ha)
  simp at this

/-- The square of the choice of a chart is continuous along the link. -/
theorem IsRootChart.continuousWithinAt_root_sq [T2Space M] (hE : finrank ℝ E = 3)
    (hc : IsRootChart L c) {z : M} (hz : z ∈ c.domain) (hzL : z ∈ L.image) :
    ContinuousWithinAt (fun y => c.root y ^ 2) L.image z := by
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hzL
  change Tendsto _ (𝓝[L.image] (L.curve i t)) _
  rw [← map_curve_nhds, tendsto_map'_iff]
  have hev : ∀ᶠ u in 𝓝 t, L.curve i u ∈ c.domain :=
    (L.contMDiff_curve i).continuous.continuousAt.eventually_mem (c.domain.isOpen.mem_nhds hz)
  have h := (continuousAt_direction (hc.slope_band_ne_zero hE hz)).comp
    (f := fun u => c.slope I (L.curve i u) (L.band i u).2) (hc.continuousAt_slope_band hz)
  refine (h.congr ?_ : ContinuousAt (fun u => c.root (L.curve i u) ^ 2) t)
  filter_upwards [hev] with u hu
  exact (hc.root_sq_framing _ (band_mem_support L i u) hu).symm

end Slope

end Canon.Skein
