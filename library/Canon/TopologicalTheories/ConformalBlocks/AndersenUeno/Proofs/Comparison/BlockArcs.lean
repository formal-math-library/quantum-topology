/-
Upright diffeomorphisms of the sphere along an arc of the equator.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockGap

/-!
# Upright diffeomorphisms along an arc of the equator

Read in any two charts centred on the equator an upright diffeomorphism keeps upward at real
numbers.  The image of
an arc between two marks which avoids a third one avoids the gap, when the third lies beside them.

## Main results

* `FarTopology.ConformalBlocks.BlockModel.exists_hasFDerivAt_upright`: upright diffeomorphisms in
  given charts.
* `FarTopology.ConformalBlocks.BlockModel.mem_range_equatorChart_of_marks`: the gap is avoided.
-/

open scoped Manifold ContDiff Topology
open Filter Set BordismB BordismB.MarkedSurface

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.BlockModel

/-- A point of a chart lies on the equator exactly when its coordinate is real. -/
theorem equatorChart_apply_zero_eq_zero_iff (α : ℝ) (z : ℂ) :
    (equatorChart α z).1 0 = 0 ↔ z.im = 0 := by
  show chartVec α z 0 = 0 ↔ _
  rw [chartVec_apply]
  have h : (0 : ℝ) < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
  simp [h.ne']

/-- A real number is the point of the equator at twice its arctangent from the centre. -/
theorem equatorChart_real (α t : ℝ) :
    equatorChart α (t : ℂ) = equatorChart (α + 2 * Real.arctan t) 0 := by
  have key : ∀ β s : ℝ, chartVec β (s : ℂ) = Surface.equatorPoint (β + 2 * Real.arctan s) :=
    fun β s => by
      have h := chartVec_tan β (2 * Real.arctan s) (by
        rw [mul_div_cancel_left₀ _ two_ne_zero]
        exact (Real.cos_arctan_pos s).ne')
      rwa [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan] at h
  refine Subtype.ext ?_
  show chartVec α t = chartVec _ 0
  rw [key, ← Complex.ofReal_zero, key]
  simp

/-- The coordinate of a chart is smooth on the chart. -/
theorem contDiffAt_coord_comp {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier} {β γ : ℝ} {z : ℂ}
    (h : Ψ (equatorChart β z) ∈ range (equatorChart γ)) :
    ContDiffAt ℝ ∞ (fun u => equatorCoord γ (Ψ (equatorChart β u)).1) z := by
  obtain ⟨w, hw⟩ := h
  refine contMDiffAt_iff_contDiffAt.1 ?_
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun p : (ClosedOrientedManifold.sphere 2).carrier => equatorCoord γ p.1)
      (Ψ (equatorChart β z)) := by
    refine ((contDiffAt_equatorCoord ?_).contMDiffAt).comp (g := equatorCoord γ) _
      ((contMDiff_coe_sphere (n := 2) (m := ∞)) _)
    rw [← hw]
    exact inner_chartVec_ne γ w
  exact h1.comp z (f := fun u => Ψ (equatorChart β u))
    ((Ψ.contMDiff.comp (contMDiff_equatorChart β)) z)

/-- The coordinate undoes the chart. -/
theorem equatorChart_coord {γ : ℝ} {p : (ClosedOrientedManifold.sphere 2).carrier}
    (h : p ∈ range (equatorChart γ)) : equatorChart γ (equatorCoord γ p.1) = p := by
  obtain ⟨w, rfl⟩ := h
  show equatorChart γ (equatorCoord γ (chartVec γ w)) = _
  rw [equatorCoord_chartVec]

/-- **An upright diffeomorphism in given charts** keeps real numbers real and upward there. -/
theorem exists_hasFDerivAt_upright {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier} (hΨ : IsUpright Ψ) {β γ t : ℝ}
    (h : Ψ (equatorChart β (t : ℂ)) ∈ range (equatorChart γ)) :
    (∃ (c : ℝ) (D : ℂ →L[ℝ] ℂ), 0 < c ∧ D Complex.I = c • Complex.I ∧
      HasFDerivAt (fun u => equatorCoord γ (Ψ (equatorChart β u)).1) D (t : ℂ)) ∧
    ∀ᶠ s : ℝ in 𝓝 t, (equatorCoord γ (Ψ (equatorChart β (s : ℂ))).1).im = 0 := by
  obtain ⟨β', y, c, g, D, hc, hDI, hy, hg, hr, he⟩ := hΨ.chart β t
  obtain ⟨w, hw⟩ := h
  have he0 : Ψ (equatorChart β (t : ℂ)) = equatorChart β' (g t) := he.eq_of_nhds
  obtain ⟨y', r, T, D', hr0, hD', -, hT, -, hTe⟩ := exists_transition (α := γ) (β := β') (x := y)
    ⟨w, by rw [hw, he0, hy]⟩
  refine ⟨⟨r * c, D'.comp D, mul_pos hr0 hc, ?_, ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hDI, map_smul, hD', smul_smul, mul_comm]
  · refine ((hy.symm ▸ hT).comp (t : ℂ) hg).congr_of_eventuallyEq ?_
    filter_upwards [he, (hy ▸ hg.continuousAt : Tendsto g (𝓝 (t : ℂ)) (𝓝 (y : ℂ))).eventually hTe]
      with u hu hu'
    show _ = T (g u)
    rw [hu, hu']
    exact equatorCoord_chartVec γ (T (g u))
  · have hrange : ∀ᶠ s : ℝ in 𝓝 t, Ψ (equatorChart β (s : ℂ)) ∈ range (equatorChart γ) :=
      ((Ψ.continuous.comp (contMDiff_equatorChart β).continuous).comp
        Complex.continuous_ofReal).continuousAt.preimage_mem_nhds
        ((isOpenEmbedding_equatorChart γ).isOpen_range.mem_nhds ⟨w, hw⟩)
    filter_upwards [hrange, hr, (Complex.continuous_ofReal.tendsto t).eventually he]
      with s h1 h2 h3
    have h4 := (equatorChart_apply_zero_eq_zero_iff β' _).2 h2
    rwa [← h3, ← equatorChart_coord h1, equatorChart_apply_zero_eq_zero_iff] at h4

/-- **An arc between two marks which misses a mark beside them misses the gap**: a path on the
equator from the point of coordinate `X` to that of `Y`, injective, which avoids the point of a
coordinate outside the interval between them stays in the chart. -/
theorem mem_range_equatorChart_of_marks {γ x y X Y Z : ℝ} (hXY : X < Y) (hZ : Z < X ∨ Y < Z)
    {f : ℝ → (ClosedOrientedManifold.sphere 2).carrier} (hf : Continuous f)
    (hinj : InjOn f (Icc x y)) (heq : ∀ t ∈ Icc x y, (f t).1 0 = 0)
    (hX : f x = equatorChart γ (X : ℂ)) (hY : f y = equatorChart γ (Y : ℂ))
    (hZ' : ∀ t ∈ Icc x y, f t ≠ equatorChart γ (Z : ℂ)) :
    ∀ t ∈ Icc x y, f t ∈ range (equatorChart γ) := by
  intro s hs
  by_contra hns
  have hfs : f s = equatorChart (γ - Real.pi) 0 :=
    (eq_centre_or_mem_range γ (f s)).resolve_right hns
  have hsx : x < s := hs.1.lt_of_ne fun e => hns (e ▸ ⟨_, hX.symm⟩)
  have hsy : s < y := hs.2.lt_of_ne fun e => hns (e.symm ▸ ⟨_, hY.symm⟩)
  set r : ℝ → ℝ := fun t => (equatorCoord γ (f t).1).re
  -- off `s` the path is real in the chart
  have hr : ∀ t ∈ Icc x y, t ≠ s → f t = equatorChart γ (r t : ℂ) := fun t ht hts => by
    have hm : f t ∈ range (equatorChart γ) :=
      (eq_centre_or_mem_range γ (f t)).resolve_left fun e => hts (hinj ht hs (e.trans hfs.symm))
    have him := heq t ht
    rw [← equatorChart_coord hm, equatorChart_apply_zero_eq_zero_iff] at him
    conv_lhs => rw [← equatorChart_coord hm]
    exact congrArg _ (Complex.ext (by simp [r]) (by simp [him]))
  have hrX : r x = X := Complex.ofReal_injective (injective_equatorChart γ
    ((hr x ⟨le_rfl, hs.1.trans hs.2⟩ hsx.ne).symm.trans hX))
  have hrY : r y = Y := Complex.ofReal_injective (injective_equatorChart γ
    ((hr y ⟨hs.1.trans hs.2, le_rfl⟩ hsy.ne').symm.trans hY))
  have hrc : ∀ t ∈ Icc x y, t ≠ s → ContinuousAt r t := fun t ht hts => by
    have hm : f t ∈ range (equatorChart γ) := ⟨_, (hr t ht hts).symm⟩
    obtain ⟨w, hw⟩ := hm
    refine Complex.continuous_re.continuousAt.comp ?_
    refine ((contDiffAt_equatorCoord ?_).continuousAt).comp
      (continuous_subtype_val.comp hf).continuousAt
    show inner ℝ (Surface.equatorPoint γ) (f t).1 ≠ -1
    rw [← hw]
    exact inner_chartVec_ne γ w
  -- near `s` the coordinate is large
  set R : ℝ := |X| + |Y| + |Z| + 1
  have hfar : ∀ᶠ t in 𝓝 s, ∀ u : ℝ, f t = equatorChart γ (u : ℂ) → R < |u| := by
    have hK := ((isCompact_closedBall (0 : ℂ) R).image
      (contMDiff_equatorChart γ).continuous).isClosed
    filter_upwards [hf.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (x := f s)
      fun h' => hns (image_subset_range _ _ h'))] with t ht u hu
    by_contra hle
    exact ht ⟨(u : ℂ), by simpa using not_lt.1 hle, hu.symm⟩
  have hval : ∀ {a b v : ℝ}, a ≤ b → Icc a b ⊆ Icc x y → s ∉ Icc a b → v ∈ uIcc (r a) (r b) →
      ∃ t ∈ Icc a b, f t = equatorChart γ (v : ℂ) := fun {a b v} hab hsub hsn hv => by
    have hc : ContinuousOn r (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact fun t ht => (hrc t (hsub ht) fun e => hsn (e ▸ ht)).continuousWithinAt
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hc hv
    rw [uIcc_of_le hab] at ht
    exact ⟨t, ht, hr t (hsub ht) fun e => hsn (e ▸ ht)⟩
  have hR : ∀ v, (v = X ∨ v = Y ∨ v = Z) → -R < v ∧ v < R := fun v hv => by
    have h1 := abs_le.1 (le_refl |X|)
    have h2 := abs_le.1 (le_refl |Y|)
    have h3 := abs_le.1 (le_refl |Z|)
    have := abs_nonneg X
    have := abs_nonneg Y
    have := abs_nonneg Z
    rcases hv with rfl | rfl | rfl <;> constructor <;> simp only [R] <;> linarith
  rcases hZ with hZX | hYZ
  · obtain ⟨t, ht, hts⟩ := ((hfar.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hsx)).exists
    have htx : t ∈ Icc x y := ⟨hts.1.le, hts.2.le.trans hs.2⟩
    have hbig := ht (r t) (hr t htx hts.2.ne)
    have hsub : Icc x t ⊆ Icc x y := Icc_subset_Icc le_rfl htx.2
    have hsn : s ∉ Icc x t := fun h => (not_le.2 hts.2) h.2
    rcases lt_or_ge (r t) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hbig
      obtain ⟨u, hu, hue⟩ := hval hts.1.le hsub hsn (v := Z) (by
        rw [hrX]
        exact Icc_subset_uIcc' ⟨by linarith [(hR Z (.inr (.inr rfl))).1], hZX.le⟩)
      exact hZ' u (hsub hu) hue
    · rw [abs_of_nonneg hnn] at hbig
      obtain ⟨u, hu, hue⟩ := hval hts.1.le hsub hsn (v := Y) (by
        rw [hrX]
        exact Icc_subset_uIcc ⟨hXY.le, by linarith [(hR Y (.inr (.inl rfl))).2]⟩)
      have := hinj (hsub hu) ⟨hs.1.trans hs.2, le_rfl⟩ (hue.trans hY.symm)
      linarith [hu.2, hts.2]
  · obtain ⟨t, ht, hts⟩ := ((hfar.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hsy)).exists
    have htx : t ∈ Icc x y := ⟨hs.1.trans hts.1.le, hts.2.le⟩
    have hbig := ht (r t) (hr t htx hts.1.ne')
    have hsub : Icc t y ⊆ Icc x y := Icc_subset_Icc htx.1 le_rfl
    have hsn : s ∉ Icc t y := fun h => (not_le.2 hts.1) h.1
    rcases lt_or_ge (r t) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hbig
      obtain ⟨u, hu, hue⟩ := hval hts.2.le hsub hsn (v := X) (by
        rw [hrY]
        exact Icc_subset_uIcc ⟨by linarith [(hR X (.inl rfl)).1], hXY.le⟩)
      have := hinj (hsub hu) ⟨le_rfl, hs.1.trans hs.2⟩ (hue.trans hX.symm)
      linarith [hu.1, hts.1]
    · rw [abs_of_nonneg hnn] at hbig
      obtain ⟨u, hu, hue⟩ := hval hts.2.le hsub hsn (v := Z) (by
        rw [hrY]
        exact Icc_subset_uIcc' ⟨hYZ.le, by linarith [(hR Z (.inr (.inr rfl))).2]⟩)
      exact hZ' u (hsub hu) hue

end FarTopology.ConformalBlocks.BlockModel

end
