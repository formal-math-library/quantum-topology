import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular

/-!
# Arcs of a smoothing that continue a tangle

Just outside the middle of a crossing in a column a tangle runs along an arc of the smoothing.
So the arc, run at a suitable speed, continues the tangle smoothly at both of its ends.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}
  {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {α : StatedTangle F}

/-- The inner times of a component form an open set. -/
lemma Tangle.isOpen_innerTimes (T : Tangle F) (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    IsOpen (T.innerTimes k) := by
  rcases k with i | i
  exacts [isOpen_univ, isOpen_Ioo]

/-- A component is a band at its inner times and lies in the support. -/
lemma Tangle.isBandWithinAt_compPath (T : Tangle F) {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ T.innerTimes k) :
    IsBandWithinAt (T.compPath k) univ t ∧ T.compPath k t ∈ T.support := by
  rcases k with i | i
  · exact ⟨T.isBandWithinAt_loop i t, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)⟩
  · exact ⟨(T.isBandWithinAt_arc i (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2)),
      .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (Ioo_subset_Icc_self ht)⟩)⟩

/-- Just outside the middle of the crossing the tangle runs outwards along an arc of the
smoothing. -/
lemma exists_columnGerm (hψ : IsPlaneChartMap ψ) (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α) {σ ε d b : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) (hd : d ≠ 0)
    {k : Fin α.numLoops ⊕ Fin α.numArcs} (hb : b ∈ α.innerTimes k)
    (hpt : (α.compPath k b).proj =
      column (ψ ∘ planePoint) c r (smoothingPoint σ (ε * (3 / 4))))
    (hout : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ w : ℝ, |w| ≤ 3 / 4 →
      (α.compPath k (b + d * τ)).proj ≠ column (ψ ∘ planePoint) c r (smoothingPoint σ w)) :
    ∃ g : ℝ → ℝ, (∀ᶠ τ in 𝓝 0, ContDiffAt ℝ ∞ g τ) ∧ g 0 = ε * (3 / 4) ∧ 0 < ε * deriv g 0 ∧
      (fun τ => α.compPath k (b + d * τ)) =ᶠ[𝓝 0] fun τ => columnArc ψ c r σ (g τ) := by
  have hr := hK.1
  set e := smoothingPoint σ (ε * (3 / 4)) with he
  set P : ℝ → FramedPoint F := fun τ => α.compPath k (b + d * τ) with hP
  have hlin : Continuous fun τ : ℝ => b + d * τ := by fun_prop
  have hinner : ∀ᶠ τ in 𝓝 (0 : ℝ), b + d * τ ∈ α.innerTimes k :=
    hlin.continuousAt.preimage_mem_nhds
      ((α.isOpen_innerTimes k).mem_nhds (by simpa using hb))
  have hband : ∀ᶠ τ in 𝓝 (0 : ℝ), IsBandWithinAt P univ τ := hinner.mono fun τ hτ =>
    (α.isBandWithinAt_compPath hτ).1.comp_affine hd (mapsTo_univ _ _)
  have hproj : ∀ᶠ τ in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) thickeningModel ∞ (fun u => (P u).proj) τ :=
    hband.mono fun τ hτ =>
      (Bundle.contMDiff_proj _).contMDiffAt.comp τ (contMDiffWithinAt_univ.1 hτ.1)
  have hP0 : (P 0).proj = column (ψ ∘ planePoint) c r e := by simpa [P] using hpt
  set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => invFun ψ (P τ).proj.1 with hq
  have hrange : ∀ᶠ τ in 𝓝 (0 : ℝ), (P τ).proj.1 ∈ range ψ :=
    (Tangle.contMDiffAt_fst_comp hproj.self_of_nhds).continuousAt.preimage_mem_nhds
      (hψ.isOpenEmbedding.isOpen_range.mem_nhds (by rw [hP0]; exact mem_range_self _))
  have hqs : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ q τ := by
    filter_upwards [hproj, hrange] with τ hτ ⟨w, hw⟩
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := invFun ψ) τ
      (hw ▸ contMDiffAt_invFun hψ.smooth hψ.isOpenEmbedding (hψ.bijective w))
      (Tangle.contMDiffAt_fst_comp hτ))
  have hq0 : q 0 = planePoint e := by
    show invFun ψ (P 0).proj.1 = _
    rw [hP0]
    exact leftInverse_invFun hψ.isOpenEmbedding.injective _
  set g : ℝ → ℝ := fun τ => q τ 0 + q τ 1 with hg
  have hgs : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g τ := hqs.mono fun τ hτ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp τ hτ).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp τ hτ)
  have hg0 : g 0 = ε * (3 / 4) := by simp [g, hq0, planePoint, e]; ring
  set p : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun τ => modelPoint (q τ 0) (q τ 1) (((P τ).proj.2 - c) / r) with hp
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i, |p τ i - e i| < 1 / 4 := by
    refine eventually_all.2 fun i => ?_
    have hpi : ContinuousAt (fun τ => p τ i) 0 := by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp
          hqs.self_of_nhds.continuousAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp
          hqs.self_of_nhds.continuousAt
      · exact ((continuous_snd.continuousAt.comp hproj.self_of_nhds.continuousAt).sub
          continuousAt_const).div_const r
    have h0 : p 0 i = e i := by
      have h2 : (P 0).proj.2 = c + r * e 2 := congrArg Prod.snd hP0
      fin_cases i <;> simp [p, hq0, h2, planePoint, e]
    exact (hpi.sub continuousAt_const).abs.eventually_lt_const (by simp [h0])
  have heq : P =ᶠ[𝓝 0] fun τ => columnArc ψ c r σ (g τ) := by
    filter_upwards [hnear, hrange, hinner] with τ hτ hτr hτi
    have hbox : p τ ∈ modelBox := fun i => by
      have he' : |e i| ≤ 3 / 4 := by
        have hc := smoothingPoint_mem_core (w := ε * (3 / 4)) hσ
          (by rcases hε with rfl | rfl <;> norm_num)
        fin_cases i
        exacts [hc.1, hc.2.1, (abs_zero.trans_le (by norm_num) : |(0 : ℝ)| ≤ 3 / 4)]
      linarith [abs_sub_abs_le_abs_sub (p τ i) (e i), hτ i]
    have hcol : (P τ).proj = column (ψ ∘ planePoint) c r (p τ) := by
      refine Prod.ext ?_ ?_
      · show (P τ).proj.1 = ψ (planePoint (p τ))
        rw [show planePoint (p τ) = q τ by ext i; fin_cases i <;> simp [p, planePoint]]
        exact (invFun_eq hτr).symm
      · show (P τ).proj.2 = c + r * p τ 2
        simp only [p, modelPoint_two, mul_div_cancel₀ _ hr.ne']
        ring
    obtain ⟨hmem, hz⟩ := eq_columnPoint_of_agrees hψ hK hα
      (α.isBandWithinAt_compPath hτi).2 hbox hcol
    refine hz.trans ?_
    rw [eq_smoothingPoint_of_near_end hσ hε hmem hτ]
    simp [columnArc, g, p]
  refine ⟨g, hgs, hg0, lt_of_le_of_ne ?_ (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
    fun h0 => ?_).symm, heq⟩
  · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1
      ((hgs.self_of_nhds.differentiableAt (by simp)).hasDerivAt.const_mul ε)).mono_left
      (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [hout, nhdsWithin_le_nhds heq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hgs.self_of_nhds.continuousAt.eventually
        (Metric.ball_mem_nhds (g 0) (show (0 : ℝ) < 1 / 4 by norm_num)))] with τ hτ hτe hτpos hτg
    have hbig : 3 / 4 < |g τ| := lt_of_not_ge fun hle =>
      hτ (g τ) hle (congrArg Bundle.TotalSpace.proj hτe)
    rw [slope_def_field, sub_zero]
    refine div_nonneg ?_ (le_of_lt hτpos)
    rw [Real.dist_eq, hg0, abs_lt] at hτg
    rw [hg0]
    rcases hε with rfl | rfl <;> rcases lt_abs.1 hbig with h' | h' <;>
      linarith [hτg.1, hτg.2]
  · obtain ⟨v, hv, hi⟩ := hband.self_of_nhds.2
    refine hi.ne_zero 0 ?_
    obtain ⟨w, hw, -⟩ := (isBandWithinAt_columnArc (c := c) (r := r) hψ hr.ne' σ (g 0)).2
    have hcomp := (hasMFDerivWithinAt_univ.1 hw).comp (0 : ℝ)
      (hasMFDerivAt_iff_hasFDerivAt.2 (hgs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
    have hv' := (hasMFDerivWithinAt_univ.1 hv).congr_of_eventuallyEq
      (heq.fun_comp Bundle.TotalSpace.proj).symm
    rw [hasMFDerivAt_unique hv' hcomp]
    show w (fderiv ℝ g 0 1) = 0
    rw [fderiv_apply_one_eq_deriv, h0, map_zero]

/-- An arc of the smoothing continues two germs that run outwards along it at its two ends. -/
lemma exists_continuingArc (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) {σ : ℝ} {g₀ g₁ : ℝ → ℝ}
    (hs₀ : ∀ᶠ τ in 𝓝 0, ContDiffAt ℝ ∞ g₀ τ) (hs₁ : ∀ᶠ τ in 𝓝 0, ContDiffAt ℝ ∞ g₁ τ)
    (h₀ : g₀ 0 = -(3 / 4)) (h₁ : g₁ 0 = 3 / 4) (hd₀ : deriv g₀ 0 < 0) (hd₁ : 0 < deriv g₁ 0) :
    ∃ (U : ℝ) (h : ℝ → ℝ), 0 < U ∧
      (∀ t ∈ Icc 0 U, IsBandWithinAt (columnArc ψ c r σ ∘ h) univ t) ∧
      InjOn h (Icc 0 U) ∧ h '' Icc 0 U = Icc (-(3 / 4)) (3 / 4) ∧ h 0 = -(3 / 4) ∧ h U = 3 / 4 ∧
      (fun τ => h (-τ)) =ᶠ[𝓝 0] g₀ ∧ (fun τ => h (U + τ)) =ᶠ[𝓝 0] g₁ := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hdG : HasDerivAt (fun t => g₀ (-t)) (-deriv g₀ 0) 0 := by
    have := (hs₀.self_of_nhds.differentiableAt (by simp)).hasDerivAt.comp_of_eq (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
    simpa [comp_def] using this
  obtain ⟨U, hU, h, hh, hh0, hhU⟩ := exists_increasing_blend (g := fun t => g₀ (-t)) (f := g₁)
    ((hneg.eventually hs₀).mono fun t ht => ht.comp t contDiffAt_id.neg) hs₁
    (by rw [hdG.deriv]; linarith) hd₁ (by simp only [neg_zero, h₀, h₁]; norm_num)
  have hstart : h 0 = -(3 / 4) := by rw [hh0.self_of_nhds]; simpa using h₀
  have hend : h U = 3 / 4 := by
    have := hhU.self_of_nhds
    simp only [add_zero] at this
    rw [this, h₁]
  have hmono : StrictMonoOn h (Icc 0 U) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt)
      fun t ht => (hh t (interior_subset ht)).2
  refine ⟨U, h, hU, fun t ht =>
    (isBandWithinAt_columnArc hψ hr σ (h t)).comp (hh t ht).1 (hh t ht).2.ne', hmono.injOn, ?_,
    hstart, hend, ?_, hhU⟩
  · rw [ContinuousOn.image_Icc_of_monotoneOn hU.le
      (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt) hmono.monotoneOn, hstart, hend]
  · exact (hh0.comp_tendsto hneg).trans (.of_eq (funext fun τ => by simp))

end Canon.Skein

end
