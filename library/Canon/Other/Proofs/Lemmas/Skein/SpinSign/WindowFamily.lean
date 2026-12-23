import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Replace
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Window
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Windows about the points of a framed link

About each point of a framed link there is a window with the following property: two small
deformations of the link that agree on the points outside the window have the same spin signs.
-/

noncomputable section

open Set Filter Function Module TopologicalSpace Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A nonzero vector of a three-dimensional space is vertical in suitable coordinates `ℂ × ℝ`. -/
lemma exists_frame_apply_eq [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {v : E} (hv : v ≠ 0) :
    ∃ π : E ≃L[ℝ] ℂ × ℝ, π v = (0, 1) := by
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (ℝ ∙ v)
  have h2 : finrank ℝ V = 2 := by
    have := Submodule.finrank_add_eq_of_isCompl hV
    rw [finrank_span_singleton hv, hE] at this
    omega
  let a : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [h2, Complex.finrank_real_complex])
  let e : (ℂ × ℝ) ≃ₗ[ℝ] E := (a.symm.prodCongr (LinearEquiv.toSpanNonzeroSingleton ℝ E v hv)).trans
    (Submodule.prodEquivOfIsCompl V (ℝ ∙ v) hV.symm)
  refine ⟨e.symm.toContinuousLinearEquiv, ?_⟩
  show e.symm v = _
  rw [LinearEquiv.symm_apply_eq]
  simp [e]

variable (I) in
/-- At a parameter a curve of framed points lies in the chart, is nearly vertical in the box
coordinates and has slope near `ξ`. -/
def IsNearlyVertical (z : M) (π : E ≃L[ℝ] ℂ × ℝ) (ξ : ℂ) (g : ℝ → TangentBundle I M) (u : ℝ) :
    Prop :=
  (g u).proj ∈ (extChartAt I z).source ∧ 1 / 2 < (deriv (strandCoord I z π g) u).2 ∧
    ‖(deriv (strandCoord I z π g) u).1‖ < 1 / 16 ∧ 0 < (strandSlope I z π g u / ξ).re

variable {z : M} {π : E ≃L[ℝ] ℂ × ℝ} {ξ : ℂ}

lemma contDiffAt_boxCoord_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → TangentBundle I M} {p : P} (hG : ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ G p)
    (hp : (G p).proj ∈ (extChartAt I z).source) :
    ContDiffAt ℝ ∞ (fun q => boxCoord I z π (G q).proj) p :=
  π.contDiff.contDiffAt.comp p ((contDiffAt_tangentCoord hG hp).fst.sub contDiffAt_const)

/-- Being nearly vertical is an open condition on the parameters of a smooth family. -/
lemma eventually_isNearlyVertical {G : ℝ × ℝ → TangentBundle I M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ G) {p : ℝ × ℝ}
    (hp : IsNearlyVertical I z π ξ (fun u => G (p.1, u)) p.2) :
    ∀ᶠ q in 𝓝 p, IsNearlyVertical I z π ξ (fun u => G (q.1, u)) q.2 := by
  obtain ⟨hsrc, hl, hw, hs⟩ := hp
  set C : ℝ × ℝ → ℂ × ℝ := fun q => boxCoord I z π (G q).proj
  have hC : ContDiffAt ℝ ∞ C p := contDiffAt_boxCoord_comp hG.contMDiffAt hsrc
  have hs' : ∀ᶠ q in 𝓝 p, (G q).proj ∈ (extChartAt I z).source :=
    (contMDiffAt_proj_comp hG.contMDiffAt).continuousAt.eventually_mem
      ((isOpen_extChartAt_source z).mem_nhds hsrc)
  have hD : ∀ q, (G q).proj ∈ (extChartAt I z).source →
      deriv (strandCoord I z π fun u => G (q.1, u)) q.2 = fderiv ℝ C q (0, 1) := fun q hq =>
    (((contDiffAt_boxCoord_comp (π := π) hG.contMDiffAt hq).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt (f := fun u => (q.1, u)) q.2
        (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))).deriv
  have hd : ContinuousAt (fun q => deriv (strandCoord I z π fun u => G (q.1, u)) q.2) p :=
    ((hC.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt.congr
      (hs'.mono fun q hq => (hD q hq).symm)
  have ht : ContinuousAt (fun q => π (tangentCoord I z (G q)).2) p :=
    π.continuous.continuousAt.comp (contDiffAt_tangentCoord hG.contMDiffAt hsrc).snd.continuousAt
  have hslope : ContinuousAt (fun q => strandSlope I z π (fun u => G (q.1, u)) q.2 / ξ) p :=
    (ht.fst.sub (ht.snd.smul ((hd.snd.inv₀ (by linarith)).smul hd.fst))).div_const ξ
  filter_upwards [hs', hd.snd.eventually (isOpen_Ioi.mem_nhds hl),
    hd.fst.norm.eventually (isOpen_Iio.mem_nhds hw),
    (Complex.continuous_re.continuousAt.comp hslope).eventually (isOpen_Ioi.mem_nhds hs)]
    with q h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

/-- About a point of a framed link there is a window such that two small deformations of the link
that agree on the points outside the window have the same spin signs. -/
theorem exists_spinSigns_window [T2Space M] (hE : finrank ℝ E = 3) (L : FramedLink I M)
    (i₀ : Fin L.numComponents) (t₀ : ℝ) :
    ∃ W ∈ 𝓝 (L.curve i₀ t₀), ∀ G G' : Fin L.numComponents → ℝ × ℝ → TangentBundle I M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G i)) →
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G' i)) →
      (∀ i θ, Periodic (fun t => G i (θ, t)) 1) → (∀ i θ, Periodic (fun t => G' i (θ, t)) 1) →
      (∀ i t, G i (0, t) = L.band i t) → (∀ i t, G' i (0, t) = L.band i t) →
      (∀ i θ t, L.curve i t ∉ W → G i (θ, t) = G' i (θ, t)) →
      ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ K K' : FramedLink I M,
        K.support = ⋃ i, range (fun t => G i (θ, t)) →
        K'.support = ⋃ i, range (fun t => G' i (θ, t)) → spinSigns K = spinSigns K' := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set z := L.curve i₀ t₀ with hz_def
  have hzs : z ∈ (extChartAt I z).source := mem_extChartAt_source z
  set v : E := mfderiv I 𝓘(ℝ, E) (extChartAt I z) z (curveVelocity I (L.curve i₀) t₀)
  set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I z) z (L.band i₀ t₀).2
  have hind : LinearIndependent ℝ ![v, w] :=
    (linearIndependent_extChartAt_pair_iff hzs _ _).2 (L.isFramedLinkBand.independent i₀ t₀)
  have hv : v ≠ 0 := hind.ne_zero 0
  obtain ⟨π, hπ⟩ := exists_frame_apply_eq hE hv
  set ξ : ℂ := (π w).1
  have hξ : ξ ≠ 0 := fun h => by
    have hw : w = (π w).2 • v := π.injective (by
      rw [map_smul, hπ]; exact Prod.ext (by simpa [ξ] using h) (by simp))
    have := (LinearIndependent.pair_iff.1 hind (π w).2 (-1)
      (by rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]; exact hw.symm)).2
    norm_num at this
  -- the link itself near the point
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun q : ℝ × ℝ => L.band i₀ (t₀ + q.2) :=
    (L.isFramedLinkBand.smooth i₀).comp (contMDiff_iff_contDiff.2 (by fun_prop))
  have hbase : IsNearlyVertical I z π ξ (fun u => L.band i₀ (t₀ + u)) 0 := by
    have hd : deriv (strandCoord I z π fun u => L.band i₀ (t₀ + u)) 0 = (0, 1) := by
      have hγ := (L.contMDiff_curve i₀).mdifferentiableAt (x := t₀) (by simp)
      have hφ : DifferentiableAt ℝ (extChartAt I z ∘ L.curve i₀) t₀ :=
        (contDiffAt_tangentCoord (L.isFramedLinkBand.smooth i₀).contMDiffAt
          hzs).fst.differentiableAt (by simp)
      have h1 : HasDerivAt (fun u : ℝ => (extChartAt I z ∘ L.curve i₀) (t₀ + u))
          (deriv (extChartAt I z ∘ L.curve i₀) t₀) 0 :=
        HasDerivAt.comp_const_add t₀ 0 (by rw [add_zero]; exact hφ.hasDerivAt)
      rw [← mfderiv_extChartAt_curveVelocity hγ hzs] at h1
      rw [← hπ]
      exact (π.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        (h1.sub_const (extChartAt I z z))).deriv
    refine ⟨show (L.band i₀ (t₀ + 0)).proj ∈ _ by rw [add_zero]; exact hzs, ?_, ?_, ?_⟩
    · rw [hd]; norm_num
    · rw [hd]; norm_num
    · have hs : strandSlope I z π (fun u => L.band i₀ (t₀ + u)) 0 = ξ := by
        rw [strandSlope, hd, add_zero]
        simp [tangentCoord, ξ, w]
        rfl
      rw [hs, div_self hξ]; simp
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.1
    ((continuous_const.prodMk continuous_id).tendsto' (0 : ℝ) ((0 : ℝ), (0 : ℝ)) rfl |>.eventually
      (eventually_isNearlyVertical (p := ((0 : ℝ), (0 : ℝ))) hb hbase))
  set h := r / 2
  have hh : 0 < h := half_pos hr
  have hgood' : ∀ u ∈ Icc (-h) h, IsNearlyVertical I z π ξ (fun u => L.band i₀ (t₀ + u)) u :=
    fun u hu => hgood (by
      rw [Real.dist_eq, sub_zero]; exact (abs_le.2 hu).trans_lt (half_lt_self hr))
  -- the rest of the link
  let C : Fin L.numComponents → Set ℝ := fun j =>
    if j = i₀ then Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ ball t₀ h else Icc 0 1
  have hC : ∀ j, IsCompact (C j) := fun j => by
    simp only [C]; split
    · exact isCompact_Icc.diff isOpen_ball
    · exact isCompact_Icc
  have hzC : z ∉ ⋃ j, L.curve j '' C j := fun hm => by
    obtain ⟨j, t, ht, he⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i₀ j t₀ t he.symm
    simp only [C, if_pos rfl] at ht
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    have : k = 0 := by
      rw [hk] at h1 h2
      have a : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have b : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at a b
      omega
    exact h3 (by simpa [hk, this] using hh)
  have hO : IsOpen (⋃ j, L.curve j '' C j)ᶜ := (isClosed_iUnion_of_finite fun j =>
    ((hC j).image (L.contMDiff_curve j).continuous).isClosed).isOpen_compl
  have ht0 : Tendsto (fun p : ℂ × ℝ => π.symm p + extChartAt I z z) (𝓝 0)
      (𝓝 (extChartAt I z z)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((ht0.eventually (eventually_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin z))).and
      (((continuousAt_extChartAt_symm z).tendsto.comp ht0).eventually
        (hO.mem_nhds (by rw [(extChartAt I z).left_inv hzs]; exact hzC))))
  set η := min (h / 8) (ε / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hbox : IsBoxSize I z π η := fun p hp hr =>
    (hball (by rw [dist_zero_right]; linarith)).1 hr
  have hCbox : ∀ j, ∀ t ∈ C j, L.curve j t ∉ boxSet I z π η := fun j t ht hx => by
    have h2 := (hball (y := boxCoord I z π (L.curve j t))
      (by rw [dist_zero_right]; linarith [((mem_boxSet_iff I z π).1 hx).2])).2
    exact h2 (mem_iUnion.2 ⟨j, t, ht, (boxPoint_boxCoord I z π hx.1).symm⟩)
  have hW : boxBall I z π (η / 4) ∈ 𝓝 z :=
    (isOpen_boxBall I z π _).mem_nhds (mem_boxBall_self I z π (by linarith))
  refine ⟨boxBall I z π (η / 4), hW, fun G G' hG hG' hper hper' h0 h0' hGG' => ?_⟩
  have hsmall : IsClosed (boxSet I z π (η / 4)) := isClosed_boxSet hbox (by linarith)
  -- what holds for all small parameters
  have key : ∀ G : Fin L.numComponents → ℝ × ℝ → TangentBundle I M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G i)) → (∀ i θ, Periodic (fun t => G i (θ, t)) 1) →
      (∀ i t, G i (0, t) = L.band i t) → ∀ᶠ θ in 𝓝 (0 : ℝ),
        (∀ K : FramedLink I M, K.support = ⋃ i, range (fun t => G i (θ, t)) →
          IsSide I z π h η ξ K fun u => G i₀ (θ, t₀ + u)) ∧
        ∀ j t, L.curve j t ∈ boxSet I z π (η / 4) → (G j (θ, t)).proj ∈ boxBall I z π (η / 2) := by
    intro G hG hper h0
    have hc : ∀ j, Continuous fun q => (G j q).proj := fun j =>
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp (hG j).continuous
    have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun q : ℝ × ℝ => G i₀ (q.1, t₀ + q.2) :=
      (hG i₀).comp (contMDiff_iff_contDiff.2 (by fun_prop))
    have hvert : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (-h) h,
        IsNearlyVertical I z π ξ (fun u => G i₀ (θ, t₀ + u)) u :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
        eventually_isNearlyVertical (p := ((0 : ℝ), u)) hg (by simpa only [h0] using hgood' u hu)
    have hzero : ∀ᶠ θ in 𝓝 (0 : ℝ),
        ‖strandCoord I z π (fun u => G i₀ (θ, t₀ + u)) 0‖ ≤ η / 100 := by
      have hz0 : (G i₀ ((0 : ℝ), t₀ + 0)).proj = z := by rw [h0, add_zero]; rfl
      have hcc := (contDiffAt_boxCoord_comp (z := z) (π := π) (p := ((0 : ℝ), (0 : ℝ)))
        hg.contMDiffAt (by rw [hz0]; exact hzs)).continuousAt.comp_of_eq
        (f := fun θ : ℝ => (θ, (0 : ℝ))) (x := (0 : ℝ)) (by fun_prop) rfl
      refine (hcc.norm.eventually (isOpen_Iio.mem_nhds (?_ : _ < η / 100))).mono fun θ hθ =>
        (mem_Iio.1 hθ).le
      simp only [Function.comp_apply]
      rw [hz0, boxCoord_self, norm_zero]
      linarith
    have hfar : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ j, ∀ t ∈ C j, (G j (θ, t)).proj ∉ boxSet I z π η :=
      eventually_all.2 fun j => (hC j).eventually_forall_of_forall_eventually fun t ht =>
        (hc j).continuousAt.eventually_mem ((isClosed_boxSet hbox le_rfl).isOpen_compl.mem_nhds
          (by simp only [h0, mem_compl_iff]; exact hCbox j t ht))
    have hstay : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ j, ∀ t ∈ Icc (0 : ℝ) 1 ∩ L.curve j ⁻¹' boxSet I z π (η / 4),
        (G j (θ, t)).proj ∈ boxBall I z π (η / 2) :=
      eventually_all.2 fun j => (isCompact_Icc.inter_right
        (hsmall.preimage (L.contMDiff_curve j).continuous)).eventually_forall_of_forall_eventually
          fun t ht => (hc j).continuousAt.eventually_mem ((isOpen_boxBall I z π _).mem_nhds
            (by simp only [h0]; exact boxSet_subset_boxBall I z π (by linarith) ht.2))
    filter_upwards [hvert, hzero, hfar, hstay] with θ hvert hzero hfar hstay
    refine ⟨fun K hK => ⟨(hG i₀).comp (contMDiff_iff_contDiff.2 (by fun_prop)),
      fun u => hK ▸ mem_iUnion.2 ⟨i₀, t₀ + u, rfl⟩, fun u hu => (hvert u hu).1,
      ⟨hη, by linarith [min_le_left (h / 8) (ε / 2)], fun u hu => ?_,
        fun u hu => (hvert u hu).2.1.le, fun u hu => (hvert u hu).2.2.1.le, hzero⟩,
      fun p hp hx => ?_, fun u hu => (hvert u hu).2.2.2⟩, fun j t ht => ?_⟩
    · exact contDiffAt_boxCoord_comp (P := ℝ) (((hG i₀).comp
        (contMDiff_iff_contDiff.2 (by fun_prop))).contMDiffAt) (hvert u hu).1
    · obtain ⟨j, t, rfl⟩ : ∃ j t, G j (θ, t) = p := by simpa [hK] using hp
      rcases eq_or_ne j i₀ with rfl | hj
      · obtain ⟨m, hm⟩ : ∃ m : ℤ, t + (m : ℝ) ∈ Icc (t₀ - 1 / 2) (t₀ + 1 / 2) := by
          refine ⟨⌊t₀ + 1 / 2 - t⌋, ?_, ?_⟩
          · linarith [Int.lt_floor_add_one (t₀ + 1 / 2 - t)]
          · linarith [Int.floor_le (t₀ + 1 / 2 - t)]
        have he : G j (θ, t + m) = G j (θ, t) := by simpa using (hper j θ).int_mul m t
        by_cases hb' : t + m ∈ ball t₀ h
        · rw [mem_ball, Real.dist_eq, abs_lt] at hb'
          exact ⟨t + m - t₀, ⟨hb'.1.le, hb'.2.le⟩, by simp [he]⟩
        · exact absurd (he.symm ▸ hx : (G j (θ, t + m)).proj ∈ boxSet I z π η)
            (hfar j _ (by simp only [C, if_pos rfl]; exact ⟨hm, hb'⟩))
      · refine absurd ?_ (hfar j (Int.fract t)
          (by simp only [C, if_neg hj]; exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩))
        have he : G j (θ, Int.fract t) = G j (θ, t) := by
          simpa [Int.self_sub_floor] using! (hper j θ).sub_int_mul_eq ⌊t⌋ (x := t)
        rwa [he]
    · have he : G j (θ, Int.fract t) = G j (θ, t) := by
        simpa [Int.self_sub_floor] using! (hper j θ).sub_int_mul_eq ⌊t⌋ (x := t)
      have he' : L.curve j (Int.fract t) = L.curve j t := by
        simpa [Int.self_sub_floor] using! (L.periodic_curve j).sub_int_mul_eq ⌊t⌋ (x := t)
      rw [← he]
      exact hstay j _ ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        by rw [mem_preimage, he']; exact ht⟩
  have hout : ∀ j t, L.curve j t ∉ boxSet I z π (η / 4) → ∀ θ, G j (θ, t) = G' j (θ, t) :=
    fun j t ht θ => hGG' j θ t fun hx => ht (boxBall_subset_boxSet I z π _ hx)
  filter_upwards [key G hG hper h0, key G' hG' hper' h0'] with θ ⟨hs, hstay⟩ ⟨hs', hstay'⟩
    K K' hK hK'
  have hs := hs K hK
  obtain ⟨F, F', q, q', hF, hF', hq, hq', heq, hqq⟩ := hs.exists_cutOut_pair (hs' K' hK')
    fun u hu hl => by
      have hu0 : L.curve i₀ (t₀ + u) ∉ boxSet I z π (η / 4) := fun hx => by
        have hlt := ((mem_boxBall_iff I z π).1 (hstay i₀ _ hx)).2
        have : |(strandCoord I z π (fun u => G i₀ (θ, t₀ + u)) u).2| ≤
            ‖boxCoord I z π (G i₀ (θ, t₀ + u)).proj‖ := by
          rw [← Real.norm_eq_abs]; exact norm_snd_le _
        linarith
      have hcont : Continuous fun u => L.curve i₀ (t₀ + u) :=
        (L.contMDiff_curve i₀).continuous.comp (by fun_prop)
      filter_upwards [hcont.continuousAt.eventually_mem (hsmall.isOpen_compl.mem_nhds hu0)]
        with u' hu' using hout i₀ _ hu' θ
  have : SimplyConnectedSpace (⟨boxBall I z π η, isOpen_boxBall I z π η⟩ : Opens M) :=
    simplyConnectedSpace_boxBall hbox hη
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners I
  have : LocallyPathConnectedSpace (⟨boxBall I z π η, isOpen_boxBall I z π η⟩ : Opens M) :=
    (isOpen_boxBall I z π η).locallyPathConnectedSpace
  have hcl : closure (boxBall I z π (5 * η / 6)) ⊆ boxSet I z π (5 * η / 6) :=
    closure_minimal (boxBall_subset_boxSet I z π _) (isClosed_boxSet hbox (by linarith))
  have hin : ∀ x ∈ boxBall I z π (η / 2), x ∈ boxSet I z π (3 * η / 4) := fun x hx =>
    boxBall_subset_boxSet I z π _ ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have hfin : (frontier (boxBall I z π (5 * η / 6)) ∩ K.image).Finite := by
    refine ((toFinite {5 * η / 6, -(5 * η / 6)}).image fun v => boxPoint I z π
      (strandGraph h (strandCoord I z π fun u => G i₀ (θ, t₀ + u)) v, v)).subset ?_
    rintro x ⟨hx, hxK⟩
    rw [(isOpen_boxBall I z π _).frontier_eq] at hx
    obtain ⟨hxs, hxn⟩ := (mem_boxSet_iff I z π).1 (hcl hx.1)
    have hxn' : ‖boxCoord I z π x‖ = 5 * η / 6 :=
      hxn.antisymm (not_lt.1 fun hlt => hx.2 ((mem_boxBall_iff I z π).2 ⟨hxs, hlt⟩))
    have hxb : x ∈ boxBall I z π η := (mem_boxBall_iff I z π).2 ⟨hxs, by linarith⟩
    have h2 : |(boxCoord I z π x).2| = 5 * η / 6 := by
      rw [← hxn', Prod.norm_def, Real.norm_eq_abs, max_eq_right]
      by_contra! hlt
      rw [Prod.norm_def, Real.norm_eq_abs, max_eq_left hlt.le] at hxn'
      linarith [hs.norm_fst_lt hxb hxK]
    refine ⟨(boxCoord I z π x).2, (abs_eq (by linarith)).1 h2, ?_⟩
    show boxPoint I z π (_, _) = x
    rw [← (hs.mem_image_iff hxb).1 hxK]
    exact boxPoint_boxCoord I z π hxs
  have hagree : ∀ p : TangentBundle I M, p.proj ∉ boxSet I z π (3 * η / 4) →
      (p ∈ K.support ↔ p ∈ K'.support) := by
    intro p hp
    simp only [hK, hK', mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨j, t, (hout j t (fun hx => hp (hin _ (hstay j t hx))) θ).symm⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨j, t, hout j t (fun hx => hp (hin _ (hstay' j t hx))) θ⟩
  have := spinSigns_eq_of_cutOut hE (B := ⟨boxBall I z π η, isOpen_boxBall I z π η⟩)
    (isClosed_boxSet hbox (by linarith : 3 * η / 4 ≤ η)) (isOpen_boxBall I z π (5 * η / 6))
    (boxSet_subset_boxBall I z π (by linarith))
    (hcl.trans (boxSet_subset_boxBall I z π (by linarith)))
    hfin hagree hF hF' heq hq hq' (by simp) (by simp) hqq
  simpa using this.symm

end Canon.Skein
