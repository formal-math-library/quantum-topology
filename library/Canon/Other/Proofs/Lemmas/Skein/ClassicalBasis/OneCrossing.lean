import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscBetween
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneModel
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StraightenExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueReductions

/-!
# One crossing of two sections in a wedge

When two sections that leave a vertex cross once, the turned state has a monogon at the vertex, so
the value is that of the parallel state.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Rounded turned strands at one crossing. -/
def cappedGraphs : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 = -bendCap (z 1) ∨ z 0 = bendWidth (z 1)}

/-- One crossing of two graphs in coordinates onto the plane. -/
theorem PlaneCoords.exists_states_one {κ : PlaneCoords S} (hS : CrossingCalculus S)
    (ht : κ.target = univ) (hfree : κ.source ⊆ S.freePoints) {D : CurveDiagram S}
    (hD : D.image ∩ κ.source = κ.invFun '' crossedGraphs id)
    (hc : κ.invFun (planePoint 0 0) ∈ D.crossingPoints) :
    ∃ P T : CurveDiagram S, D.value = P.value + T.value ∧
      P.image ∩ κ.source = κ.invFun '' parallelGraphs id ∧
      T.image ∩ κ.source = κ.invFun '' cappedGraphs ∧
      P.image \ κ.source = D.image \ κ.source ∧ T.image \ κ.source = D.image \ κ.source := by
  obtain ⟨P, T, hv, hP, hT, oP, oT, -, -⟩ := exists_smoothings ht hS hfree (σ := 1) (e := 0)
    (by norm_num) (fun t _ => by simp) (fun z _ => Iff.rfl) hD hc
  have hq : ∀ z : EuclideanSpace ℝ (Fin 2), ¬|z 0 - 0| < 1 / 4 → 1 / 4 ≤ |z 0| := fun z h => by
    simpa using not_lt.1 h
  have e1 : {z : EuclideanSpace ℝ (Fin 2) | |z 0 - 0| < 1 / 4 ∧ z ∈ parallelGraphs id ∨
      ¬|z 0 - 0| < 1 / 4 ∧ z ∈ crossedGraphs id} = parallelGraphs id := by
    ext z
    by_cases h : |z 0 - 0| < 1 / 4
    · simp only [mem_ofPred_eq, h, not_true, true_and, false_and, or_false]
    · simp only [mem_ofPred_eq, h, not_false_iff, true_and, false_and, false_or, parallelGraphs,
        crossedGraphs, id, parallel_iff_crossed (le_trans (by norm_num) (hq z h) : 1 / 8 ≤ |z 0|)]
  have e2 : {z : EuclideanSpace ℝ (Fin 2) | |z 0 - 0| < 1 / 4 ∧ z ∈ turnedGraphs id ∨
      ¬|z 0 - 0| < 1 / 4 ∧ z ∈ crossedGraphs id} =
      {z | z 0 = -bendWidth (z 1) ∨ z 0 = bendWidth (z 1)} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, or_comm (a := z 0 = -bendWidth (z 1)),
      ← abs_eq (bendWidth_pos _).le]
    by_cases h : |z 0 - 0| < 1 / 4
    · simp only [h, not_true, true_and, false_and, or_false, turnedGraphs, mem_ofPred_eq, id]
    · simp only [h, not_false_iff, true_and, false_and, false_or, crossedGraphs, mem_ofPred_eq,
        id, turned_iff_crossed (hq z h)]
  rw [e1] at hP
  rw [e2, image_involute ht contDiff_swapPlane swapPlane_swapPlane] at hT
  have hgerm : ∀ e : ℝ, |e| = 1 →
      (fun w => -bendWidth w) =ᶠ[𝓝 e] fun w => -bendCap w := fun e he => by
    filter_upwards [continuous_abs.continuousAt.eventually_const_lt
      (show (1 / 16 : ℝ) < |e| by rw [he]; norm_num)] with u hu
    rw [bendWidth_of_le_abs hu.le, bendCap_of_le_abs hu.le]
  have hb : ∀ u ∈ Icc (-1 : ℝ) 1, bendWidth u < 2 ∧ bendCap u < 2 ∧ 0 ≤ bendCap u := fun u hu => by
    have h1 : |u| ≤ 1 := abs_le.2 hu
    refine ⟨by linarith [bendWidth_le u], by linarith [bendCap_le_abs u], ?_⟩
    have := roundedAbs_nonneg (8 * u)
    unfold bendCap; positivity
  obtain ⟨T', hiT, eT, oT'⟩ := exists_isIsotopic_graph
    (κ := κ.involute ht swapPlane contDiff_swapPlane swapPlane_swapPlane) rfl hfree
    (show (-1 : ℝ) < 1 by norm_num) (lo := fun _ => -2) (hi := bendWidth) contDiff_const
    contDiff_bendWidth contDiff_bendWidth.neg contDiff_bendCap.neg
    (fun u hu => ⟨by linarith [(hb u hu).1], by linarith [bendWidth_pos u]⟩)
    (fun u hu => ⟨by linarith [(hb u hu).2.1], by linarith [bendWidth_pos u, (hb u hu).2.2]⟩)
    (hgerm _ (by norm_num)) (hgerm _ (by norm_num)) hT (fun z hz => by
      simp only [mem_preimage, mem_ofPred_eq, swapPlane, planePoint_apply_zero,
        planePoint_apply_one]
      exact or_iff_left hz.2.2.ne)
  refine ⟨P, T', by rw [hv, hS.value_eq_of_isIsotopic hiT], hP, ?_, oP,
    Eq.trans (show T'.image \ κ.source = T.image \ κ.source from oT') oT⟩
  rw [image_involute ht contDiff_swapPlane swapPlane_swapPlane]
  refine Eq.trans (show T'.image ∩ κ.source = _ from eT) (congrArg _ ?_)
  ext z
  simp only [mem_preimage, mem_ofPred_eq, cappedGraphs, swapPlane, planePoint_apply_zero,
    planePoint_apply_one]
  have hθ := bendWidth_pos (z 0)
  by_cases hw : z 0 ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨h1, h2, h3⟩ := hb _ (Ioo_subset_Icc_self hw)
    have hband : z ∈ bandRegion (-1) 1 (fun _ => -2) bendWidth ↔
        -2 < z 1 ∧ z 1 < bendWidth (z 0) := and_iff_right hw
    rw [hband, not_and_or, not_lt, not_lt]
    constructor
    · rintro (⟨-, h⟩ | ⟨hn, h | h⟩)
      · exact .inl h
      · rcases hn with hn | hn <;> linarith
      · exact .inr h
    · rintro (h | h)
      · exact .inl ⟨⟨by linarith, by linarith⟩, h⟩
      · exact .inr ⟨.inr (le_of_eq h.symm), .inr h⟩
  · have h1 : z ∉ bandRegion (-1) 1 (fun _ => -2) bendWidth := fun h => hw h.1
    have h2 : 1 / 16 ≤ |z 0| := by
      by_contra hh
      exact hw ⟨by linarith [(abs_lt.1 (not_le.1 hh)).1], by linarith [(abs_lt.1 (not_le.1 hh)).2]⟩
    simp only [h1, false_and, false_or, not_false_iff, true_and, bendWidth_of_le_abs h2,
      bendCap_of_le_abs h2]

namespace GraphRegion

variable {R : GraphRegion S}

/-- A plane graph of the width pulls back to sections with the germs of the two crossing ones. -/
lemma Straightening.pullback_germs {g h : ℝ → ℝ} (E : Straightening R g h id) :
    E.pullback bendWidth =ᶠ[𝓝[Ioo R.a R.b] R.a] h ∧
      E.pullback (fun x => -bendWidth x) =ᶠ[𝓝[Ioo R.a R.b] R.a] g ∧
      E.pullback bendWidth =ᶠ[𝓝[Ioo R.a R.b] R.b] g ∧
      E.pullback (fun x => -bendWidth x) =ᶠ[𝓝[Ioo R.a R.b] R.b] h := by
  have hl : ∀ᶠ u in 𝓝[Ioo R.a R.b] R.a, u ∈ Ioo R.a R.b ∧ bendWidth (E.base u) = -E.base u := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (E.point_mem (-1)).1)] with u hu hu'
    have hx : E.base u < -1 := E.strictMono_point.lt_iff_lt.1 (by rw [E.point_base u hu]; exact hu')
    refine ⟨hu, ?_⟩
    rw [bendWidth_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
  have hr : ∀ᶠ u in 𝓝[Ioo R.a R.b] R.b, u ∈ Ioo R.a R.b ∧ bendWidth (E.base u) = E.base u := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (E.point_mem 1).2)] with u hu hu'
    have hx : 1 < E.base u := E.strictMono_point.lt_iff_lt.1 (by rw [E.point_base u hu]; exact hu')
    refine ⟨hu, ?_⟩
    rw [bendWidth_of_le_abs (by rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by linarith)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hl] with u hu using E.pullback_of_eq_neg hu.1 (by simp [hu.2])
  · filter_upwards [hl] with u hu using E.pullback_of_eq hu.1 (by simp [hu.2])
  · filter_upwards [hr] with u hu using E.pullback_of_eq hu.1 (by simp [hu.2])
  · filter_upwards [hr] with u hu using E.pullback_of_eq_neg hu.1 (by simp [hu.2])

/-- The turned state at the crossing nearest to a vertex has a monogon. -/
lemma value_eq_zero_of_capped (hS : CrossingCalculus S) {g h : ℝ → ℝ}
    (E : Straightening R g h id) (hcl : R.lo R.a = R.hi R.a) {T : CurveDiagram S}
    (hT : T.image ∩ R.carrier = E.coords.invFun '' cappedGraphs) : T.value = 0 := by
  classical
  set c := E.point 0
  set cap : ℝ → ℝ := fun x => roundedAbsInv (-8 * x) / 8
  have hcap : ∀ x w : ℝ, bendCap w = -x ↔ |w| = cap x := fun x w => by
    rw [bendCap, div_eq_iff (by norm_num : (8 : ℝ) ≠ 0), roundedAbs_eq_iff,
      show |8 * w| = 8 * |w| by rw [abs_mul]; norm_num, show -x * 8 = -8 * x by ring]
    simp only [cap]
    constructor <;> intro h <;> linarith
  have hcap' : ∀ x w : ℝ, bendCap w < -x ↔ |w| < cap x := fun x w => by
    rw [bendCap, div_lt_iff₀ (by norm_num : (0 : ℝ) < 8), roundedAbs_lt_iff,
      show |8 * w| = 8 * |w| by rw [abs_mul]; norm_num, show -x * 8 = -8 * x by ring]
    simp only [cap]
    constructor <;> intro h <;> linarith
  have hcap0 : cap 0 = 0 := by simp [cap, roundedAbsInv_zero]
  have hcappos : ∀ x < (0 : ℝ), 0 < cap x := fun x hx =>
    div_pos (roundedAbsInv_pos (by linarith)) (by norm_num)
  have hcapc : Continuous cap :=
    (continuous_roundedAbsInv.comp (continuous_const.mul continuous_id)).div_const 8
  have hac : R.a < c := (E.point_mem 0).1
  have hcb : c < R.b := (E.point_mem 0).2
  have hbase : ∀ u ∈ Ioc R.a c, u ∈ Ioo R.a R.b ∧ E.base u ≤ 0 ∧ (u < c → E.base u < 0) :=
    fun u hu => by
      have hu' : u ∈ Ioo R.a R.b := ⟨hu.1, hu.2.trans_lt hcb⟩
      refine ⟨hu', E.strictMono_point.le_iff_le.1 ?_,
        fun h => E.strictMono_point.lt_iff_lt.1 ?_⟩ <;> rw [E.point_base u hu']
      exacts [hu.2, h]
  have hsrc : E.coords.source = R.carrier := rfl
  have hv₀ : planePoint R.a (R.lo R.a) ∈ R.closedBand := ⟨by simpa using R.lt.le, by simp [hcl]⟩
  -- the sides of the monogon
  set side : (ℝ → ℝ) → ℝ → ℝ := fun F u => if u ≤ R.a then R.lo R.a else E.pullback F u
  have hside : ∀ F : ℝ → ℝ, Continuous F →
      ((∀ x < (-1 : ℝ), F x = x) ∨ ∀ x < (-1 : ℝ), F x = -x) →
      ContinuousOn (side F) (Icc R.a c) := by
    intro F hF hend u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hua
    · obtain ⟨k, hk, hkd⟩ : ∃ k, R.IsSection k ∧
          ∀ u ∈ Ioo R.a R.b, E.base u < -1 → E.pullback F u = k u := by
        rcases hend with h | h
        · exact ⟨g, E.isSection, fun u hu hx => E.pullback_of_eq hu (by simp [h _ hx])⟩
        · exact ⟨_, E.isSection', fun u hu hx => E.pullback_of_eq_neg hu (by simp [h _ hx])⟩
      refine ContinuousWithinAt.congr_of_eventuallyEq ((hk.1.continuousOn R.a
        (left_mem_Icc.2 R.lt.le)).mono (Icc_subset_Icc le_rfl hcb.le)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (E.point_mem (-1)).1)] with u hu hu'
        rcases eq_or_lt_of_le hu.1 with rfl | hua
        · simp [side, (hk.2.2.2 hcl).1]
        · have hu'' := (hbase u ⟨hua, hu.2⟩).1
          simp only [side, if_neg hua.not_ge]
          exact hkd u hu'' (E.strictMono_point.lt_iff_lt.1 (by rw [E.point_base u hu'']; exact hu'))
      · simp [side, (hk.2.2.2 hcl).1]
    · have hu' := (hbase u ⟨hua, hu.2⟩).1
      have hα := (E.contDiffOn_base.continuousOn).continuousAt (isOpen_Ioo.mem_nhds hu')
      have hs := (E.contDiffOn_scale.continuousOn).continuousAt (isOpen_Ioo.mem_nhds hu')
      have hh := (R.contDiffOn_height_section E.isSection').continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds hu')
      have hlo := R.contDiffOn_lo.continuousOn.continuousAt (Icc_mem_nhds hu'.1 hu'.2)
      have hhi := R.contDiffOn_hi.continuousOn.continuousAt (Icc_mem_nhds hu'.1 hu'.2)
      refine (ContinuousAt.congr (hlo.add ((hhi.sub hlo).mul (continuous_sigmoid.continuousAt.comp
        ((((hF.continuousAt.comp hα).add hα).div (hs.const_mul 2)
          (mul_pos two_pos (E.scale_pos u hu')).ne').add hh)))) ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hua] with y hy
      simp [side, (mem_Ioi.1 hy).not_ge, Straightening.pullback, GraphRegion.width]
  have hbig : ∀ x < (-1 : ℝ), cap x = -x := fun x hx => by
    simp only [cap]
    rw [roundedAbsInv_of_half_le (by linarith)]
    ring
  obtain ⟨Φ, hΦ, hedge, hin⟩ := exists_disc_between hac
    (hside _ hcapc.neg (.inl fun x hx => by simp [hbig x hx]))
    (hside cap hcapc (.inr hbig)) (by simp [side])
    (by
      have hu := (hbase c ⟨hac, le_rfl⟩).1
      simp [side, hac.not_ge, Straightening.pullback, E.base_point, c, hcap0])
    (fun u hu => by
      obtain ⟨hu', -, hneg⟩ := hbase u ⟨hu.1, hu.2.le⟩
      simp only [side, if_neg hu.1.not_ge]
      refine E.pullback_lt hu' ?_
      simp only [Pi.neg_apply]
      linarith [hcappos _ (hneg hu.2)])
  -- read in the straightened coordinates
  have hpt : ∀ F : ℝ → ℝ, ∀ u ∈ Ioo R.a R.b,
      R.coords.invFun (planePoint u (E.pullback F u)) =
        E.coords.invFun (planePoint (E.base u) (F (E.base u))) := fun F u hu => by
    rw [E.coords_invFun_eq]
    simp [Straightening.unstraighten, Straightening.pullback, E.point_base u hu]
  set f := R.coords.invFun ∘ Φ
  have hrange : ∀ z, Φ z ∈ R.closedBand := fun z => by
    rcases (mem_closedBall_zero_iff.1 z.2).eq_or_lt with hz | hz
    · obtain ⟨hu, hv⟩ := hedge.subset (mem_image_of_mem Φ
        (show z ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} from hz))
      refine ⟨⟨hu.1, hu.2.trans hcb.le⟩, ?_⟩
      rcases eq_or_lt_of_le hu.1 with e | hua
      · have : Φ z 1 = R.lo R.a := by simpa [side, ← e] using hv
        rw [← e, this]; simp [hcl]
      · simp only [side, if_neg hua.not_ge] at hv
        rcases hv with hv | hv <;> rw [hv] <;>
          exact Ioo_subset_Icc_self (E.pullback_mem _ (hbase _ ⟨hua, hu.2⟩).1)
    · obtain ⟨hu, h1, h2⟩ := hin.subset (mem_image_of_mem Φ
        (show z ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} from hz))
      simp only [side, if_neg hu.1.not_ge] at h1 h2
      have hm := fun F => E.pullback_mem F (hbase _ ⟨hu.1, hu.2.le⟩).1
      exact ⟨⟨hu.1.le, hu.2.le.trans hcb.le⟩, ((hm _).1.trans h1).le, (h2.trans (hm _).2).le⟩
  have hfi : Function.Injective f := fun z y h => hΦ.injective (R.coords.symm.injOn
    (R.closedBand_subset_target (hrange z)) (R.closedBand_subset_target (hrange y)) h)
  have hfc : Continuous f := R.coords.contMDiffOn_invFun.continuousOn.comp_continuous hΦ.continuous
    fun z => R.closedBand_subset_target (hrange z)
  obtain ⟨z₀, hz₀, hΦ₀⟩ := hedge.ge (show planePoint R.a (R.lo R.a) ∈ _ from
    ⟨by simpa using hac.le, .inl (by simp [side])⟩)
  have hfz : f z₀ = R.vertex := congrArg R.coords.invFun hΦ₀
  have hm : f z₀ ∈ S.marked := by
    rcases R.left_end with h' | h'
    · exact absurd hcl h'.ne
    · exact hfz ▸ h'.2.1
  have hKsub : f '' {z | ‖(z : ℂ)‖ = 1} \ {f z₀} ⊆
      E.coords.invFun '' {w | w 0 = -bendCap (w 1)} := by
    rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
    obtain ⟨hu, hv⟩ := hedge.subset (mem_image_of_mem Φ hz)
    have hua : R.a < Φ z 0 := lt_of_le_of_ne hu.1 fun e => hne (by
      have : Φ z 1 = R.lo R.a := by simpa [side, ← e] using hv
      rw [mem_singleton_iff, hfz]
      show R.coords.invFun (Φ z) = R.coords.invFun _
      rw [← GraphRegion.planePoint_eta (Φ z), ← e, this])
    simp only [side, if_neg hua.not_ge] at hv
    obtain ⟨hu', hneg, -⟩ := hbase _ ⟨hua, hu.2⟩
    have hc0 : ∀ x, x ≤ (0 : ℝ) → 0 ≤ cap x := fun x hx =>
      div_nonneg (roundedAbsInv_nonneg (by linarith)) (by norm_num)
    show R.coords.invFun (Φ z) ∈ _
    rw [← GraphRegion.planePoint_eta (Φ z)]
    rcases hv with hv | hv <;> rw [hv, hpt _ _ hu'] <;> refine mem_image_of_mem _ ?_ <;>
      simp only [mem_ofPred_eq, planePoint_apply_zero, planePoint_apply_one, Pi.neg_apply] <;>
      rw [eq_comm, neg_eq_iff_eq_neg, hcap] <;>
      simp [abs_of_nonneg (hc0 _ hneg)]
  set U : Set S.carrier := E.coords.source ∩ E.coords ⁻¹' {w | w 0 < bendWidth (w 1)}
  have hU : IsOpen U := E.coords.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    E.coords.open_source (isOpen_lt (GraphRegion.continuous_apply 0)
      (contDiff_bendWidth.continuous.comp (GraphRegion.continuous_apply 1)))
  have hsource : ∀ w, E.coords.invFun w ∈ R.carrier := fun w => E.coords.map_target (mem_univ w)
  have hUmem : ∀ w, (E.coords.invFun w ∈ U ↔ w 0 < bendWidth (w 1)) := fun w => by
    simp only [U, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    rw [show E.coords (E.coords.invFun w) = w from E.coords.right_inv (mem_univ w)]
    exact and_iff_right (hsource w)
  have hfree : ∀ w, E.coords.invFun w ∉ S.marked := fun w =>
    (R.carrier_subset_freePoints (hsource w)).2
  have hleftU : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 = -bendCap (w 1) → w 0 < bendWidth (w 1) :=
    fun w hw => by
      have : 0 ≤ bendCap (w 1) := by
        have := roundedAbs_nonneg (8 * w 1)
        unfold bendCap; positivity
      linarith [bendWidth_pos (w 1)]
  refine hS.value_eq_zero_of_disc (hfc.isClosedEmbedding hfi).isEmbedding hz₀ hm hU ?_ ?_ ?_ ?_
  · rintro x hx
    by_cases he : x = f z₀
    · rw [he, hfz]
      -- the vertex is the limit of the upper side
      have hband : MapsTo (fun u => planePoint u (side cap u)) (Icc R.a c) R.closedBand := by
        intro u hu
        obtain ⟨y, -, hy⟩ := hedge.ge (show planePoint u (side cap u) ∈ _ from
          ⟨by simpa using hu, .inr (by simp)⟩)
        show planePoint u _ ∈ _
        rw [← hy]
        exact hrange y
      have hcon : ContinuousWithinAt (fun u => R.coords.invFun (planePoint u (side cap u)))
          (Ioc R.a c) R.a :=
        ((R.coords.contMDiffOn_invFun.continuousOn.comp
          ((Canon.continuous_planePoint continuous_fst continuous_snd).comp_continuousOn
            (continuousOn_id.prodMk (hside cap hcapc (.inr hbig))))
          fun u hu => R.closedBand_subset_target (hband hu)) R.a (left_mem_Icc.2 hac.le)).mono
            Ioc_subset_Icc_self
      have hmem := hcon.mem_closure (t := T.image)
        (by rw [closure_Ioc hac.ne]; exact left_mem_Icc.2 hac.le) fun u hu => ?_
      · rw [T.isClosed_image.closure_eq] at hmem
        simpa [side, GraphRegion.vertex] using hmem
      · obtain ⟨hu', hneg, -⟩ := hbase u hu
        refine (hT.ge (mem_of_eq_of_mem ?_ (mem_image_of_mem E.coords.invFun
          (show planePoint (E.base u) (cap (E.base u)) ∈ cappedGraphs from .inl ?_)))).1
        · simp only [side, if_neg hu.1.not_ge, hpt cap u hu']
        · simp only [planePoint_apply_zero, planePoint_apply_one]
          rw [eq_comm, neg_eq_iff_eq_neg, hcap, abs_of_nonneg
            (div_nonneg (roundedAbsInv_nonneg (by linarith)) (by norm_num))]
    · obtain ⟨w, hw, rfl⟩ := hKsub ⟨hx, he⟩
      exact (hT.ge ⟨w, .inl hw, rfl⟩).1
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := hKsub hx
    exact ⟨(hUmem w).2 (hleftU w hw), hfree w⟩
  · rintro x ⟨hx, hxU⟩
    obtain ⟨w, hw, rfl⟩ := hT.le ⟨hx, hxU.1⟩
    have hw' : w 0 = -bendCap (w 1) := hw.resolve_right ((hUmem w).1 hxU).ne
    have hx0 : w 0 ≤ 0 := by
      have := roundedAbs_nonneg (8 * w 1)
      rw [hw', bendCap]; linarith
    have hu' := E.point_mem (w 0)
    have hle : E.point (w 0) ≤ c := E.strictMono_point.monotone hx0
    have hb : E.base (E.point (w 0)) = w 0 := E.base_point _
    obtain ⟨F, hF, hFw⟩ : ∃ F, (F = -cap ∨ F = cap) ∧ w 1 = F (w 0) := by
      rcases eq_or_eq_neg_of_abs_eq ((hcap (w 0) (w 1)).1 (by linarith)) with e | e
      exacts [⟨cap, .inr rfl, e⟩, ⟨-cap, .inl rfl, e⟩]
    have he : E.coords.invFun w =
        R.coords.invFun (planePoint (E.point (w 0)) (E.pullback F (E.point (w 0)))) := by
      rw [hpt F _ hu', hb, ← hFw, GraphRegion.planePoint_eta]
    obtain ⟨z, hz, hΦz⟩ := hedge.ge (show planePoint (E.point (w 0))
        (E.pullback F (E.point (w 0))) ∈ _ from ⟨by simpa using ⟨hu'.1.le, hle⟩, by
      simp only [planePoint_apply_zero, planePoint_apply_one, side, if_neg hu'.1.not_ge]
      rcases hF with rfl | rfl
      exacts [.inl rfl, .inr rfl]⟩)
    refine ⟨⟨z, hz, by rw [he, ← hΦz]; rfl⟩, fun e => ?_⟩
    exact hfree w (e ▸ hm)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hx
    obtain ⟨hu, h1, h2⟩ := hin.subset (mem_image_of_mem Φ hz)
    simp only [side, if_neg hu.1.not_ge] at h1 h2
    obtain ⟨hu', hneg0, -⟩ := hbase _ ⟨hu.1, hu.2.le⟩
    set w := E.coords (f z)
    have hfzR : f z ∈ R.carrier := ⟨Φ z, ⟨hu', (E.pullback_mem _ hu').1.trans h1,
      h2.trans (E.pullback_mem _ hu').2⟩, rfl⟩
    have hw : E.coords.invFun w = f z := E.coords.left_inv hfzR
    have hw0 : w 0 = E.base (Φ z 0) := by
      show E.straighten (R.coords (R.coords.invFun (Φ z))) 0 = _
      rw [show R.coords (R.coords.invFun (Φ z)) = Φ z from
        R.coords.right_inv (R.closedBand_subset_target (hrange z))]
      simp [Straightening.straighten]
    have hw1 : Φ z 1 = E.pullback (fun _ => w 1) (Φ z 0) := by
      have := congrArg (fun y => R.coords y 1) hw
      simp only [E.coords_invFun_eq, f, Function.comp_apply] at this
      rw [show R.coords (R.coords.invFun (Φ z)) = Φ z from
        R.coords.right_inv (R.closedBand_subset_target (hrange z)),
        show R.coords (R.coords.invFun (E.unstraighten w)) = E.unstraighten w from
          R.coords.right_inv (R.bandRegion_subset_target (E.unstraighten_mem w))] at this
      rw [← this]
      simp [Straightening.unstraighten, hw0, E.point_base _ hu']
    have hlt : |w 1| < cap (w 0) := by
      rw [hw0]
      refine abs_lt.2 ⟨?_, ?_⟩ <;> by_contra hh <;> rw [not_lt] at hh
      · rcases hh.eq_or_lt with e | l
        · refine h1.ne ?_
          rw [hw1]; simp [Straightening.pullback, e]
        · exact lt_asymm h1 (hw1 ▸ E.pullback_lt hu' (by simpa using l))
      · rcases hh.eq_or_lt with e | l
        · refine h2.ne ?_
          rw [hw1]; simp [Straightening.pullback, e]
        · exact lt_asymm h2 (hw1 ▸ E.pullback_lt hu' (by simpa using l))
    rcases hx with hx | hx
    · obtain ⟨y, hy, e⟩ := hT.le ⟨hx, hfzR⟩
      rw [show y = w from E.coords.symm.injOn (mem_univ y) (mem_univ w) (e.trans hw.symm)] at hy
      have hc := (hcap' (w 0) (w 1)).2 hlt
      rcases hy with hy | hy
      · linarith
      · linarith [bendWidth_pos (w 1), hw0, hneg0]
    · exact (R.carrier_subset_freePoints hfzR).2 hx

end GraphRegion

end Canon.MarkedSurface

end
