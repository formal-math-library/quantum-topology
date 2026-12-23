import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Frame
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Reshaping an arc near one of its ends

Near one end an arc that lies over a half plane chart is given by coordinates, a height and a
vector. A family of such data that keeps the arc away from the end, keeps to the right of the edge,
crosses it with vertical vector and does not run into the rest of the tangle gives an isotopy.

## Main results

* `Canon.Skein.IsEndReshaping.isIsotopic`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The parameter of an arc counted from its end `b`. -/
def endParam (b : Bool) (t : ℝ) : ℝ := cond b (1 - t) t

lemma endParam_endTime (b : Bool) : endParam b (endTime b) = 0 := by
  cases b <;> simp [endParam, endTime]

lemma endParam_endTime_not (b : Bool) : endParam b (endTime (!b)) = 1 := by
  cases b <;> simp [endParam, endTime]

lemma endParam_nonneg {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ endParam b t := by
  cases b <;> simp [endParam, ht.1, ht.2]

lemma continuous_endParam (b : Bool) : Continuous (endParam b) := by
  cases b <;> unfold endParam <;> simp only [cond_false, cond_true] <;> fun_prop

lemma eq_endTime_of_endParam_eq_zero {b : Bool} {t : ℝ} (h : endParam b t = 0) : t = endTime b := by
  cases b <;> simp [endParam, endTime] at h ⊢ <;> linarith

/-- The times of an arc at distance less than `δ` from its end `b`. -/
def endZone (b : Bool) (δ : ℝ) : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | endParam b t < δ}

lemma endZone_mem_nhdsWithin {b : Bool} {δ t : ℝ} (h : endParam b t < δ) :
    endZone b δ ∈ 𝓝[Icc 0 1] t :=
  inter_mem_nhdsWithin _ ((isOpen_lt (continuous_endParam b) continuous_const).mem_nhds h)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

variable (F) in
/-- The column of all heights over a chart is free of the empty tangle. -/
lemma isFreeColumn_empty {ψ : EuclideanHalfSpace 2 → F} (hψ : IsPositiveHalfPlaneChart o ψ) :
    IsFreeColumn o ψ (1 / 2) (1 / 2) (StatedTangle.empty F) := by
  refine ⟨hψ, by norm_num, by norm_num, by norm_num, fun q z _ h => ?_, fun k hk => ?_⟩
  · simp [StatedTangle.empty, Tangle.empty, Tangle.image, Tangle.support] at h
  · simp [StatedTangle.empty, Tangle.empty, Tangle.support] at hk

/-- A framed point over the half plane moved by a chart, with its height. -/
def halfChartFrame (ψ : EuclideanHalfSpace 2 → F) (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (w : EuclideanSpace ℝ (Fin 2) × ℝ) : FramedPoint F :=
  insertPoint ψ (1 / 2) (1 / 2) (halfPlaneFrame q z w)

omit [IsManifold (𝓡∂ 2) ∞ F] in
@[simp] lemma proj_halfChartFrame (ψ : EuclideanHalfSpace 2 → F) (q : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (halfChartFrame ψ q z w).proj = (ψ (planeCoords (q 0) (q 1)), z) := by
  simp [halfChartFrame, IsFreeColumn.proj_insertPoint, insertMap, halfPlaneFrame]

lemma vector_halfChartFrame {ψ : EuclideanHalfSpace 2 → F} (hψ : IsPositiveHalfPlaneChart o ψ)
    (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (halfChartFrame ψ q z w).vector =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (planeCoords (q 0) (q 1)) w.1, w.2) := by
  rw [halfChartFrame, (isFreeColumn_empty F hψ).vector_insertPoint]
  simp [halfPlaneFrame]
  rfl

/-- Data that reshape the arc `i` of a tangle near its end `b`: a family of coordinates, heights
and vectors at the times of distance less than `δ` from the end. -/
structure IsEndReshaping (T : Tangle F) (ψ : EuclideanHalfSpace 2 → F) (i : Fin T.numArcs)
    (b : Bool) (η δ : ℝ) (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ → ℝ)
    (w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop where
  eta_pos : 0 < η
  eta_lt : η < δ
  delta_le : δ ≤ 1
  smooth_q : ContDiffOn ℝ ∞ q (univ ×ˢ endZone b δ)
  smooth_z : ContDiffOn ℝ ∞ z (univ ×ˢ endZone b δ)
  smooth_w : ContDiffOn ℝ ∞ w (univ ×ˢ endZone b δ)
  start : ∀ t ∈ endZone b δ, halfChartFrame ψ (q (0, t)) (z (0, t)) (w (0, t)) = T.arc i t
  keep : ∀ s, ∀ t ∈ endZone b δ, η ≤ endParam b t →
    halfChartFrame ψ (q (s, t)) (z (s, t)) (w (s, t)) = T.arc i t
  edge : ∀ s, q (s, endTime b) 0 = 0
  interior : ∀ s, ∀ t ∈ endZone b δ, 0 < endParam b t → 0 < q (s, t) 0
  injOn : ∀ s, InjOn (fun t => q (s, t) 0) (endZone b δ)
  height_mem : ∀ s, ∀ t ∈ endZone b δ, z (s, t) ∈ Ioo (0 : ℝ) 1
  det : ∀ s, ∀ t ∈ endZone b δ,
    derivWithin (fun u => q (s, u) 0) (endZone b δ) t * (w (s, t)).2 -
      derivWithin (fun u => z (s, u)) (endZone b δ) t * (w (s, t)).1 0 ≠ 0
  vertical : ∀ s, (w (s, endTime b)).1 = 0 ∧ 0 < (w (s, endTime b)).2
  avoid_arc : ∀ s, ∀ t ∈ endZone b δ, endParam b t < η → ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
    (j = i → δ ≤ endParam b u) →
    (halfChartFrame ψ (q (s, t)) (z (s, t)) (w (s, t))).proj ≠ (T.arc j u).proj
  avoid_loop : ∀ s, ∀ t ∈ endZone b δ, endParam b t < η → ∀ j u,
    (halfChartFrame ψ (q (s, t)) (z (s, t)) (w (s, t))).proj ≠ (T.loop j u).proj
  heights : ∀ s (r : T.End), r ≠ (i, b) →
    SameBoundaryEdge (ψ (halfPlanePoint 0)) (T.endPoint r).proj.1 →
    z (s, endTime b) ≠ (T.endPoint r).height

namespace IsEndReshaping

variable {T : Tangle F} {ψ : EuclideanHalfSpace 2 → F} {i : Fin T.numArcs} {b : Bool} {η δ : ℝ}
  {q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}
  {w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (h : IsEndReshaping T ψ i b η δ q z w)

include h in
lemma endTime_mem_zone : endTime b ∈ endZone b δ :=
  ⟨endTime_mem b, by rw [endParam_endTime]; exact h.eta_pos.trans h.eta_lt⟩

include h in
lemma q_nonneg (s : ℝ) {t : ℝ} (ht : t ∈ endZone b δ) : 0 ≤ q (s, t) 0 := by
  rcases eq_or_lt_of_le (endParam_nonneg (b := b) ht.1) with h0 | h0
  · rw [eq_endTime_of_endParam_eq_zero h0.symm, h.edge]
  · exact (h.interior s t ht h0).le

include h in
lemma derivWithin_euclidean_apply (s : ℝ) {t : ℝ} (ht : t ∈ endZone b δ) :
    derivWithin (fun u => q (s, u) 0) (endZone b δ) t =
      derivWithin (fun u => q (s, u)) (endZone b δ) t 0 := by
  have hq := ((h.smooth_q.comp ((contDiff_const (c := s)).prodMk contDiff_id).contDiffOn
    (t := univ ×ˢ endZone b δ) (fun u hu => ⟨trivial, hu⟩)).differentiableOn (by simp) t ht
    ).hasDerivWithinAt
  refine HasDerivWithinAt.derivWithin
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hq) ?_
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht.1
  exact hu.mono_nhds (le_inf inf_le_left (le_principal_iff.2 (endZone_mem_nhdsWithin ht.2)))

/-- The arcs at the stage `s`. -/
def arc (_h : IsEndReshaping T ψ i b η δ q z w) (s : ℝ) (j : Fin T.numArcs) (t : ℝ) :
    FramedPoint F :=
  if j = i ∧ endParam b t < δ then halfChartFrame ψ (q (s, t)) (z (s, t)) (w (s, t)) else T.arc j t

lemma arc_pos (s : ℝ) {t : ℝ} (ht : endParam b t < δ) :
    h.arc s i t = halfChartFrame ψ (q (s, t)) (z (s, t)) (w (s, t)) := if_pos ⟨rfl, ht⟩

lemma arc_eq (s : ℝ) {j : Fin T.numArcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hj : j = i → η ≤ endParam b t) : h.arc s j t = T.arc j t := by
  unfold arc
  split_ifs with hc
  · obtain ⟨rfl, hlt⟩ := hc
    exact h.keep s t ⟨ht, hlt⟩ (hj rfl)
  · rfl

lemma arc_cases (s : ℝ) (j : Fin T.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (j = i ∧ t ∈ endZone b δ ∧ endParam b t < η ∧
      h.arc s j t = halfChartFrame ψ (q (s, t)) (z (s, t)) (w (s, t))) ∨
      h.arc s j t = T.arc j t := by
  by_cases hc : j = i ∧ endParam b t < η
  · obtain ⟨rfl, hlt⟩ := hc
    exact .inl ⟨rfl, ⟨ht, hlt.trans h.eta_lt⟩, hlt, h.arc_pos s (hlt.trans h.eta_lt)⟩
  · exact .inr (h.arc_eq s ht fun hj => not_lt.1 fun hlt => hc ⟨hj, hlt⟩)

lemma contMDiffOn_arc (hψ : IsPositiveHalfPlaneChart o ψ) (j : Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun p : ℝ × ℝ => h.arc p.1 j p.2)
      (univ ×ˢ Icc 0 1) := by
  have hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun p : ℝ × ℝ => T.arc j p.2)
      (univ ×ˢ Icc 0 1) :=
    (T.isTangleBand.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  intro p hp
  by_cases hc : j = i ∧ endParam b p.2 < δ
  · obtain ⟨rfl, hlt⟩ := hc
    have hC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun p : ℝ × ℝ => halfChartFrame ψ (q p) (z p) (w p)) (univ ×ˢ endZone b δ) :=
      ((isFreeColumn_empty F hψ).contMDiff_insertMap.contMDiff_tangentMap
        (by simp)).comp_contMDiffOn (contMDiffOn_halfPlaneFrame h.smooth_q h.smooth_z h.smooth_w
          fun u hu => h.q_nonneg u.1 hu.2)
    have hm : univ ×ˢ endZone b δ ∈ 𝓝[univ ×ˢ Icc 0 1] p := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt ((continuous_endParam b).comp continuous_snd) continuous_const).mem_nhds hlt)]
        with u hu hu'
      exact ⟨trivial, hu.2, hu'⟩
    refine ((hC p ⟨trivial, hp.2, hlt⟩).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq_of_mem
      ?_ hp
    filter_upwards [hm] with u hu
    exact h.arc_pos u.1 hu.2.2
  · refine (hT p hp).congr_of_eventuallyEq_of_mem ?_ hp
    by_cases hj : j = i
    · have hlt : η < endParam b p.2 := h.eta_lt.trans_le (not_lt.1 fun hl => hc ⟨hj, hl⟩)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const ((continuous_endParam b).comp continuous_snd)).mem_nhds hlt)]
        with u hu hu'
      exact h.arc_eq u.1 hu.2 fun _ => hu'.le
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact h.arc_eq u.1 hu.2 fun e => absurd e hj

lemma arcVelocity_arc (hψ : IsPositiveHalfPlaneChart o ψ) (s : ℝ) {t : ℝ}
    (ht : t ∈ endZone b δ) :
    arcVelocity (fun u => (h.arc s i u).proj) t =
      mfderiv thickeningModel thickeningModel (insertMap ψ (1 / 2) (1 / 2))
        (halfPlaneFrame (q (s, t)) (z (s, t)) (w (s, t))).proj
        (derivWithin (fun u => q (s, u)) (endZone b δ) t,
          derivWithin (fun u => z (s, u)) (endZone b δ) t) := by
  have hm : endZone b δ ∈ 𝓝[Icc 0 1] t := endZone_mem_nhdsWithin ht.2
  have hmaps : MapsTo (fun u => (s, u)) (endZone b δ) (univ ×ˢ endZone b δ) :=
    fun u hu => ⟨trivial, hu⟩
  have hq := ((h.smooth_q.comp ((contDiff_const (c := s)).prodMk contDiff_id).contDiffOn
      hmaps).differentiableOn
    (by simp) t ht).hasDerivWithinAt
  have hz := ((h.smooth_z.comp ((contDiff_const (c := s)).prodMk contDiff_id).contDiffOn
      hmaps).differentiableOn
    (by simp) t ht).hasDerivWithinAt
  have hp := hasMFDerivWithinAt_halfPlaneFrame (w := fun u => w (s, u)) ht
    (fun u hu => h.q_nonneg s hu) hq hz
  have hd := HasMFDerivAt.comp_hasMFDerivWithinAt t
    (((isFreeColumn_empty F hψ).contMDiff_insertMap.mdifferentiableAt (by simp)).hasMFDerivAt) hp
  have hd' : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => (h.arc s i u).proj) (Icc 0 1) t _ :=
    (hd.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin fun u hu =>
      congrArg (·.proj) (h.arc_pos s hu.2)) (congrArg (·.proj) (h.arc_pos s ht.2))
      ).mono_of_mem_nhdsWithin hm
  rw [arcVelocity, hd'.mfderivWithin (uniqueDiffOn_Icc zero_lt_one t ht.1).uniqueMDiffWithinAt]
  show mfderiv thickeningModel thickeningModel _ _ _ = _
  congr 1
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

lemma arcVelocity_arc_eq (s : ℝ) {j : Fin T.numArcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hj : j = i → η < endParam b t) :
    arcVelocity (fun u => (h.arc s j u).proj) t = arcVelocity (fun u => (T.arc j u).proj) t := by
  have he : (fun u => (h.arc s j u).proj) =ᶠ[𝓝[Icc 0 1] t] fun u => (T.arc j u).proj := by
    by_cases e : j = i
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (continuous_endParam b)).mem_nhds (hj e))] with u hu hu'
      exact congrArg (·.proj) (h.arc_eq s hu fun _ => hu'.le)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact congrArg (·.proj) (h.arc_eq s hu fun e' => absurd e' e)
  simp only [arcVelocity, he.mfderivWithin_eq (he.self_of_nhdsWithin ht)]
  rfl

lemma isTangleBand (hψ : IsPositiveHalfPlaneChart o ψ) (s : ℝ) :
    IsTangleBand T.loop (h.arc s) := by
  have hb := T.isTangleBand
  have hI := isFreeColumn_empty F hψ
  have hbd : SameBoundaryEdge (ψ (halfPlanePoint 0))
      (halfChartFrame ψ (q (s, endTime b)) (z (s, endTime b)) (w (s, endTime b))).proj.1 := by
    rw [proj_halfChartFrame]
    exact hψ.sameBoundaryEdge (by simp [halfPlanePoint])
      (by rw [val_planeCoords_of_nonneg (h.edge s).ge, h.edge])
  have hend : ∀ r : Fin T.numArcs × Bool,
      (r = (i, b) ∧ h.arc s r.1 (endTime r.2) =
        halfChartFrame ψ (q (s, endTime b)) (z (s, endTime b)) (w (s, endTime b))) ∨
      (r ≠ (i, b) ∧ h.arc s r.1 (endTime r.2) = T.arc r.1 (endTime r.2)) := fun r => by
    by_cases hr : r = (i, b)
    · subst hr
      exact .inl ⟨rfl, h.arc_pos s h.endTime_mem_zone.2⟩
    · refine .inr ⟨hr, h.arc_eq s (endTime_mem r.2) fun e => ?_⟩
      have hb' : r.2 = !b := Bool.eq_not_iff.2 fun e' => hr (Prod.ext e e')
      rw [hb', endParam_endTime_not]
      linarith [h.eta_lt, h.delta_le]
  refine
    { loops := hb.loops
      smooth := fun j => (h.contMDiffOn_arc hψ j).comp
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun u hu => ⟨trivial, hu⟩
      injective := fun j k u hu v hv e => ?_
      disjoint := fun j k u v hv => ?_
      loop_height := hb.loop_height
      arc_height := fun j t ht => ?_
      loop_interior := hb.loop_interior
      arc_interior := fun j t ht => ?_
      end_boundary := fun j c => ?_
      transverse := fun j c => ?_
      independent := fun j t ht => ?_
      vertical := fun j c => ?_
      heights_ne := fun r r' hne he => ?_ }
  · rcases h.arc_cases s j hu with ⟨rfl, hu', hlu, eu⟩ | eu <;>
      rcases h.arc_cases s k hv with ⟨rfl, hv', hlv, ev⟩ | ev <;> rw [eu, ev] at e
    · refine ⟨rfl, h.injOn s hu' hv' ?_⟩
      simp only [proj_halfChartFrame, Prod.mk.injEq] at e
      have := congrArg (fun p : EuclideanHalfSpace 2 => p.1) (hψ.1.injective e.1)
      rw [val_planeCoords_of_nonneg (h.q_nonneg s hu'),
        val_planeCoords_of_nonneg (h.q_nonneg s hv')] at this
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) this
    · by_cases hk : k = j ∧ endParam b v < δ
      · obtain ⟨rfl, hvδ⟩ := hk
        refine ⟨rfl, h.injOn s hu' ⟨hv, hvδ⟩ ?_⟩
        rw [← ev, h.arc_pos s hvδ] at e
        simp only [proj_halfChartFrame, Prod.mk.injEq] at e
        have := congrArg (fun p : EuclideanHalfSpace 2 => p.1) (hψ.1.injective e.1)
        rw [val_planeCoords_of_nonneg (h.q_nonneg s hu'),
          val_planeCoords_of_nonneg (h.q_nonneg s ⟨hv, hvδ⟩)] at this
        exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) this
      · exact absurd e (h.avoid_arc s u hu' hlu k v hv fun hkj => not_lt.1 fun hl => hk ⟨hkj, hl⟩)
    · by_cases hj : j = k ∧ endParam b u < δ
      · obtain ⟨rfl, huδ⟩ := hj
        refine ⟨rfl, h.injOn s ⟨hu, huδ⟩ hv' ?_⟩
        rw [← eu, h.arc_pos s huδ] at e
        simp only [proj_halfChartFrame, Prod.mk.injEq] at e
        have := congrArg (fun p : EuclideanHalfSpace 2 => p.1) (hψ.1.injective e.1)
        rw [val_planeCoords_of_nonneg (h.q_nonneg s hv'),
          val_planeCoords_of_nonneg (h.q_nonneg s ⟨hu, huδ⟩)] at this
        exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) this
      · exact absurd e.symm
          (h.avoid_arc s v hv' hlv j u hu fun hjk => not_lt.1 fun hl => hj ⟨hjk, hl⟩)
    · exact hb.injective j k u hu v hv e
  · rcases h.arc_cases s k hv with ⟨rfl, hv', hlv, ev⟩ | ev <;> rw [ev]
    · exact (h.avoid_loop s v hv' hlv j u).symm
    · exact hb.disjoint j k u v hv
  · rcases h.arc_cases s j ht with ⟨rfl, ht', -, e⟩ | e <;> rw [e]
    · show (halfChartFrame ψ _ _ _).proj.2 ∈ _
      rw [proj_halfChartFrame]
      exact h.height_mem s t ht'
    · exact hb.arc_height j t ht
  · rcases h.arc_cases s j (Ioo_subset_Icc_self ht) with ⟨rfl, ht', -, e⟩ | e <;> rw [e]
    · rw [proj_halfChartFrame]
      refine hψ.isInteriorPoint ((isInteriorPoint_halfPlane _).2 ?_)
      rw [val_planeCoords_of_nonneg (h.q_nonneg s ht')]
      refine h.interior s t ht' (lt_of_le_of_ne (endParam_nonneg ht'.1) fun h0 => ?_)
      rcases eq_endTime_of_endParam_eq_zero h0.symm with rfl
      cases b <;> simp [endTime] at ht
    · exact hb.arc_interior j t ht
  · rcases hend (j, c) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact (connectedComponentIn_subset ((𝓡∂ 2).boundary F) _ hbd)
    · exact hb.end_boundary j c
  · rcases hend (j, c) with ⟨hjc, e⟩ | ⟨hne, -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjc
      rw [h.arcVelocity_arc hψ s h.endTime_mem_zone, hI.mfderiv_insertMap]
      refine hψ.apply_zero_ne_zero ?_ ?_
      · exact (isBoundaryPoint_halfPlane _).2
          (by rw [halfPlaneFrame, val_planeCoords_of_nonneg (h.edge s).ge, h.edge])
      · intro h0
        refine h.det s _ h.endTime_mem_zone ?_
        have hd : derivWithin (fun u => q (s, u) 0) (endZone c δ) (endTime c) =
            derivWithin (fun u => q (s, u)) (endZone c δ) (endTime c) 0 :=
          h.derivWithin_euclidean_apply s h.endTime_mem_zone
        have h0' : derivWithin (fun u => q (s, u)) (endZone c δ) (endTime c) 0 = 0 := h0
        rw [hd, (h.vertical s).1]
        simp [h0']
    · rw [h.arcVelocity_arc_eq s (endTime_mem c) fun e => ?_]
      · exact hb.transverse j c
      · have hc : c = !b := Bool.eq_not_iff.2 fun e' => hne (Prod.ext e e')
        rw [hc, endParam_endTime_not]
        linarith [h.eta_lt, h.delta_le]
  · by_cases hc : j = i ∧ endParam b t < δ
    · obtain ⟨rfl, hlt⟩ := hc
      rw [h.arcVelocity_arc hψ s ⟨ht, hlt⟩, h.arc_pos s hlt]
      refine LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1
        (linearIndependent_of_det (v := (derivWithin (fun u => q (s, u)) (endZone b δ) t,
          derivWithin (fun u => z (s, u)) (endZone b δ) t)) (w := w (s, t)) ?_) x y ?_
      · have := h.det s t ⟨ht, hlt⟩
        rwa [h.derivWithin_euclidean_apply s ⟨ht, hlt⟩] at this
      · have hinj : Injective (mfderiv thickeningModel thickeningModel
            (insertMap ψ (1 / 2) (1 / 2))
            (halfPlaneFrame (q (s, t)) (z (s, t)) (w (s, t))).proj) := fun v v' e => by
          obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1
            ((hI.mfderiv_insertMap _ v).symm.trans (e.trans (hI.mfderiv_insertMap _ v')))
          exact Prod.ext ((hψ.bijective_differential _).injective e₁) (by linarith)
        refine hinj ?_
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ y _)).trans
          (hxy.trans (map_zero _).symm))
    · have hj : j = i → η < endParam b t := fun e =>
        h.eta_lt.trans_le (not_lt.1 fun hl => hc ⟨e, hl⟩)
      rw [h.arcVelocity_arc_eq s ht hj, h.arc_eq s ht fun e => (hj e).le]
      exact hb.independent j t ht
  · rcases hend (j, c) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · refine ⟨(w (s, endTime b)).2, (h.vertical s).2, ?_⟩
      rw [vector_halfChartFrame hψ, (h.vertical s).1]
      exact Prod.ext (map_zero _) rfl
    · exact hb.vertical j c
  · rcases hend r with ⟨rfl, e⟩ | ⟨hr, e⟩ <;> rcases hend r' with ⟨rfl, e'⟩ | ⟨hr', e'⟩
    · exact absurd rfl hne
    all_goals rw [e, e'] at he ⊢
    · simp only [FramedPoint.height, proj_halfChartFrame] at he hbd ⊢
      refine h.heights s r' hr' ?_
      show _ ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq hbd]
      exact he
    · simp only [FramedPoint.height, proj_halfChartFrame] at he hbd ⊢
      refine (h.heights s r hr ?_).symm
      show _ ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq hbd, ← connectedComponentIn_eq he]
      exact mem_connectedComponentIn (hb.end_boundary r.1 r.2)
    · exact hb.heights_ne r r' hne he

/-- The reshaped tangle. -/
@[reducible] def reshaped (hψ : IsPositiveHalfPlaneChart o ψ) (s : ℝ) : Tangle F where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop := T.loop
  arc := h.arc s
  isTangleBand := h.isTangleBand hψ s

/-- The reshaping is an isotopy, for any signs. -/
theorem isIsotopic (hψ : IsPositiveHalfPlaneChart o ψ) (σ : T.End → ℤˣ) :
    StatedTangle.IsIsotopic (⟨T, σ⟩ : StatedTangle F) ⟨h.reshaped hψ 1, σ⟩ :=
  .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun j p => T.loop j p.2, fun j p => h.arc p.1 j p.2,
    fun j => (T.isTangleBand.loops.smooth j).comp contDiff_snd.contMDiff,
    h.contMDiffOn_arc hψ, h.isTangleBand hψ, fun _ _ => rfl,
    fun j t ht => by
      rcases h.arc_cases 0 j ht with ⟨rfl, ht', -, e⟩ | e
      · exact e.trans (h.start t ht')
      · exact e,
    fun _ _ => rfl, fun _ _ _ => rfl⟩, fun j c => by simp⟩

end IsEndReshaping

end Canon.Skein
