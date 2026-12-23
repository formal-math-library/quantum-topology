import Canon.Other.Proofs.Lemmas.Analysis.SlopeWithin
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Window
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftMap

/-!
# Slid curves

A curve that reaches marked points transversely becomes, after the slide, a curve that reaches
the edges transversely, smoothly also in families; the place of a new end depends only on the
marked point and on the direction of the curve there.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein.Shift

variable {S : MarkedSurface}

/-- The velocity of a curve read in a box. -/
lemma BoundaryBox.hasDerivWithinAt_coord {p : S.carrier} (B : BoundaryBox S p) {a : Bool}
    {c : ℝ → S.carrier} {t : ℝ} (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t)
    (ht : c t ∈ B.nbhd) :
    HasDerivWithinAt (fun u => B.coord (c u))
      (differential (𝓡∂ 2) (𝓡 2) B.coord (c t) (curveVelocityWithin S a c t)) (paramDomain a) t :=
          by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (differential (𝓡∂ 2) (𝓡 2) B.coord (c t)).comp
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t)
  have h : HasFDerivWithinAt (fun u => B.coord (c u)) L (paramDomain a) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (((B.contMDiffOn_coord.contMDiffAt (B.isOpen_nbhd.mem_nhds ht)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t hc.hasMFDerivWithinAt)
  exact h.hasDerivWithinAt

/-- The velocity of a curve run backwards. -/
lemma curveVelocityWithin_reverse {c : ℝ → S.carrier} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (1 - t)) :
    curveVelocityWithin S true (fun u => c (1 - u)) t =
      -curveVelocityWithin S true c (1 - t) := by
  have hr : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 1 - u) (Icc 0 1) t
      (-ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      ((hasFDerivWithinAt_id t _).const_sub 1)
  have h := (hc.hasMFDerivWithinAt.comp t hr fun u hu =>
    (⟨by linarith [hu.2], by linarith [hu.1]⟩ : (1 : ℝ) - u ∈ Icc (0 : ℝ) 1))
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => c (1 - u)) (Icc 0 1) t (1 : ℝ) = _
  rw [show (fun u => c (1 - u)) = c ∘ fun u : ℝ => 1 - u from rfl,
    h.mfderivWithin (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt]
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (1 - t) (-1 : ℝ) = _
  exact map_neg _ _

/-- The inward velocity at an end of a curve run backwards is that at the other end. -/
lemma endVelocity_reverse {c : ℝ → S.carrier} (b : Bool)
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (endParam (!b))) :
    endVelocity S (fun u => c (1 - u)) b = endVelocity S c (!b) := by
  have e : (1 : ℝ) - endParam b = endParam (!b) := by cases b <;> simp [endParam]
  have ht : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
  rw [endVelocity, endVelocity, curveVelocityWithin_reverse ht (by rwa [e]), e]
  cases b <;> simp

namespace ShiftBoxes

variable (B : ShiftBoxes S)

/-- The place on the edge before a marked point of an end with given inward velocity. -/
def edgePlace (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) : S.carrier :=
  (B.box p).point !₂[0, shiftAngle (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 1 /
    differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0)]

open Classical in
/-- The new place of an end of a curve. -/
def endShift (c : ℝ → S.carrier) (b : Bool) : S.carrier :=
  if h : c (endParam b) ∈ S.marked then B.edgePlace ⟨_, h⟩ (endVelocity S c b)
  else c (endParam b)

lemma endShift_eq {c : ℝ → S.carrier} {b : Bool} {p : S.marked} (h : c (endParam b) = p) :
    B.endShift c b = B.edgePlace p (endVelocity S c b) := by
  have hm : c (endParam b) ∈ S.marked := h ▸ p.2
  obtain rfl : (⟨_, hm⟩ : S.marked) = p := Subtype.ext h
  rw [endShift, dif_pos hm]

/-- A slid arc: the slide away from the ends, extended to the unit interval. -/
def slidePath (c : ℝ → S.carrier) (t : ℝ) : S.carrier :=
  if t ≤ 0 then B.endShift c false else if 1 ≤ t then B.endShift c true else B.slide (c t)

lemma slidePath_inner (c : ℝ → S.carrier) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    B.slidePath c t = B.slide (c t) := by
  rw [slidePath, if_neg ht.1.not_ge, if_neg ht.2.not_ge]

lemma slidePath_endParam (c : ℝ → S.carrier) (b : Bool) :
    B.slidePath c (endParam b) = B.endShift c b := by
  cases b <;> simp [slidePath, endParam]

lemma slidePath_reverse {c : ℝ → S.carrier}
    (hc : ∀ b, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (endParam b)) (t : ℝ) :
    B.slidePath (fun u => c (1 - u)) t = B.slidePath c (1 - t) := by
  have he : ∀ b, B.endShift (fun u => c (1 - u)) b = B.endShift c (!b) := fun b => by
    have e : (1 : ℝ) - endParam b = endParam (!b) := by cases b <;> simp [endParam]
    by_cases h : c (endParam (!b)) ∈ S.marked
    · rw [B.endShift_eq (p := ⟨_, h⟩) (by simp [e]), B.endShift_eq (p := ⟨_, h⟩) rfl,
        endVelocity_reverse b (hc _)]
    · rw [endShift, endShift, dif_neg h, dif_neg (by simpa [e] using h), e]
  rcases le_or_gt t 0 with h0 | h0
  · rw [slidePath, if_pos h0, he, slidePath, if_neg (by linarith), if_pos (by linarith)]
    rfl
  rcases le_or_gt 1 t with h1 | h1
  · rw [slidePath, if_neg h0.not_ge, if_pos h1, he, slidePath, if_pos (by linarith)]
    rfl
  · rw [B.slidePath_inner _ ⟨h0, h1⟩, B.slidePath_inner _ ⟨by linarith, by linarith⟩]

/-- Near its start at a marked point a slid curve is the germ of the shear. -/
theorem exists_slidePath_germ {p : S.marked} {c : ℝ × ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ c (univ ×ˢ Icc 0 1))
    (h0 : ∀ s, c (s, 0) = p) (hin : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, c (s, t) ∉ S.boundary)
    (ht : ∀ s, endVelocity S (fun t => c (s, t)) false 0 ≠ 0) (s₀ : ℝ) :
    ∃ (T : Set (ℝ × ℝ)) (w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      T ∈ 𝓝[univ ×ˢ Icc (0 : ℝ) 1] (s₀, 0) ∧ ContDiffOn ℝ ∞ w T ∧
      ∀ q ∈ T, 0 < w q 0 ∧
        B.slidePath (fun t => c (q.1, t)) q.2 = (B.box p).point (shiftGerm q.2 (w q)) ∧
        shiftGerm q.2 (w q) ∈ (B.box p).coord '' (B.box p).nbhd ∧
        c q ∈ (B.box p).nbhd ∧ (B.box p).coord (c q) = q.2 • w q := by
  set D : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  set K := B.box p
  have hD0 : ((s₀, 0) : ℝ × ℝ) ∈ D := ⟨mem_univ _, le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc.continuousOn _ hD0).preimage_mem_nhdsWithin (K.isOpen_nbhd.mem_nhds
      (by rw [h0]; exact K.mem_nbhd)))
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  set J := Metric.ball s₀ δ
  have hsub : J ×ˢ Ico (0 : ℝ) ε ⊆ D := fun q hq =>
    ⟨mem_univ _, hq.2.1, hq.2.2.le.trans (min_le_right _ _)⟩
  have hN : ∀ q ∈ J ×ˢ Ico (0 : ℝ) ε, c q ∈ K.nbhd := fun q hq => by
    refine hball ⟨?_, hsub hq⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hq.1, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.2.1]
    exact hq.2.2.trans_le (min_le_left _ _)
  have hf : ContDiffOn ℝ ∞ (fun q => K.coord (c q)) (J ×ˢ Ico (0 : ℝ) ε) :=
    contMDiffOn_iff_contDiffOn.1 (K.contMDiffOn_coord.comp (hc.mono hsub) hN)
  obtain ⟨g, hg, hgeq, hg0⟩ := exists_eq_smul_slope (convex_ball s₀ δ)
    Metric.isOpen_ball.uniqueDiffOn hε hf fun s _ => by rw [h0]; exact K.coord_self
  have hgd : ∀ s ∈ J, g (s, 0) = differential (𝓡∂ 2) (𝓡 2) K.coord p
      (endVelocity S (fun t => c (s, t)) false) := by
    intro s hs
    have hm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => c (s, t)) (Icc 0 1) 0 :=
      ((hc (s, 0) ⟨mem_univ _, le_rfl, zero_le_one⟩).mdifferentiableWithinAt (by simp)).comp 0
        ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp)
          |>.mdifferentiableAt.mdifferentiableWithinAt) fun t ht => ⟨mem_univ _, ht⟩
    have h := (K.hasDerivWithinAt_coord (a := true) (c := fun t => c (s, t)) (t := 0) hm
      (by rw [h0]; exact K.mem_nbhd)).mono (t := paramDomain true) (s := Ico (0 : ℝ) ε)
        fun t ht => ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
    rw [hg0 s hs, h.derivWithin (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩), h0]
    simp [endVelocity, endParam]
  have hpos : ∀ s ∈ J, 0 < g (s, 0) 0 := by
    intro s hs
    have hne : g (s, 0) 0 ≠ 0 := by
      rw [hgd s hs, ne_eq, K.differential_zero_iff K.mem_nbhd (B.mem_boundary p.2)]
      exact ht s
    refine lt_of_le_of_ne ?_ hne.symm
    have hcont : Tendsto (fun t => g (s, t) 0) (𝓝[Ioo 0 ε] 0) (𝓝 (g (s, 0) 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto _).comp ((hg.continuousOn (s, 0)
        ⟨hs, le_rfl, hε⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨((Continuous.prodMk_right s).tendsto' 0 (s, 0) rfl).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun t ht =>
              ⟨hs, Ioo_subset_Ico_self ht⟩⟩))
    have : (𝓝[Ioo (0 : ℝ) ε] 0).NeBot := left_nhdsWithin_Ioo_neBot hε
    refine ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have h := K.coord_nonneg _ (hN (s, t) ⟨hs, Ioo_subset_Ico_self ht⟩)
    rw [hgeq s hs t (Ioo_subset_Ico_self ht), PiLp.smul_apply, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right (by linarith [mul_comm t (g (s, t) 0)]) ht.1
  refine ⟨J ×ˢ Ico (0 : ℝ) ε ∩ {q | 0 < g q 0}, g, ?_, hg.mono inter_subset_left, ?_⟩
  · have hJ : J ×ˢ Ico (0 : ℝ) ε ∈ 𝓝[D] (s₀, 0) := by
      refine mem_nhdsWithin.2 ⟨J ×ˢ Iio ε, Metric.isOpen_ball.prod isOpen_Iio,
        ⟨Metric.mem_ball_self hδ, hε⟩, fun q hq => ⟨hq.1.1, hq.2.2.1, hq.1.2⟩⟩
    refine inter_mem hJ (nhdsWithin_le_iff.2 hJ ?_)
    exact ((PiLp.continuous_apply 2 _ 0).continuousAt.comp_continuousWithinAt
      (hg.continuousOn (s₀, 0) ⟨Metric.mem_ball_self hδ, le_rfl, hε⟩)).eventually
      (eventually_gt_nhds (hpos s₀ (Metric.mem_ball_self hδ)))
  rintro ⟨s, t⟩ ⟨⟨hs, htt⟩, hq⟩
  refine ⟨hq, ?_⟩
  have hct : K.coord (c (s, t)) = t • g (s, t) := hgeq s hs t htt
  rcases eq_or_lt_of_le htt.1 with rfl | htpos
  · have hmem : shiftGerm 0 (g (s, 0)) ∈ K.coord '' K.nbhd := by
      obtain ⟨h1, h2⟩ := shiftAngle_mem (g (s, 0) 1 / g (s, 0) 0)
      rw [shiftGerm_zero]
      refine K.mem_image _ (by simp) fun i => ?_
      fin_cases i
      · simp
      · simpa [abs_of_pos h1] using h2.le.trans (by norm_num)
    refine ⟨?_, hmem, hN _ ⟨hs, htt⟩, hct⟩
    have hs0 : B.slidePath (fun t => c (s, t)) 0 = B.endShift (fun t => c (s, t)) false := by
      simp [slidePath]
    rw [hs0, B.endShift_eq (p := p) (h0 s), shiftGerm_zero, edgePlace, ← hgd s hs]
  · have hb := hin s t ⟨htpos, htt.2.trans_le (min_le_right _ _)⟩
    have hmem := B.shiftPlane_mem_image (hN (s, t) ⟨hs, htt⟩) hb
    rw [hct, ← shiftGerm_eq htpos.ne'] at hmem
    refine ⟨?_, hmem, hN _ ⟨hs, htt⟩, hct⟩
    rw [B.slidePath_inner _ ⟨htpos, htt.2.trans_le (min_le_right _ _)⟩,
      B.slide_eq (hN (s, t) ⟨hs, htt⟩) hb, hct, shiftGerm_eq htpos.ne']

end ShiftBoxes

/-- A smooth family of arcs between marked points, transverse to the boundary at its ends and
inside the surface between them. -/
structure IsArcFamily (S : MarkedSurface) (c : ℝ × ℝ → S.carrier) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ c (univ ×ˢ Icc 0 1)
  end_marked : ∀ s b, c (s, endParam b) ∈ S.marked
  notMem_boundary : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, c (s, t) ∉ S.boundary
  transverse : ∀ s b, endVelocity S (fun t => c (s, t)) b 0 ≠ 0

namespace IsArcFamily

variable {c : ℝ × ℝ → S.carrier}

lemma mdifferentiableWithinAt (hc : IsArcFamily S c) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => c (s, t)) (Icc 0 1) t :=
  ((hc.contMDiffOn (s, t) ⟨mem_univ _, ht⟩).mdifferentiableWithinAt (by simp)).comp t
    ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp)
      |>.mdifferentiableAt.mdifferentiableWithinAt) fun _ ht => ⟨mem_univ _, ht⟩

lemma reverse (hc : IsArcFamily S c) : IsArcFamily S fun q => c (q.1, 1 - q.2) where
  contMDiffOn := hc.contMDiffOn.comp
    (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff.contMDiffOn
    fun q hq => ⟨mem_univ _, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  end_marked s b := by
    have e : (1 : ℝ) - endParam b = endParam (!b) := by cases b <;> simp [endParam]
    show c (s, 1 - endParam b) ∈ S.marked
    rw [e]
    exact hc.end_marked s _
  notMem_boundary s t ht := hc.notMem_boundary s (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  transverse s b := by
    show endVelocity S (fun t => (fun u => c (s, u)) (1 - t)) b 0 ≠ 0
    rw [endVelocity_reverse b (hc.mdifferentiableWithinAt s (by cases b <;> simp [endParam]))]
    exact hc.transverse s _

/-- The ends of such a family stay where they are. -/
lemma end_eq (hc : IsArcFamily S c) (b : Bool) (s : ℝ) :
    c (s, endParam b) = c (0, endParam b) := by
  refine isPreconnected_univ.constant_of_mapsTo (f := fun s => c (s, endParam b))
    (T := (S.marked : Set S.carrier)) S.marked.finite_toSet.isDiscrete ?_
    (fun s _ => hc.end_marked s b) (mem_univ s) (mem_univ 0)
  exact hc.contMDiffOn.continuousOn.comp (Continuous.prodMk_left _).continuousOn
    fun s _ => ⟨mem_univ _, by cases b <;> simp [endParam]⟩

end IsArcFamily

namespace ShiftBoxes

variable (B : ShiftBoxes S) {c : ℝ × ℝ → S.carrier}

/-- The coordinates of an inward velocity at a marked point point inwards. -/
lemma differential_endVelocity_pos (hc : IsArcFamily S c) (s : ℝ) (b : Bool) {p : S.marked}
    (hp : c (s, endParam b) = p) :
    0 < differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p
      (endVelocity S (fun t => c (s, t)) b) 0 := by
  suffices h : ∀ c, IsArcFamily S c → c (s, 0) = p → 0 < differential (𝓡∂ 2) (𝓡 2)
      (B.box p).coord p (endVelocity S (fun t => c (s, t)) false) 0 by
    cases b
    · exact h c hc hp
    · rw [show true = !false from rfl, ← endVelocity_reverse false
        (hc.mdifferentiableWithinAt s (by simp [endParam]))]
      exact h _ hc.reverse (by simpa [endParam] using hp)
  intro c hc hp
  obtain ⟨T, w, hT, hw, hTw⟩ := B.exists_slidePath_germ hc.contMDiffOn
    (fun s' => ((hc.end_eq false s').trans (hc.end_eq false s).symm).trans hp)
    hc.notMem_boundary (fun s => hc.transverse s false) s
  have hD : ((s, 0) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, le_rfl, zero_le_one⟩
  obtain ⟨hpos, -⟩ := hTw _ (mem_of_mem_nhdsWithin hD hT)
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, ((s, t) : ℝ × ℝ) ∈ T :=
    (((Continuous.prodMk_right s).continuousWithinAt (s := Icc 0 1) (x := 0)).tendsto_nhdsWithin
      fun t ht => (⟨mem_univ _, ht⟩ : ((s, t) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1)).eventually hT
  have hd := (B.box p).hasDerivWithinAt_coord (a := true) (c := fun t => c (s, t)) (t := 0)
    (hc.mdifferentiableWithinAt s ⟨le_rfl, zero_le_one⟩) (by rw [hp]; exact (B.box p).mem_nbhd)
  rw [hp] at hd
  have hv : endVelocity S (fun t => c (s, t)) false =
      curveVelocityWithin S true (fun t => c (s, t)) 0 := by simp [endVelocity, endParam]
  have hlim : Tendsto (fun t => w (s, t) 0) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (w (s, 0) 0)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto _).comp ((hw.continuousOn _ (mem_of_mem_nhdsWithin
      hD hT)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((Continuous.prodMk_right s).tendsto' 0 (s, 0) rfl).mono_left nhdsWithin_le_nhds,
          hev.filter_mono (nhdsWithin_mono _ sdiff_subset)⟩))
  have hslope := ((PiLp.continuous_apply 2 _ 0).tendsto _).comp
    (hasDerivWithinAt_iff_tendsto_slope.1 hd)
  have : (𝓝[Icc (0 : ℝ) 1 \ {0}] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (closure_mono
      (fun t (ht : t ∈ Ioc (0 : ℝ) 1) =>
        (⟨Ioc_subset_Icc_self ht, ht.1.ne'⟩ : t ∈ Icc (0 : ℝ) 1 \ {0}))
      (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩))
  rw [hv]
  refine lt_of_lt_of_eq hpos (tendsto_nhds_unique hlim (hslope.congr' ?_))
  filter_upwards [hev.filter_mono (nhdsWithin_mono _ sdiff_subset), self_mem_nhdsWithin]
    with t ht hne
  have hc0 := (hTw _ ht).2.2.2.2
  show slope (fun u => (B.box p).coord (c (s, u))) 0 t 0 = w (s, t) 0
  rw [slope_def_module, hp, (B.box p).coord_self, sub_zero, sub_zero, hc0, smul_smul,
    inv_mul_cancel₀ hne.2, one_smul]

/-- Slid arcs depend smoothly on the arcs. -/
theorem contMDiffOn_slidePath (hc : IsArcFamily S c) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => B.slidePath (fun t => c (q.1, t)) q.2)
      (univ ×ˢ Icc 0 1) := by
  have hstart : ∀ c, IsArcFamily S c → ∀ s, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q => B.slidePath (fun t => c (q.1, t)) q.2) (univ ×ˢ Icc 0 1) (s, (0 : ℝ)) := by
    intro c hc s
    obtain ⟨T, w, hT, hw, hTw⟩ := B.exists_slidePath_germ
      (p := ⟨c (0, 0), hc.end_marked 0 false⟩) hc.contMDiffOn (hc.end_eq false)
      hc.notMem_boundary (fun s => hc.transverse s false) s
    have hD : ((s, 0) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, le_rfl, zero_le_one⟩
    have h0 : ((s, 0) : ℝ × ℝ) ∈ T := mem_of_mem_nhdsWithin hD hT
    refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hT
    refine (((B.box _).contMDiffOn_point.comp
      (contDiffOn_shiftGerm.comp (contDiff_snd.contDiffOn.prodMk hw) fun q hq =>
        (hTw q hq).1.ne').contMDiffOn fun q hq => (hTw q hq).2.2.1) (s, 0) h0).congr
      (fun q hq => (hTw q hq).2.1) (hTw _ h0).2.1
  rintro ⟨s, t⟩ ⟨-, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact hstart c hc s
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · have h := ((hstart _ hc.reverse s).comp_of_eq (x := ((s, 1) : ℝ × ℝ))
      (f := fun q : ℝ × ℝ => (q.1, 1 - q.2)) (s := univ ×ˢ Icc (0 : ℝ) 1)
      (contDiff_fst.prodMk
        (contDiff_const.sub contDiff_snd)).contMDiff.contMDiffAt.contMDiffWithinAt
      (fun q hq => ⟨mem_univ _, by linarith [hq.2.2], by linarith [hq.2.1]⟩) (by simp))
    have e : ∀ q : ℝ × ℝ, B.slidePath (fun t => c (q.1, 1 - t)) (1 - q.2) =
        B.slidePath (fun t => c (q.1, t)) q.2 := fun q => by
      rw [B.slidePath_reverse (c := fun t => c (q.1, t))
        (fun b => hc.mdifferentiableWithinAt _ (by cases b <;> simp [endParam])), sub_sub_cancel]
    exact h.congr (fun q _ => (e q).symm) (e _).symm
  · have hmem : univ ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, h0, h1⟩
    refine (((B.contMDiffAt_slide (hc.notMem_boundary s t ⟨h0, h1⟩)).comp_contMDiffWithinAt _
      (hc.contMDiffOn (s, t) ⟨mem_univ _, ht⟩))).congr_of_eventuallyEq ?_
      (B.slidePath_inner _ ⟨h0, h1⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with q hq using B.slidePath_inner _ hq.2

lemma edgePlace_mem (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) :
    B.edgePlace p u ∈ (B.box p).nbhd ∧
      (B.box p).coord (B.edgePlace p u) = !₂[0, shiftAngle (differential (𝓡∂ 2) (𝓡 2)
        (B.box p).coord p u 1 / differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0)] := by
  refine (B.box p).point_mem ((B.box p).mem_image _ (by simp) fun i => ?_)
  obtain ⟨h1, h2⟩ := shiftAngle_mem (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 1 /
    differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0)
  fin_cases i
  · simp
  · simpa [abs_of_pos h1] using h2.le.trans (by norm_num)

lemma edgePlace_mem_boundary (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) :
    B.edgePlace p u ∈ S.boundary :=
  ((B.box p).coord_zero_iff _ (B.edgePlace_mem p u).1).1 (by rw [(B.edgePlace_mem p u).2]; simp)

lemma edgePlace_notMem_marked (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) :
    B.edgePlace p u ∉ S.marked := fun h => by
  have e := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
    ((B.edgePlace_mem p u).2.symm.trans (congrArg (B.box p).coord
      (B.eq_of_mem p _ h (B.edgePlace_mem p u).1)))
  simp [(B.box p).coord_self] at e
  exact (shiftAngle_mem _).1.ne' e

lemma endShift_mem (hc : IsArcFamily S c) (s : ℝ) (b : Bool) :
    B.slidePath (fun t => c (s, t)) (endParam b) ∈ S.boundary ∧
      B.slidePath (fun t => c (s, t)) (endParam b) ∉ S.marked := by
  rw [B.slidePath_endParam, B.endShift_eq (p := ⟨_, hc.end_marked s b⟩) rfl]
  exact ⟨B.edgePlace_mem_boundary _ _, B.edgePlace_notMem_marked _ _⟩

/-- Two new ends at one place come from one marked point and one direction. -/
theorem edgePlace_inj {p q : S.marked} {u w : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0)
    (hw : 0 < differential (𝓡∂ 2) (𝓡 2) (B.box q).coord q w 0)
    (h : B.edgePlace p u = B.edgePlace q w) : p = q ∧ ∃ r : ℝ, 0 < r ∧ u = r • w := by
  obtain rfl : p = q := B.eq_of_mem_nbhd (B.edgePlace_mem p u).1 (h ▸ (B.edgePlace_mem q w).1)
  refine ⟨rfl, ?_⟩
  set D := differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p
  have hs : D u 1 / D u 0 = D w 1 / D w 0 := by
    refine shiftAngle_strictMono.injective ?_
    have e := (B.edgePlace_mem p u).2.symm.trans
      ((congrArg (B.box p).coord h).trans (B.edgePlace_mem p w).2)
    simpa [D] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
  refine ⟨D u 0 / D w 0, div_pos hu hw, ?_⟩
  have hDinj : Function.Injective D := by
    intro a a' e
    by_contra hne
    obtain ⟨k, hk, hkf⟩ := exists_isPositiveFrame_iff (p : S.carrier)
    have key : ∀ z : EuclideanSpace ℝ (Fin 2),
        ¬0 < k * ((a - a') 0 * z 1 - z 0 * (a - a') 1) := fun z hz => by
      have := ((B.box p).isPositiveFrame_iff _ (B.box p).mem_nbhd (a - a') z).1 ((hkf _ _).2 hz)
      simp [D] at e
      simp [map_sub, e] at this
    have h' := key (k • !₂[-(a - a') 1, (a - a') 0])
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul] at h'
    refine h' ?_
    rcases not_and_or.1 (fun hz : (a - a') 0 = 0 ∧ (a - a') 1 = 0 => hne (sub_eq_zero.1 (by
      ext i; fin_cases i; exacts [hz.1, hz.2]))) with h0 | h1
    · nlinarith [mul_self_pos.2 (mul_ne_zero hk h0), sq_nonneg (k * (a - a') 1)]
    · nlinarith [mul_self_pos.2 (mul_ne_zero hk h1), sq_nonneg (k * (a - a') 0)]
  refine hDinj ?_
  rw [map_smul]
  ext i
  fin_cases i
  · simp [hw.ne']
  · show D u 1 = D u 0 / D w 0 * D w 1
    field_simp [hu.ne', hw.ne'] at hs ⊢
    linarith

/-- A slid arc leaves the edge transversely. -/
theorem slidePath_transverse (hc : IsArcFamily S c) (s : ℝ) (b : Bool) :
    curveVelocityWithin S true (B.slidePath fun t => c (s, t)) (endParam b) 0 ≠ 0 := by
  have hsmooth : ∀ c, IsArcFamily S c → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (B.slidePath fun t => c (s, t)) (Icc 0 1) t :=
    fun c hc t ht =>
      (((B.contMDiffOn_slidePath hc) (s, t) ⟨mem_univ _, ht⟩).mdifferentiableWithinAt
        (by simp)).comp t ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiable (n := ∞)
          (by simp) |>.mdifferentiableAt.mdifferentiableWithinAt) fun _ ht => ⟨mem_univ _, ht⟩
  suffices h : ∀ c, IsArcFamily S c →
      curveVelocityWithin S true (B.slidePath fun t => c (s, t)) 0 0 ≠ 0 by
    cases b
    · exact h c hc
    · have e : (fun t => B.slidePath (fun t => c (s, 1 - t)) t) =
          fun t => B.slidePath (fun t => c (s, t)) (1 - t) := funext fun t =>
        B.slidePath_reverse
          (fun b => hc.mdifferentiableWithinAt s (by cases b <;> simp [endParam])) t
      have h' := h _ hc.reverse
      rw [show (B.slidePath fun t => c (s, 1 - t)) =
          fun t => B.slidePath (fun t => c (s, t)) (1 - t)
        from e, curveVelocityWithin_reverse ⟨le_rfl, zero_le_one⟩
          (by simpa using hsmooth c hc ⟨zero_le_one, le_rfl⟩)] at h'
      simpa [endParam] using h'
  intro c hc
  set p : S.marked := ⟨c (s, endParam false), hc.end_marked s false⟩
  obtain ⟨T, w, hT, -, hTw⟩ := B.exists_slidePath_germ (p := p) hc.contMDiffOn
    (fun s' => (hc.end_eq false s').trans (hc.end_eq false s).symm) hc.notMem_boundary
    (fun s => hc.transverse s false) s
  have hD : ((s, 0) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, le_rfl, zero_le_one⟩
  have hD0 : ((s, 0) : ℝ × ℝ) ∈ T := mem_of_mem_nhdsWithin hD hT
  set γ := B.slidePath fun t => c (s, t)
  have hγ0 : γ 0 = B.edgePlace p (endVelocity S (fun t => c (s, t)) false) := by
    simpa [γ, slidePath] using B.endShift_eq (c := fun t => c (s, t)) (b := false) (p := p) rfl
  have hq : γ 0 ∈ (B.box p).nbhd := hγ0 ▸ (B.edgePlace_mem p _).1
  have h1 := (B.box p).hasDerivWithinAt_coord (a := true) (c := γ) (t := 0)
    (hsmooth c hc ⟨le_rfl, zero_le_one⟩) hq
  have h2 := (B.box p).hasDerivWithinAt_coord (a := true) (c := fun t => c (s, t)) (t := 0)
    (hc.mdifferentiableWithinAt s ⟨le_rfl, zero_le_one⟩) (B.box p).mem_nbhd
  have e1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt
    (0 : ℝ) h1
  have e2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt
    (0 : ℝ) h2
  have heq : ∀ q ∈ T, (B.box p).coord (B.slidePath (fun t => c (q.1, t)) q.2) 0 =
      (B.box p).coord (c q) 0 := fun q hq => by
    obtain ⟨-, hγq, him, -, hcq⟩ := hTw q hq
    rw [hγq, ((B.box p).point_mem him).2, hcq]
    rfl
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, ((s, t) : ℝ × ℝ) ∈ T :=
    (((Continuous.prodMk_right s).continuousWithinAt (s := Icc 0 1) (x := 0)).tendsto_nhdsWithin
      fun t ht => (⟨mem_univ _, ht⟩ : ((s, t) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1)).eventually hT
  have key : differential (𝓡∂ 2) (𝓡 2) (B.box p).coord (γ 0)
      (curveVelocityWithin S true γ 0) 0 = differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p
      (curveVelocityWithin S true (fun t => c (s, t)) 0) 0 :=
    (uniqueDiffOn_paramDomain true 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ e1
      (e2.congr_of_eventuallyEq (hev.mono fun t ht => heq _ ht) (heq _ hD0))
  have hne : differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p
      (curveVelocityWithin S true (fun t => c (s, t)) 0) 0 ≠ 0 := by
    rw [ne_eq, (B.box p).differential_zero_iff (B.box p).mem_nbhd (B.mem_boundary p.2)]
    simpa [endVelocity, endParam] using hc.transverse s false
  rw [← key, ne_eq, (B.box p).differential_zero_iff hq
    (hγ0 ▸ B.edgePlace_mem_boundary p _)] at hne
  exact hne

lemma injective_differential_slide {x : S.carrier} (hx : x ∉ S.boundary) :
    Function.Injective (differential (𝓡∂ 2) (𝓡∂ 2) B.slide x) := by
  obtain ⟨k, hk, hkf⟩ := exists_isPositiveFrame_iff x
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 k
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine injective_of_isPositiveFrame (x := B.slide x)
    (A := (differential (𝓡∂ 2) (𝓡∂ 2) B.slide x).toLinearMap)
    (u := e₀) (v := e₁) (fun z => ⟨z 0 / k, z 1, ?_⟩) ?_
  · ext i; fin_cases i <;> simp [e₀, e₁, hk]
  · exact (B.isPositiveFrame_slide hx e₀ e₁).2 ((hkf _ _).2 (by simp [e₀, e₁, hk]))

/-- The velocity of a slid curve inside the surface is the image of its velocity. -/
lemma curveVelocityWithin_slide {a : Bool} {γ : ℝ → S.carrier} {t : ℝ} (ht : t ∈ paramDomain a)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (paramDomain a) t) (hb : γ t ∉ S.boundary)
    {γ' : ℝ → S.carrier} (he : γ' =ᶠ[𝓝[paramDomain a] t] fun u => B.slide (γ u)) :
    curveVelocityWithin S a γ' t =
      differential (𝓡∂ 2) (𝓡∂ 2) B.slide (γ t) (curveVelocityWithin S a γ t) :=
  DFunLike.congr_fun ((((B.contMDiffAt_slide hb).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t hγ.hasMFDerivWithinAt).congr_of_eventuallyEq
      he (he.eq_of_nhdsWithin ht) |>.mfderivWithin
        (uniqueDiffOn_paramDomain a t ht).uniqueMDiffWithinAt) 1

end ShiftBoxes

end Canon.MarkedSurface
