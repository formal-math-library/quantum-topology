import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Exchange
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.GraphChart
import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Straight
import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Clearance
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.IncreasingStates
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Exchanging two equal ends of a vertically framed tangle

Two vertically framed tangles over one shadow, whose heights compare alike except at two ends with
equal signs, consecutive in height on their edge, differ in the stated skein algebra by the factor
`u^2` or its inverse.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.mk_eq_smul_of_exchange`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

namespace Tangle

/-- Parameters with one point have one framed point. -/
lemma pointAt_eq_of_band {T : Tangle F} {loop : Fin T.numLoops → ℝ → FramedPoint F}
    {arc : Fin T.numArcs → ℝ → FramedPoint F} (hb : IsTangleBand loop arc) {x y : T.Param}
    (h : (T.pointAt x).proj = (T.pointAt y).proj) :
    (⟨T.numLoops, T.numArcs, loop, arc, hb⟩ : Tangle F).pointAt x =
      (⟨T.numLoops, T.numArcs, loop, arc, hb⟩ : Tangle F).pointAt y := by
  rcases x with ⟨i, s⟩ | ⟨i, s, hs⟩ <;> rcases y with ⟨j, t⟩ | ⟨j, t, ht⟩
  · obtain ⟨rfl, k, rfl⟩ := T.isTangleBand.loops.injective i j s t h
    simpa [pointAt] using ((hb.loops.periodic i).int_mul k s).symm
  · exact absurd h (T.isTangleBand.disjoint i j s t ht)
  · exact absurd h.symm (T.isTangleBand.disjoint j i t s hs)
  · obtain ⟨rfl, rfl⟩ := T.isTangleBand.injective i j s hs t ht h
    rfl

/-- A parameter over the boundary is that of an end. -/
lemma exists_endParam_eq {T : Tangle F} (x : T.Param)
    (h : (𝓡∂ 2).IsBoundaryPoint (T.pointAt x).proj.1) : ∃ z, x = T.endParam z := by
  rcases x with ⟨i, s⟩ | ⟨i, s, hs⟩
  · exact absurd h (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (T.isTangleBand.loop_interior i s))
  · obtain ⟨b, rfl⟩ := T.mem_endTimes_of_boundary i hs h
    exact ⟨(i, b), rfl⟩

/-- An end whose shadow point belongs to no other parameter has near it a graph of its own over
the distance from the edge. -/
lemma exists_freeEndGraph [T2Space F] (hψ : IsPositiveHalfPlaneChart o ψ) (T : Tangle F)
    (p : T.End) {a : ℝ} (ha : (T.endPoint p).proj.1 = ψ (planeCoords 0 a))
    (hiso : ∀ x, (T.pointAt x).proj.1 = (T.endPoint p).proj.1 → x = T.endParam p) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 3), ∃ X g : ℝ → ℝ, StrictMonoOn X (Icc 0 δ) ∧
      ContinuousOn X (Icc 0 δ) ∧ X 0 = 0 ∧ ContDiffOn ℝ ∞ g (Icc 0 (X δ)) ∧ g 0 = a ∧
      (∀ u ∈ Icc 0 δ, (T.arc p.1 (Skein.endParam p.2 u)).proj.1 = ψ (planeCoords (X u) (g (X u)))) ∧
      ∀ t : Icc (0 : ℝ) 1, Skein.endParam p.2 t ≤ δ → ∀ y,
        (T.pointAt y).proj.1 = (T.arc p.1 t).proj.1 → y = .inr (p.1, t) := by
  obtain ⟨δ₀, hδ₀, X, g, hX, hXc, hX0, hg, hg0, hgraph⟩ := exists_endGraph hψ T p ha
  set δ₁ := min δ₀ (1 / 3)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀.1 (by norm_num)
  set J : Fin T.numArcs → Set ℝ := fun j => {t | j = p.1 → δ₁ ≤ Skein.endParam p.2 t}
  set K : Set F := (⋃ j, Prod.fst '' T.componentImage (.inl j)) ∪
    ⋃ j, (fun t => (T.arc j t).proj.1) '' (Icc 0 1 ∩ J j)
  have hJ : ∀ j, IsClosed (J j) := fun j => by
    by_cases hj : j = p.1
    · simp only [J, hj, forall_true_left]
      exact isClosed_le continuous_const (continuous_endParam p.2)
    · simp [J, hj]
  have hK : IsClosed K := by
    refine ((isCompact_iUnion fun j => ?_).union (isCompact_iUnion fun j => ?_)).isClosed
    · refine IsCompact.image ?_ continuous_fst
      exact T.closedPart.isCompact_range_curve j
    · exact (isCompact_Icc.inter_right (hJ j)).image_of_continuousOn
        ((continuous_fst.comp_continuousOn (T.contMDiffOn_arcCurve j).continuousOn).mono
          inter_subset_left)
  have hnot : (T.arc p.1 (Skein.endParam p.2 0)).proj.1 ∉ K := by
    rw [Skein.endParam_zero]
    rintro (h | h)
    · obtain ⟨j, _, ⟨t, rfl⟩, e⟩ := mem_iUnion.1 h
      simpa [Tangle.endParam] using hiso (.inl (j, t)) e
    · obtain ⟨j, t, ⟨ht, hj⟩, e⟩ := mem_iUnion.1 h
      have := hiso (.inr (j, ⟨t, ht⟩)) e
      simp only [Tangle.endParam, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have := hj rfl
      rw [endParam_endTime] at this
      linarith
  have hc : ContinuousOn (fun u => (T.arc p.1 (Skein.endParam p.2 u)).proj.1) (Icc 0 1) :=
    (continuous_fst.comp_continuousOn (T.contMDiffOn_arcCurve p.1).continuousOn).comp
      (continuous_endParam p.2).continuousOn fun u hu => endParam_mem hu
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds hnot))
  set δ := min (δ₁ / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hr)
  have hδδ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hδ₀' : δ ≤ δ₀ := hδδ₁.le.trans (min_le_left _ _)
  have hsub : Icc 0 δ ⊆ Icc 0 δ₀ := Icc_subset_Icc le_rfl hδ₀'
  refine ⟨δ, ⟨hδ, hδδ₁.le.trans (min_le_right _ _)⟩, X, g, hX.mono hsub, hXc.mono hsub, hX0,
    hg.mono (Icc_subset_Icc le_rfl (hX.monotoneOn ⟨hδ.le, hδ₀'⟩ ⟨hδ₀.1.le, le_rfl⟩ hδ₀')), hg0,
    fun u hu => hgraph u (hsub hu), fun t ht y e => ?_⟩
  set u := Skein.endParam p.2 (t : ℝ) with hu'
  have hu0 : 0 ≤ u := endParam_nonneg t.2
  have hnK : (T.arc p.1 t).proj.1 ∉ K := by
    have h := hball (a := u) ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu0]
      linarith [ht.trans (min_le_right (δ₁ / 2) (r / 2))],
      hu0, ht.trans (hδ₀'.trans hδ₀.2)⟩
    rwa [mem_preimage, hu', endParam_endParam] at h
  rcases y with ⟨j, s⟩ | ⟨j, s⟩
  · exact absurd (.inl (mem_iUnion.2 ⟨j, _, ⟨s, rfl⟩, e⟩)) hnK
  · have hj : ¬(j = p.1 → δ₁ ≤ Skein.endParam p.2 s) := fun hj =>
      hnK (.inr (mem_iUnion.2 ⟨j, s, ⟨s.2, hj⟩, e⟩))
    obtain ⟨rfl, hs⟩ : j = p.1 ∧ Skein.endParam p.2 s < δ₁ := by
      simpa [not_le] using hj
    have hs' : Skein.endParam p.2 s ∈ Icc 0 δ₀ :=
      ⟨endParam_nonneg s.2, hs.le.trans (min_le_left _ _)⟩
    have ht' : u ∈ Icc 0 δ₀ := ⟨hu0, ht.trans hδ₀'⟩
    have e1 : ψ (planeCoords (X u) (g (X u))) = (T.arc p.1 t).proj.1 := by
      rw [← hgraph u ht', hu', endParam_endParam]
    have e2 : ψ (planeCoords (X (Skein.endParam p.2 s)) (g (X (Skein.endParam p.2 s)))) =
        (T.arc p.1 s).proj.1 := by
      rw [← hgraph _ hs', endParam_endParam]
    have e3 := congrArg (fun q : EuclideanHalfSpace 2 => q.1 0)
      (hψ.1.injective (e2.trans (e.trans e1.symm)))
    simp only at e3
    rw [planeCoords_zero (hX0.symm.le.trans (hX.monotoneOn ⟨le_rfl, hδ₀.1.le⟩ hs' hs'.1)),
      planeCoords_zero (hX0.symm.le.trans (hX.monotoneOn ⟨le_rfl, hδ₀.1.le⟩ ht' ht'.1))] at e3
    have e4 := hX.injOn hs' ht' e3
    rw [hu'] at e4
    have e5 := congrArg (Skein.endParam p.2) e4
    rw [endParam_endParam, endParam_endParam] at e5
    exact congrArg _ (Prod.ext rfl (Subtype.ext e5))

/-- The weight which is one near the end `e` and zero away from it. -/
def endWeight {T : Tangle F} (e : T.End) (δ : ℝ) (j : Fin T.numArcs) (t : ℝ) : ℝ :=
  if j = e.1 then 1 - endStep δ (Skein.endParam e.2 t) else 0

lemma endWeight_mem {T : Tangle F} (e : T.End) (δ : ℝ) (j : Fin T.numArcs) (t : ℝ) :
    endWeight e δ j t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := endStep_mem δ (Skein.endParam e.2 t)
  unfold endWeight
  split_ifs
  · exact ⟨by linarith, by linarith⟩
  · simp

lemma contDiff_endWeight {T : Tangle F} (e : T.End) (δ : ℝ) (j : Fin T.numArcs) :
    ContDiff ℝ ∞ (endWeight e δ j) := by
  unfold endWeight
  split_ifs
  · refine contDiff_const.sub ((contDiff_endStep δ).comp ?_)
    cases e.2 <;> unfold Skein.endParam <;> simp only [cond_false, cond_true] <;> fun_prop
  · exact contDiff_const

lemma endWeight_eq_zero {T : Tangle F} (e : T.End) {δ : ℝ} (hδ : 0 < δ) {j : Fin T.numArcs}
    {t : ℝ} (h : j = e.1 → δ ≤ Skein.endParam e.2 t) : endWeight e δ j t = 0 := by
  unfold endWeight
  split_ifs with hj
  · rw [endStep_eq_one hδ (h hj), sub_self]
  · rfl

lemma endWeight_eq_one {T : Tangle F} (e : T.End) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (h : Skein.endParam e.2 t ≤ δ / 2) : endWeight e δ e.1 t = 1 := by
  rw [endWeight, if_pos rfl, endStep_eq_zero hδ h, sub_zero]

/-- A time near one end is not near another one. -/
lemma le_endParam_of_ne {T : Tangle F} {e e' : T.End} (hne : e ≠ e') {δ δ' : ℝ}
    (hδ : δ ≤ 1 / 3) (hδ' : δ' ≤ 1 / 3) {j : Fin T.numArcs} {t : ℝ} (hj : j = e.1)
    (ht : Skein.endParam e.2 t ≤ δ) (hj' : j = e'.1) : δ' ≤ Skein.endParam e'.2 t := by
  obtain ⟨i, b⟩ := e
  obtain ⟨i', b'⟩ := e'
  obtain rfl : i = i' := hj.symm.trans hj'
  cases b <;> cases b' <;> simp_all [Skein.endParam] <;> linarith

/-- Two parameters meet: they give different points with one shadow or over one edge. -/
def Meet (T : Tangle F) (x y : T.Param) : Prop :=
  (T.pointAt x).proj ≠ (T.pointAt y).proj ∧
    ((T.pointAt x).proj.1 = (T.pointAt y).proj.1 ∨
      SameBoundaryEdge (T.pointAt x).proj.1 (T.pointAt y).proj.1)

lemma Meet.symm {T : Tangle F} {x y : T.Param} (h : T.Meet x y) : T.Meet y x :=
  ⟨h.1.symm, h.2.imp Eq.symm SameBoundaryEdge.symm⟩

/-- A parameter over the boundary edge of another one is that of an end. -/
lemma exists_endParam_eq_of_edge {T : Tangle F} {x y : T.Param}
    (h : SameBoundaryEdge (T.pointAt x).proj.1 (T.pointAt y).proj.1) :
    ∃ z, x = T.endParam z :=
  T.exists_endParam_eq x (by
    by_contra hn
    have h' : (T.pointAt y).proj.1 ∈ connectedComponentIn
      ((𝓡∂ 2).boundary F) (T.pointAt x).proj.1 := h
    rw [connectedComponentIn_eq_empty (F := (𝓡∂ 2).boundary F) hn] at h'
    exact h')

end Tangle

lemma mul_pos_trans {a b c : ℝ} (h : 0 < a * b) (h' : 0 < b * c) : 0 < a * c :=
  pos_of_mul_pos_left (by
    rw [show a * c * (b * b) = a * b * (b * c) by ring]
    exact mul_pos h h') (mul_self_nonneg b)

lemma mul_sub_pos_of_notMem {a b l u h : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (h' : h ∉ Icc l u) : 0 < (a - h) * (b - h) := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h'
  rcases h' with h' | h'
  · exact mul_pos (by linarith [ha.1]) (by linarith [hb.1])
  · exact mul_pos_of_neg_of_neg (by linarith [ha.2]) (by linarith [hb.2])

/-- Two ends over the edge of a chart at the places `a < b`, consecutive in height with the higher
at `b`, whose shadow points belong to no other parameters, with a zone around each of them in which
the shadow is a graph of its own. -/
structure ExchangePair (o : ManifoldOrientation (𝓡∂ 2) F) (T : Tangle F) where
  /-- The chart. -/
  chart : EuclideanHalfSpace 2 → F
  /-- The place of the lower end. -/
  a : ℝ
  /-- The place of the higher end. -/
  b : ℝ
  /-- The lower end. -/
  p : T.End
  /-- The higher end. -/
  q : T.End
  /-- The length of the zone of the lower end. -/
  δp : ℝ
  /-- The distance from the edge in the zone of the lower end. -/
  Xp : ℝ → ℝ
  /-- The graph of the lower end. -/
  gp : ℝ → ℝ
  /-- The length of the zone of the higher end. -/
  δq : ℝ
  /-- The distance from the edge in the zone of the higher end. -/
  Xq : ℝ → ℝ
  /-- The graph of the higher end. -/
  gq : ℝ → ℝ
  chart_spec : IsPositiveHalfPlaneChart o chart
  lt_place : a < b
  lt_height : (T.endPoint p).height < (T.endPoint q).height
  same_edge : SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint q).proj.1
  proj_p : (T.endPoint p).proj.1 = chart (planeCoords 0 a)
  proj_q : (T.endPoint q).proj.1 = chart (planeCoords 0 b)
  gap : ∀ z, T.IsAbove p z → ¬T.IsAbove z q
  isolated_p : ∀ x, (T.pointAt x).proj.1 = (T.endPoint p).proj.1 → x = T.endParam p
  isolated_q : ∀ x, (T.pointAt x).proj.1 = (T.endPoint q).proj.1 → x = T.endParam q
  δp_mem : δp ∈ Ioc (0 : ℝ) (1 / 3)
  strictMono_p : StrictMonoOn Xp (Icc 0 δp)
  continuous_p : ContinuousOn Xp (Icc 0 δp)
  Xp_zero : Xp 0 = 0
  smooth_p : ContDiffOn ℝ ∞ gp (Icc 0 (Xp δp))
  gp_zero : gp 0 = a
  graph_p : ∀ u ∈ Icc 0 δp,
    (T.arc p.1 (endParam p.2 u)).proj.1 = chart (planeCoords (Xp u) (gp (Xp u)))
  free_p : ∀ t : Icc (0 : ℝ) 1, endParam p.2 t ≤ δp → ∀ y,
    (T.pointAt y).proj.1 = (T.arc p.1 t).proj.1 → y = .inr (p.1, t)
  δq_mem : δq ∈ Ioc (0 : ℝ) (1 / 3)
  strictMono_q : StrictMonoOn Xq (Icc 0 δq)
  continuous_q : ContinuousOn Xq (Icc 0 δq)
  Xq_zero : Xq 0 = 0
  smooth_q : ContDiffOn ℝ ∞ gq (Icc 0 (Xq δq))
  gq_zero : gq 0 = b
  graph_q : ∀ u ∈ Icc 0 δq,
    (T.arc q.1 (endParam q.2 u)).proj.1 = chart (planeCoords (Xq u) (gq (Xq u)))
  free_q : ∀ t : Icc (0 : ℝ) 1, endParam q.2 t ≤ δq → ∀ y,
    (T.pointAt y).proj.1 = (T.arc q.1 t).proj.1 → y = .inr (q.1, t)

namespace ExchangePair

variable {T : Tangle F} (D : ExchangePair o T)

/-- The middle of the two heights. -/
def center : ℝ := ((T.endPoint D.p).height + (T.endPoint D.q).height) / 2

/-- Half the difference of the two heights. -/
def radius : ℝ := ((T.endPoint D.q).height - (T.endPoint D.p).height) / 2

lemma radius_pos : 0 < D.radius := half_pos (sub_pos.2 D.lt_height)

lemma ne : D.p ≠ D.q := fun e => D.lt_height.ne (by rw [e])

lemma low_mem : D.center - D.radius / 4 ∈
    Icc (T.endPoint D.p).height (T.endPoint D.q).height := by
  constructor <;> simp only [center, radius] <;> linarith [D.lt_height]

lemma high_mem : D.center + D.radius / 4 ∈
    Icc (T.endPoint D.p).height (T.endPoint D.q).height := by
  constructor <;> simp only [center, radius] <;> linarith [D.lt_height]

lemma notMem_Icc {z : T.End} (hzp : z ≠ D.p) (hzq : z ≠ D.q)
    (he : SameBoundaryEdge (T.endPoint D.p).proj.1 (T.endPoint z).proj.1) :
    (T.endPoint z).height ∉ Icc (T.endPoint D.p).height (T.endPoint D.q).height := fun hm =>
  D.gap z ⟨he, lt_of_le_of_ne hm.1 fun e => T.isTangleBand.heights_ne D.p z hzp.symm he e⟩
    ⟨he.symm.trans D.same_edge, lt_of_le_of_ne hm.2 fun e =>
      T.isTangleBand.heights_ne z D.q hzq (he.symm.trans D.same_edge) e⟩

/-- In the zone of one of the two ends only the end itself meets another parameter. -/
lemma eq_endParam_of_free {e : T.End} {δ : ℝ} (hδ : δ ≤ 1 / 3)
    (hfree : ∀ t : Icc (0 : ℝ) 1, endParam e.2 t ≤ δ → ∀ y,
      (T.pointAt y).proj.1 = (T.arc e.1 t).proj.1 → y = .inr (e.1, t))
    {x y : T.Param} (hxy : T.Meet x y) {t : Icc (0 : ℝ) 1} (hx : x = .inr (e.1, t))
    (ht : endParam e.2 t ≤ δ) : x = T.endParam e := by
  subst hx
  rcases hxy.2 with h | h
  · refine absurd ?_ hxy.1
    rw [hfree t ht y h.symm]
  · obtain ⟨⟨i, b⟩, hz⟩ := Tangle.exists_endParam_eq_of_edge h
    simp only [Tangle.endParam, Sum.inr.injEq, Prod.mk.injEq] at hz
    obtain ⟨hi, rfl⟩ := hz
    obtain rfl : b = e.2 := by
      by_contra hb
      rw [Bool.eq_not_iff.2 hb] at ht
      change endParam e.2 (endTime (!e.2)) ≤ δ at ht
      rw [endParam_endTime_not] at ht
      linarith
    subst hi
    rfl

/-- A parameter other than the two ends that meets another one is outside the zones. -/
lemma le_of_meet {x y : T.Param} (hxy : T.Meet x y) (hxP : x ≠ T.endParam D.p)
    (hxQ : x ≠ T.endParam D.q) {j : Fin T.numArcs} {t : Icc (0 : ℝ) 1} (hx : x = .inr (j, t)) :
    (j = D.p.1 → D.δp ≤ endParam D.p.2 t) ∧ (j = D.q.1 → D.δq ≤ endParam D.q.2 t) :=
  ⟨fun e => (not_le.1 fun hl => hxP (eq_endParam_of_free D.δp_mem.2 D.free_p hxy (e ▸ hx) hl)).le,
    fun e => (not_le.1 fun hl => hxQ (eq_endParam_of_free D.δq_mem.2 D.free_q hxy (e ▸ hx) hl)).le⟩

/-- What meets one of the two ends is another end on their edge. -/
lemma exists_partner {x y : T.Param} (hxy : T.Meet x y)
    (hx : x = T.endParam D.p ∨ x = T.endParam D.q) (hyP : y ≠ T.endParam D.p)
    (hyQ : y ≠ T.endParam D.q) : ∃ z, z ≠ D.p ∧ z ≠ D.q ∧ y = T.endParam z ∧
      SameBoundaryEdge (T.endPoint D.p).proj.1 (T.endPoint z).proj.1 := by
  have he : SameBoundaryEdge (T.endPoint D.p).proj.1 (T.pointAt y).proj.1 := by
    rcases hx with rfl | rfl
    · exact hxy.2.resolve_left fun e => hyP (D.isolated_p y e.symm)
    · exact D.same_edge.trans (hxy.2.resolve_left fun e => hyQ (D.isolated_q y e.symm))
  obtain ⟨z, rfl⟩ := Tangle.exists_endParam_eq_of_edge (y := T.endParam D.p) he.symm
  exact ⟨z, fun e => hyP (by rw [e]), fun e => hyQ (by rw [e]), rfl, he⟩

/-- A sign rule for all meeting parameters follows from the rule at the two ends and that at the
others. -/
lemma mul_pos_of_cases {f g : T.Param → ℝ}
    (hPQ : 0 < (f (T.endParam D.p) - f (T.endParam D.q)) *
      (g (T.endParam D.p) - g (T.endParam D.q)))
    (hend : ∀ x y, T.Meet x y → x = T.endParam D.p ∨ x = T.endParam D.q →
      y ≠ T.endParam D.p → y ≠ T.endParam D.q → 0 < (f x - f y) * (g x - g y))
    (hrest : ∀ x y, T.Meet x y → x ≠ T.endParam D.p → x ≠ T.endParam D.q →
      y ≠ T.endParam D.p → y ≠ T.endParam D.q → 0 < (f x - f y) * (g x - g y))
    {x y : T.Param} (hxy : T.Meet x y) : 0 < (f x - f y) * (g x - g y) := by
  by_cases hy : y = T.endParam D.p ∨ y = T.endParam D.q
  · by_cases hx : x = T.endParam D.p ∨ x = T.endParam D.q
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.1
      · exact hPQ
      · linarith
      · exact absurd rfl hxy.1
    · push Not at hx
      have := hend y x hxy.symm hy hx.1 hx.2
      linarith
  · push Not at hy
    by_cases hx : x = T.endParam D.p ∨ x = T.endParam D.q
    · exact hend x y hxy hx hy.1 hy.2
    · push Not at hx
      exact hrest x y hxy hx.1 hx.2 hy.1 hy.2

/-- The heights with both ends brought to constant heights in their zones. -/
def height (j : Fin T.numArcs) (t : ℝ) : ℝ :=
  (T.arc j t).height +
    Tangle.endWeight D.p D.δp j t * (D.center - D.radius / 4 - (T.arc j t).height) +
    Tangle.endWeight D.q D.δq j t * (D.center + D.radius / 4 - (T.arc j t).height)

lemma height_eq {j : Fin T.numArcs} {t : ℝ} (h₁ : j = D.p.1 → D.δp ≤ endParam D.p.2 t)
    (h₂ : j = D.q.1 → D.δq ≤ endParam D.q.2 t) : D.height j t = (T.arc j t).height := by
  simp [height, Tangle.endWeight_eq_zero D.p D.δp_mem.1 h₁,
    Tangle.endWeight_eq_zero D.q D.δq_mem.1 h₂]

lemma height_p {t : ℝ} (ht : endParam D.p.2 t ≤ D.δp / 2) :
    D.height D.p.1 t = D.center - D.radius / 4 := by
  have h₂ := Tangle.endWeight_eq_zero D.q D.δq_mem.1 (t := t) fun e =>
    Tangle.le_endParam_of_ne D.ne D.δp_mem.2 D.δq_mem.2 rfl
      (ht.trans (by linarith [D.δp_mem.1])) e
  simp [height, h₂, Tangle.endWeight_eq_one D.p D.δp_mem.1 ht]

lemma height_q {t : ℝ} (ht : endParam D.q.2 t ≤ D.δq / 2) :
    D.height D.q.1 t = D.center + D.radius / 4 := by
  have h₁ := Tangle.endWeight_eq_zero D.p D.δp_mem.1 (t := t) fun e =>
    Tangle.le_endParam_of_ne D.ne.symm D.δq_mem.2 D.δp_mem.2 rfl
      (ht.trans (by linarith [D.δq_mem.1])) e
  simp [height, h₁, Tangle.endWeight_eq_one D.q D.δq_mem.1 ht]

lemma height_mem (j : Fin T.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.height j t ∈ Ioo (0 : ℝ) 1 := by
  have hh := T.isTangleBand.arc_height j t ht
  have hsub : Icc (T.endPoint D.p).height (T.endPoint D.q).height ⊆ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (T.isTangleBand.arc_height D.p.1 _ (endTime_mem D.p.2)).1
      (T.isTangleBand.arc_height D.q.1 _ (endTime_mem D.q.2)).2
  by_cases hjp : j = D.p.1 ∧ endParam D.p.2 t < D.δp
  · simp only [height, Tangle.endWeight_eq_zero D.q D.δq_mem.1 fun e =>
      Tangle.le_endParam_of_ne D.ne D.δp_mem.2 D.δq_mem.2 hjp.1 hjp.2.le e, zero_mul, add_zero]
    exact (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hh (hsub D.low_mem) (Tangle.endWeight_mem _ _ j t)
  · simp only [height, Tangle.endWeight_eq_zero D.p D.δp_mem.1 fun e =>
      not_lt.1 fun hl => hjp ⟨e, hl⟩, zero_mul, add_zero]
    exact (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hh (hsub D.high_mem)
      (Tangle.endWeight_mem _ _ j t)

/-- The heights of the parameters after the change. -/
def heightOf : T.Param → ℝ :=
  Sum.elim (fun a => (T.loop a.1 a.2).height) fun a => D.height a.1 a.2

lemma heightOf_p : D.heightOf (T.endParam D.p) = D.center - D.radius / 4 :=
  D.height_p (by rw [endParam_endTime]; linarith [D.δp_mem.1])

lemma heightOf_q : D.heightOf (T.endParam D.q) = D.center + D.radius / 4 :=
  D.height_q (by rw [endParam_endTime]; linarith [D.δq_mem.1])

lemma heightOf_eq {x y : T.Param} (hxy : T.Meet x y) (hxP : x ≠ T.endParam D.p)
    (hxQ : x ≠ T.endParam D.q) : D.heightOf x = (T.pointAt x).height := by
  rcases x with a | ⟨j, t⟩
  · rfl
  · obtain ⟨h₁, h₂⟩ := D.le_of_meet hxy hxP hxQ rfl
    exact D.height_eq h₁ h₂

lemma heightOf_end {z : T.End} (hzp : z ≠ D.p) (hzq : z ≠ D.q) :
    D.heightOf (T.endParam z) = (T.endPoint z).height :=
  D.height_eq
    (fun hj => Tangle.le_endParam_of_ne hzp (by norm_num : (0 : ℝ) ≤ 1 / 3) D.δp_mem.2 rfl
      (endParam_endTime z.2).le hj)
    fun hj => Tangle.le_endParam_of_ne hzq (by norm_num : (0 : ℝ) ≤ 1 / 3) D.δq_mem.2 rfl
      (endParam_endTime z.2).le hj

lemma mul_pos_heightOf {x y : T.Param} (hxy : T.Meet x y) :
    0 < ((T.pointAt x).height - (T.pointAt y).height) * (D.heightOf x - D.heightOf y) := by
  refine D.mul_pos_of_cases (f := fun x => (T.pointAt x).height) (g := D.heightOf) ?_
    (fun x y hxy hx hyP hyQ => ?_) (fun x y hxy hxP hxQ hyP hyQ => ?_) hxy
  · rw [D.heightOf_p, D.heightOf_q]
    exact mul_pos_of_neg_of_neg (sub_neg.2 D.lt_height) (by linarith [D.radius_pos])
  · rw [D.heightOf_eq hxy.symm hyP hyQ]
    obtain ⟨z, hzp, hzq, rfl, he⟩ := D.exists_partner hxy hx hyP hyQ
    have hm := D.notMem_Icc hzp hzq he
    rcases hx with rfl | rfl
    · rw [D.heightOf_p]
      exact mul_sub_pos_of_notMem ⟨le_rfl, D.lt_height.le⟩ D.low_mem hm
    · rw [D.heightOf_q]
      exact mul_sub_pos_of_notMem ⟨D.lt_height.le, le_rfl⟩ D.high_mem hm
  · rw [D.heightOf_eq hxy hxP hxQ, D.heightOf_eq hxy.symm hyP hyQ]
    refine mul_self_pos.2 (sub_ne_zero.2 fun e => ?_)
    rcases hxy.2 with h | h
    · exact hxy.1 (Prod.ext h e)
    · obtain ⟨z, rfl⟩ := Tangle.exists_endParam_eq_of_edge h
      obtain ⟨z', rfl⟩ := Tangle.exists_endParam_eq_of_edge h.symm
      exact T.isTangleBand.heights_ne z z' (fun e' => hxy.1 (by rw [e'])) h e

/-- The change of heights, with vectors of length the radius. -/
def heights : T.Heights where
  loopHeight i t := (T.loop i t).height
  loopLength _ _ := D.radius
  arcHeight := D.height
  arcLength _ _ := D.radius
  contDiff_loopHeight i := contMDiff_iff_contDiff.1
    (contMDiff_height.comp (T.isTangleBand.loops.smooth i))
  contDiff_loopLength _ := contDiff_const
  contDiffOn_arcHeight j := by
    have hh := contMDiffOn_iff_contDiffOn.1
      (contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth j))
    exact (hh.add ((Tangle.contDiff_endWeight D.p D.δp j).contDiffOn.mul
      (contDiffOn_const.sub hh))).add
      ((Tangle.contDiff_endWeight D.q D.δq j).contDiffOn.mul (contDiffOn_const.sub hh))
  contDiffOn_arcLength _ := contDiffOn_const
  periodic_loopHeight i t := by
    show (T.loop i (t + 1)).height = (T.loop i t).height
    rw [T.isTangleBand.loops.periodic i t]
  periodic_loopLength _ _ := rfl
  loopHeight_mem := T.isTangleBand.loop_height
  arcHeight_mem j _ ht := D.height_mem j ht
  loopLength_pos _ _ := D.radius_pos
  arcLength_pos _ _ _ := D.radius_pos
  mul_pos _ _ hxy hor := D.mul_pos_heightOf ⟨hxy, hor⟩

lemma pointAt_heights (hT : T.IsVertical) (x : T.Param) :
    (D.heights.tangle hT).pointAt x =
      vertPoint (T.pointAt x).proj.1 (D.heightOf x) D.radius := by
  rw [D.heights.pointAt_tangle hT x]
  rcases x with x | x <;> rfl

/-- The model of two strands with the higher at `y = 1/4`. -/
def model : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 1 ^ 2 = 1 / 16 ∧ x 2 = x 1}

/-- The lower end of the model. -/
def lowModel : EuclideanSpace ℝ (Fin 3) := !₂[0, -1 / 4, -(1 / 4)]

/-- The higher end of the model. -/
def highModel : EuclideanSpace ℝ (Fin 3) := !₂[0, 1 / 4, 1 / 4]

lemma lowModel_mem : lowModel ∈ model ∩ halfBox :=
  ⟨by constructor <;> simp [lowModel] <;> norm_num,
    by simp [lowModel], fun i => by fin_cases i <;> simp [lowModel] <;> norm_num⟩

lemma highModel_mem : highModel ∈ model ∩ halfBox :=
  ⟨by constructor <;> norm_num [highModel, Matrix.cons_val_two, Matrix.tail_cons],
    by simp [highModel], fun i => by fin_cases i <;> simp [highModel] <;> norm_num⟩

/-- With the new heights the two ends are straight strands in a column over which nothing else
lies. -/
theorem exists_column [T2Space F] (hT : T.IsVertical) (σ : T.End → ℤˣ)
    (hσ : σ D.p = σ D.q) :
    ∃ (ψ' : EuclideanHalfSpace 2 → F) (K : Set (FramedPoint F)) (E : Set ((F × ℝ) × ℤˣ)),
      IsPositiveHalfPlaneChart o ψ' ∧
      IsColumn (ψ' ∘ halfPlanePoint) halfBox D.center D.radius K ∧
      IsHeightGap (ψ' (halfPlanePoint 0)) D.center D.radius K ∧
      AgreesInColumn (ψ' ∘ halfPlanePoint) halfBox D.center D.radius K E model
        {(lowModel, σ D.p), (highModel, σ D.p)}
        (⟨D.heights.tangle hT, σ⟩ : StatedTangle F) ∧
      ((D.heights.tangle hT).endPoint D.p).proj =
        column (ψ' ∘ halfPlanePoint) D.center D.radius lowModel ∧
      ((D.heights.tangle hT).endPoint D.q).proj =
        column (ψ' ∘ halfPlanePoint) D.center D.radius highModel ∧
      (∀ j t, ((D.heights.tangle hT).loop j t).proj ∉
        column (ψ' ∘ halfPlanePoint) D.center D.radius '' halfBox) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (j = D.p.1 → D.δp ≤ endParam D.p.2 t) →
        (j = D.q.1 → D.δq ≤ endParam D.q.2 t) →
        ((D.heights.tangle hT).arc j t).proj ∉
          column (ψ' ∘ halfPlanePoint) D.center D.radius '' halfBox := by
  have hψ := D.chart_spec
  have hpt₁ := D.pointAt_heights hT
  set T₁ := D.heights.tangle hT with hT₁
  set J : Fin T.numArcs → Set ℝ := fun j => {t | (j = D.p.1 → D.δp / 2 ≤ endParam D.p.2 t) ∧
    (j = D.q.1 → D.δq / 2 ≤ endParam D.q.2 t)}
  have hJ : ∀ j, IsClosed (J j) := fun j => by
    have h : ∀ (e : T.End) (δ : ℝ), IsClosed {t : ℝ | j = e.1 → δ ≤ endParam e.2 t} :=
      fun e δ => by
        by_cases hj : j = e.1
        · simp only [hj, forall_true_left]
          exact isClosed_le continuous_const (continuous_endParam e.2)
        · simp [hj]
    exact (h D.p _).inter (h D.q _)
  obtain ⟨ε, hε, hclear⟩ := exists_clearance T₁ hψ (J := J) hJ
    (C := ((fun v => (!₂[0, v] : EuclideanSpace ℝ (Fin 2))) ''
      Icc ((D.a + D.b) / 2 - 2 * (D.b - D.a)) ((D.a + D.b) / 2 + 2 * (D.b - D.a))) ×ˢ
        Icc (T.endPoint D.p).height (T.endPoint D.q).height)
    ((isCompact_Icc.image (by fun_prop)).prod isCompact_Icc)
    (fun x hx => by obtain ⟨v, -, hv⟩ := hx.1; rw [← hv]; simp)
    (fun z hz x hx e => by
      have hzp : z ≠ D.p := fun e' => by
        have := hz.1 (congrArg Prod.fst e')
        rw [e', endParam_endTime] at this
        linarith [D.δp_mem.1]
      have hzq : z ≠ D.q := fun e' => by
        have := hz.2 (congrArg Prod.fst e')
        rw [e', endParam_endTime] at this
        linarith [D.δq_mem.1]
      have he : T₁.endPoint z =
          vertPoint (T.endPoint z).proj.1 (D.heightOf (T.endParam z)) D.radius :=
        hpt₁ (T.endParam z)
      rw [he, proj_vertPoint] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have hedge' : SameBoundaryEdge (T.endPoint D.p).proj.1 (T.endPoint z).proj.1 := by
        rw [D.proj_p, e₁]
        exact hψ.sameBoundaryEdge (planeCoords_zero le_rfl) (planeCoords_zero le_rfl)
      exact D.notMem_Icc hzp hzq hedge' (by rw [← D.heightOf_end hzp hzq, e₂]; exact hx.2))
  set lam := min (D.Xp (D.δp / 2)) (D.Xq (D.δq / 2))
  have hhalf : ∀ {δ : ℝ}, 0 < δ → δ / 2 ∈ Icc 0 δ := fun h => ⟨by linarith, by linarith⟩
  have hlamp : lam ≤ D.Xp D.δp := (min_le_left _ _).trans (D.strictMono_p.monotoneOn
    (hhalf D.δp_mem.1) ⟨D.δp_mem.1.le, le_rfl⟩ (by linarith [D.δp_mem.1]))
  have hlamq : lam ≤ D.Xq D.δq := (min_le_right _ _).trans (D.strictMono_q.monotoneOn
    (hhalf D.δq_mem.1) ⟨D.δq_mem.1.le, le_rfl⟩ (by linarith [D.δq_mem.1]))
  have hlam : 0 < lam := lt_min
    (D.Xp_zero.symm.le.trans_lt
      (D.strictMono_p ⟨le_rfl, D.δp_mem.1.le⟩ (hhalf D.δp_mem.1) (half_pos D.δp_mem.1)))
    (D.Xq_zero.symm.le.trans_lt
      (D.strictMono_q ⟨le_rfl, D.δq_mem.1.le⟩ (hhalf D.δq_mem.1) (half_pos D.δq_mem.1)))
  obtain ⟨ψ', ξ, hψ', hbox⟩ := exists_graphChart hψ D.lt_place hlam (half_pos hε)
    (D.smooth_p.mono (Icc_subset_Icc le_rfl hlamp)) (D.smooth_q.mono (Icc_subset_Icc le_rfl hlamq))
    D.gp_zero D.gq_zero
  set col := column (ψ' ∘ halfPlanePoint) D.center D.radius with hcol
  -- the strands are framed points
  have hshade : ∀ x ∈ model ∩ halfBox, ∃ y : T.Param, T₁.pointAt y =
      ⟨col x, ((0 : EuclideanSpace ℝ (Fin 2)), D.radius)⟩ := by
    rintro x ⟨⟨h1, h2⟩, hx0, -⟩
    obtain ⟨⟨hξ0, hξl⟩, -, Y, hY, -, hYp, hYq⟩ := hbox x hx0
    have hfind : ∀ (e : T.End) (δ : ℝ) (X g : ℝ → ℝ) (h : ℝ), δ ∈ Ioc (0 : ℝ) (1 / 3) →
        ContinuousOn X (Icc 0 δ) → X 0 = 0 → lam ≤ X (δ / 2) →
        (∀ u ∈ Icc 0 δ, (T.arc e.1 (endParam e.2 u)).proj.1 =
          D.chart (planeCoords (X u) (g (X u)))) →
        (∀ t, endParam e.2 t ≤ δ / 2 → D.height e.1 t = h) → Y = g (ξ (x 0)) →
        h = D.center + D.radius * x 2 →
        ∃ y : T.Param, T₁.pointAt y = ⟨col x, ((0 : EuclideanSpace ℝ (Fin 2)), D.radius)⟩ := by
      intro e δ X g h hδ hXc hX0 hle hg hH eY eh
      obtain ⟨v, hv, hvX⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ δ / 2 by linarith [hδ.1])
        (hXc.mono (Icc_subset_Icc le_rfl (hhalf hδ.1).2))
        (⟨hX0.symm ▸ hξ0, (hξl.le.trans (min_le_left _ _)).trans hle⟩ :
          ξ (x 0) ∈ Icc (X 0) (X (δ / 2)))
      have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, by linarith [hv.2, hδ.2]⟩
      refine ⟨.inr (e.1, ⟨endParam e.2 v, endParam_mem hv1⟩), ?_⟩
      rw [hpt₁]
      refine framedPoint_ext (Prod.ext ?_ ?_) rfl
      · show (T.arc e.1 (endParam e.2 v)).proj.1 = ψ' (halfPlanePoint x)
        rw [hg v ⟨hv.1, by linarith [hv.2, hδ.1]⟩, hvX, hY, eY]
      · show D.height e.1 (endParam e.2 v) = D.center + D.radius * x 2
        rw [hH _ (by rw [endParam_endParam]; exact hv.2), eh]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show x 1 ^ 2 = (1 / 4 : ℝ) ^ 2 by rw [h1]; norm_num) with
      e | e
    · exact hfind D.q D.δq D.Xq D.gq _ D.δq_mem D.continuous_q D.Xq_zero (min_le_right _ _)
        D.graph_q (fun t => D.height_q) (hYq e) (by rw [h2, e]; ring)
    · exact hfind D.p D.δp D.Xp D.gp _ D.δp_mem D.continuous_p D.Xp_zero (min_le_left _ _)
        D.graph_p (fun t => D.height_p) (hYp e) (by rw [h2, e]; ring)
  have hpiece : columnPiece (ψ' ∘ halfPlanePoint) D.center D.radius (model ∩ halfBox) ⊆
      T₁.support := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hshade x hx
    rw [← T₁.range_pointAt]
    exact ⟨y, hy⟩
  have hendP : (T₁.endPoint D.p).proj = col lowModel := by
    rw [show T₁.endPoint D.p = _ from hpt₁ (T.endParam D.p), proj_vertPoint, D.heightOf_p]
    obtain ⟨-, hξ, Y, hY, -, hYp, -⟩ := hbox lowModel (by simp [lowModel])
    refine Prod.ext ?_ (by simp [col, column, lowModel]; ring)
    show (T.endPoint D.p).proj.1 = ψ' (halfPlanePoint lowModel)
    rw [D.proj_p, hY, hYp (by simp [lowModel]; norm_num), hξ.2 (by simp [lowModel]), D.gp_zero]
  have hendQ : (T₁.endPoint D.q).proj = col highModel := by
    rw [show T₁.endPoint D.q = _ from hpt₁ (T.endParam D.q), proj_vertPoint, D.heightOf_q]
    obtain ⟨-, hξ, Y, hY, -, -, hYq⟩ := hbox highModel (by simp [highModel])
    refine Prod.ext ?_ (by simp [col, column, highModel]; ring)
    show (T.endPoint D.q).proj.1 = ψ' (halfPlanePoint highModel)
    rw [D.proj_q, hY, hYq (by simp [highModel]), hξ.2 (by simp [highModel]), D.gq_zero]
  -- nothing else lies over the box
  have hclear' : ∀ x ∈ halfBox, (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ J j → (T₁.arc j t).proj ≠ col x) ∧
      ∀ j t, (T₁.loop j t).proj ≠ col x := by
    rintro x ⟨hx0, hxi⟩
    obtain ⟨⟨hξ0, hξl⟩, -, Y, hY, hYe, -⟩ := hbox x hx0
    have h1 := abs_lt.1 (hxi 1)
    have h2 := abs_lt.1 (hxi 2)
    have hr := D.radius_pos
    have hcr : D.center - D.radius = (T.endPoint D.p).height ∧
        D.center + D.radius = (T.endPoint D.q).height := by
      constructor <;> simp only [center, radius] <;> ring
    have hab := sub_pos.2 D.lt_place
    obtain ⟨harc, hloop⟩ := hclear !₂[ξ (x 0), Y] (D.center + D.radius * x 2)
      ⟨(!₂[0, (D.a + D.b) / 2 + 2 * (D.b - D.a) * x 1], D.center + D.radius * x 2),
        ⟨⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩, by nlinarith, by nlinarith⟩, by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
          have hb1 : |ξ (x 0)| < ε / 2 := by
            rw [abs_of_nonneg hξ0]
            exact hξl.trans_le (min_le_right _ _)
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, sub_zero, Real.norm_eq_abs]
          nlinarith [abs_nonneg (ξ (x 0)),
            abs_nonneg (Y - ((D.a + D.b) / 2 + 2 * (D.b - D.a) * x 1))],
        by rw [dist_self]; exact hε⟩
    have e : col x = (D.chart (planeCoords ((!₂[ξ (x 0), Y] : EuclideanSpace ℝ (Fin 2)) 0)
        ((!₂[ξ (x 0), Y] : EuclideanSpace ℝ (Fin 2)) 1)), D.center + D.radius * x 2) := by
      simp [col, column, hY]
    exact ⟨fun j t ht htJ h => harc j t ht htJ (e ▸ h.symm),
      fun j t h => hloop j t (e ▸ h.symm)⟩
  have hnear : ∀ (e : T.End) (δ : ℝ) (X g : ℝ → ℝ) (y₀ h : ℝ), δ ∈ Ioc (0 : ℝ) (1 / 3) →
      StrictMonoOn X (Icc 0 δ) → X 0 = 0 →
      (∀ u ∈ Icc 0 δ, (T.arc e.1 (endParam e.2 u)).proj.1 =
        D.chart (planeCoords (X u) (g (X u)))) →
      (∀ t, endParam e.2 t ≤ δ / 2 → D.height e.1 t = h) → h = D.center + D.radius * y₀ →
      y₀ ^ 2 = 1 / 16 →
      (∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ x 0 → x 1 = y₀ →
        ψ' (halfPlanePoint x) = D.chart (planeCoords (ξ (x 0)) (g (ξ (x 0))))) →
      ∀ t : Icc (0 : ℝ) 1, endParam e.2 t ≤ δ / 2 → (T₁.arc e.1 t).proj ∈ col '' halfBox →
        T₁.arc e.1 t ∈
          columnPiece (ψ' ∘ halfPlanePoint) D.center D.radius (model ∩ halfBox) := by
    rintro e δ X g y₀ h hδ hXm hX0 hg hH hy₀ hsq hline t ht ⟨x, hx, ex⟩
    obtain ⟨⟨hξ0, -⟩, -, Y, hY, -⟩ := hbox x hx.1
    have hu : endParam e.2 (t : ℝ) ∈ Icc 0 δ := ⟨endParam_nonneg t.2, ht.trans (hhalf hδ.1).2⟩
    have epr : T₁.arc e.1 t = vertPoint (T.arc e.1 t).proj.1 (D.height e.1 t) D.radius :=
      hpt₁ (.inr (e.1, t))
    refine ⟨x, ⟨?_, hx⟩, ?_⟩
    · rw [epr, proj_vertPoint, hH t ht] at ex
      obtain ⟨ex1, ex2⟩ := Prod.mk.inj ex
      have hx2 : x 2 = y₀ := mul_left_cancel₀ D.radius_pos.ne' (by linarith)
      have hg' := hg _ hu
      rw [endParam_endParam] at hg'
      rw [comp_apply, hY, hg'] at ex1
      have hX' : 0 ≤ X (endParam e.2 t) :=
        hX0.symm.le.trans (hXm.monotoneOn ⟨le_rfl, hδ.1.le⟩ hu hu.1)
      have ec := hψ.1.injective ex1
      have e0 : ξ (x 0) = X (endParam e.2 t) := by
        have := congrArg (fun v : EuclideanHalfSpace 2 => v.1 0) ec
        simpa [planeCoords_zero hξ0, planeCoords_zero hX'] using this
      set x' : EuclideanSpace ℝ (Fin 3) := !₂[x 0, y₀, y₀] with hx'
      have e1 : ψ' (halfPlanePoint x') = ψ' (halfPlanePoint x) := by
        rw [hline x' (by simpa [x'] using hx.1) (by simp [x']), hY, ec]
        simp [x', e0]
      have e2 := congrArg (fun v : EuclideanHalfSpace 2 => v.1 1) (hψ'.1.injective e1)
      have hx1 : x 1 = y₀ := by simpa [halfPlanePoint, x'] using e2.symm
      exact ⟨by rw [hx1, hsq], by rw [hx1, hx2]⟩
    · exact framedPoint_ext ex (by rw [epr]; rfl)
  set K := T₁.support \ columnPiece (ψ' ∘ halfPlanePoint) D.center D.radius (model ∩ halfBox)
  have hKcol : Disjoint (Bundle.TotalSpace.proj '' K) (col '' halfBox) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨hk, hkp⟩, rfl⟩ ⟨x, hx, hxe⟩
    rw [← T₁.range_pointAt] at hk
    obtain ⟨⟨j, t⟩ | ⟨j, t⟩, rfl⟩ := hk
    · exact (hclear' x hx).2 j t hxe.symm
    · by_cases hjp : j = D.p.1 ∧ endParam D.p.2 (t : ℝ) < D.δp / 2
      · obtain ⟨rfl, hl⟩ := hjp
        exact hkp (hnear D.p D.δp D.Xp D.gp (-(1 / 4)) _ D.δp_mem D.strictMono_p D.Xp_zero
          D.graph_p (fun t => D.height_p) (by ring) (by norm_num)
          (fun x hx h => by
            obtain ⟨-, -, Y₀, hY₀, -, hYp, -⟩ := hbox x hx
            rw [hY₀, hYp h]) t hl.le ⟨x, hx, hxe⟩)
      by_cases hjq : j = D.q.1 ∧ endParam D.q.2 (t : ℝ) < D.δq / 2
      · obtain ⟨rfl, hl⟩ := hjq
        exact hkp (hnear D.q D.δq D.Xq D.gq (1 / 4) _ D.δq_mem D.strictMono_q D.Xq_zero
          D.graph_q (fun t => D.height_q) (by ring) (by norm_num)
          (fun x hx h => by
            obtain ⟨-, -, Y₀, hY₀, -, -, hYq⟩ := hbox x hx
            rw [hY₀, hYq h]) t hl.le ⟨x, hx, hxe⟩)
      exact (hclear' x hx).1 j t t.2 ⟨fun e => not_lt.1 fun hl => hjp ⟨e, hl⟩,
        fun e => not_lt.1 fun hl => hjq ⟨e, hl⟩⟩ hxe.symm
  have hin : ∀ (z : T.End) (x : EuclideanSpace ℝ (Fin 3)), x ∈ model ∩ halfBox →
      (T₁.endPoint z).proj = col x → T₁.endPoint z ∈
        columnPiece (ψ' ∘ halfPlanePoint) D.center D.radius (model ∩ halfBox) := fun z x hx e => by
    obtain ⟨y, hy⟩ := hshade x hx
    refine ⟨x, hx, ?_⟩
    show (⟨col x, _⟩ : FramedPoint F) = _
    rw [← hy]
    exact T₁.eq_of_mem_support (T₁.range_pointAt ▸ mem_range_self y) (T₁.endPoint_mem_support z)
      ((congrArg (·.proj) hy).trans e.symm)
  have hψ'0 : SameBoundaryEdge (ψ' (halfPlanePoint 0)) (T.endPoint D.p).proj.1 := by
    have e : (T₁.endPoint D.p).proj.1 = (T.endPoint D.p).proj.1 := by
      rw [show T₁.endPoint D.p = _ from hpt₁ (T.endParam D.p)]
      rfl
    rw [← e, hendP]
    exact hψ'.sameBoundaryEdge (by simp [halfPlanePoint]) (by simp [halfPlanePoint, lowModel])
  have hgap' : IsHeightGap (ψ' (halfPlanePoint 0)) D.center D.radius K := by
    rintro k ⟨hk, hkp⟩ he hm
    obtain ⟨z, rfl⟩ := T₁.exists_endPoint_of_mem_support hk
      (connectedComponentIn_subset ((𝓡∂ 2).boundary F) _ he)
    by_cases hzp : z = D.p
    · exact hkp (hzp ▸ hin _ _ lowModel_mem hendP)
    by_cases hzq : z = D.q
    · exact hkp (hzq ▸ hin _ _ highModel_mem hendQ)
    rw [show T₁.endPoint z = _ from hpt₁ (T.endParam z)] at he hm
    refine D.notMem_Icc hzp hzq (hψ'0.symm.trans he) ?_
    rw [height_vertPoint, D.heightOf_end hzp hzq] at hm
    simp only [center, radius] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  refine ⟨ψ', K, (fun z => ((T₁.endPoint z).proj, σ z)) '' {z | z ≠ D.p ∧ z ≠ D.q}, hψ',
    ⟨D.radius_pos, ?_, ?_, hKcol⟩, hgap', ⟨(sdiff_union_of_subset hpiece).symm, ?_⟩, hendP, hendQ,
    fun j t ⟨x, hx, e⟩ => (hclear' x hx).2 j t e.symm,
    fun j t ht h₁ h₂ ⟨x, hx, e⟩ => (hclear' x hx).1 j t ht
      ⟨fun hj => by linarith [h₁ hj, D.δp_mem.1], fun hj => by linarith [h₂ hj, D.δq_mem.1]⟩
      e.symm⟩
  · simp only [center, radius]
    linarith [(T.isTangleBand.arc_height D.p.1 _ (endTime_mem D.p.2)).1,
      show (T.endPoint D.p).height = (T.arc D.p.1 (endTime D.p.2)).height from rfl]
  · simp only [center, radius]
    linarith [(T.isTangleBand.arc_height D.q.1 _ (endTime_mem D.q.2)).2,
      show (T.endPoint D.q).height = (T.arc D.q.1 (endTime D.q.2)).height from rfl]
  rw [columnEnds, image_pair]
  show _ = _ ∪ ({(col lowModel, σ D.p), (col highModel, σ D.p)} : Set ((F × ℝ) × ℤˣ))
  rw [← hendP, ← hendQ]
  show range (fun z => ((T₁.endPoint z).proj, σ z)) = _
  ext v
  simp only [mem_range, mem_union, mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hzp : z = D.p
    · exact .inr (.inl (by rw [hzp]))
    by_cases hzq : z = D.q
    · exact .inr (.inr (by rw [hzq, hσ]))
    exact .inl ⟨z, ⟨hzp, hzq⟩, rfl⟩
  · rintro (⟨z, -, rfl⟩ | rfl | rfl)
    exacts [⟨z, rfl⟩, ⟨D.p, rfl⟩, ⟨D.q, by rw [hσ]⟩]

end ExchangePair

open StatedSkeinAlgebra (mk mk_congr)

/-- **Height exchange over one shadow.** Two ends with equal signs over the edge of a chart, at the
places `a < b`, consecutive in height with the higher at `b`, whose shadow points belong to no
other parameters: a tangle with the same shadow and the heights in the same order, except that
these two ends are exchanged, has the class multiplied by `u ^ 2`. -/
theorem StatedSkeinAlgebra.mk_eq_smul_of_exchange [T2Space F] {R : Type*} [CommRing R] {u : Rˣ}
    {α : StatedTangle F} (hα : α.toTangle.IsVertical)
    {loop : Fin α.numLoops → ℝ → FramedPoint F} {arc : Fin α.numArcs → ℝ → FramedPoint F}
    {hb : IsTangleBand loop arc}
    (hβ : (⟨α.numLoops, α.numArcs, loop, arc, hb⟩ : Tangle F).IsVertical)
    (hshadow : ∀ x : α.toTangle.Param,
      ((⟨α.numLoops, α.numArcs, loop, arc, hb⟩ : Tangle F).pointAt x).proj.1 =
        (α.toTangle.pointAt x).proj.1)
    (hψ : IsPositiveHalfPlaneChart o ψ) {a b : ℝ} (hab : a < b) {p q : α.End}
    (hp : (α.endPoint p).proj.1 = ψ (planeCoords 0 a))
    (hq : (α.endPoint q).proj.1 = ψ (planeCoords 0 b))
    (hlt : (α.endPoint p).height < (α.endPoint q).height)
    (hgap : ∀ z, α.toTangle.IsAbove p z → ¬α.toTangle.IsAbove z q)
    (hisop : ∀ x, (α.toTangle.pointAt x).proj.1 = (α.endPoint p).proj.1 →
      x = α.toTangle.endParam p)
    (hisoq : ∀ x, (α.toTangle.pointAt x).proj.1 = (α.endPoint q).proj.1 →
      x = α.toTangle.endParam q)
    (hswap : (arc q.1 (endTime q.2)).height < (arc p.1 (endTime p.2)).height)
    (hord : ∀ x y : α.toTangle.Param, (α.toTangle.pointAt x).proj ≠ (α.toTangle.pointAt y).proj →
      (α.toTangle.pointAt x).proj.1 = (α.toTangle.pointAt y).proj.1 ∨
        SameBoundaryEdge (α.toTangle.pointAt x).proj.1 (α.toTangle.pointAt y).proj.1 →
      ¬((x = α.toTangle.endParam p ∧ y = α.toTangle.endParam q) ∨
        (x = α.toTangle.endParam q ∧ y = α.toTangle.endParam p)) →
      0 < ((α.toTangle.pointAt x).height - (α.toTangle.pointAt y).height) *
        (((⟨α.numLoops, α.numArcs, loop, arc, hb⟩ : Tangle F).pointAt x).height -
          ((⟨α.numLoops, α.numArcs, loop, arc, hb⟩ : Tangle F).pointAt y).height))
    (hstate : α.state p = α.state q) :
    mk o u α = (↑(u ^ 2)⁻¹ : R) • mk o u ⟨⟨α.numLoops, α.numArcs, loop, arc, hb⟩, α.state⟩ := by
  obtain ⟨T, σ⟩ := α
  dsimp only at *
  set T' : Tangle F := ⟨T.numLoops, T.numArcs, loop, arc, hb⟩
  obtain ⟨δp, hδp, Xp, gp, hXp, hXpc, hXp0, hgp, hgp0, hpg, hpfree⟩ :=
    T.exists_freeEndGraph hψ p hp hisop
  obtain ⟨δq, hδq, Xq, gq, hXq, hXqc, hXq0, hgq, hgq0, hqg, hqfree⟩ :=
    T.exists_freeEndGraph hψ q hq hisoq
  let D : ExchangePair o T :=
    ⟨ψ, a, b, p, q, δp, Xp, gp, δq, Xq, gq, hψ, hab, hlt,
      (by
        rw [hp, hq]
        exact hψ.sameBoundaryEdge (planeCoords_zero le_rfl) (planeCoords_zero le_rfl)),
      hp, hq, hgap, hisop, hisoq, hδp, hXp, hXpc, hXp0, hgp, hgp0, hpg, hpfree,
      hδq, hXq, hXqc, hXq0, hgq, hgq0, hqg, hqfree⟩
  obtain ⟨ψ', K, E, hψ', hc', hgap', hA, hendP, hendQ, houtloop, hout⟩ :=
    D.exists_column hα σ hstate
  have hpt₁ := D.pointAt_heights hα
  obtain ⟨loop₂, arc₂, hb₂, hl₂, ha₂, hh₂, hmk, -, -⟩ :=
    exists_mk_exchange_of_strands (u := u) hψ' hc' hgap' hA
  set T₁ := D.heights.tangle hα
  set T₂ : Tangle F := ⟨T.numLoops, T.numArcs, loop₂, arc₂, hb₂⟩
  rw [mk_congr (Tangle.Heights.isIsotopic ⟨T, σ⟩ D.heights hα), hmk rfl]
  congr 1
  have hT₂ : T₂.IsVertical := by
    refine ⟨fun i t => ?_, fun i t ht => ?_⟩
    · have hv : (T₁.loop i t).vector = (0, D.radius) := congrArg (·.vector) (hpt₁ (.inl (i, t)))
      obtain ⟨h1, h2⟩ := (hl₂ i t).2.1 ⟨congrArg Prod.fst hv,
        (congrArg Prod.snd hv).symm ▸ D.radius_pos⟩
      exact ⟨_, h2, Prod.ext h1 rfl⟩
    · have hv : (T₁.arc i t).vector = (0, D.radius) :=
        congrArg (·.vector) (hpt₁ (.inr (i, ⟨t, ht⟩)))
      obtain ⟨h1, h2⟩ := (ha₂ i t ht).2.1 ⟨congrArg Prod.fst hv,
        (congrArg Prod.snd hv).symm ▸ D.radius_pos⟩
      exact ⟨_, h2, Prod.ext h1 rfl⟩
  have hsh₂ : ∀ x : T.Param, (T₂.pointAt x).proj.1 = (T.pointAt x).proj.1 := fun x => by
    have h := congrArg (fun v : FramedPoint F => v.proj.1) (hpt₁ x)
    rcases x with ⟨i, t⟩ | ⟨i, t⟩
    · exact (hl₂ i t).1.trans h
    · exact (ha₂ i t t.2).1.trans h
  have hh₂P : (T₂.pointAt (T.endParam p)).height = D.center + D.radius / 4 := by
    refine ((hh₂ p).1 (.inl hendP)).trans ?_
    rw [show (T₁.endPoint p).height = _ from congrArg (·.height) (hpt₁ (T.endParam p))]
    rw [height_vertPoint, D.heightOf_p]
    ring
  have hh₂Q : (T₂.pointAt (T.endParam q)).height = D.center - D.radius / 4 := by
    refine ((hh₂ q).1 (.inr hendQ)).trans ?_
    rw [show (T₁.endPoint q).height = _ from congrArg (·.height) (hpt₁ (T.endParam q))]
    rw [height_vertPoint, D.heightOf_q]
    ring
  have hh₂keep : ∀ x y, T.Meet x y → x ≠ T.endParam p → x ≠ T.endParam q →
      (T₂.pointAt x).height = (T.pointAt x).height := by
    intro x y hxy hxP hxQ
    have h := congrArg (fun v : FramedPoint F => v.height) (hpt₁ x)
    rcases x with ⟨i, t⟩ | ⟨i, t⟩
    · exact ((hl₂ i t).2.2 (houtloop i t)).trans h
    · obtain ⟨h1, h2⟩ := D.le_of_meet hxy hxP hxQ rfl
      exact (((ha₂ i t t.2).2.2 (hout i t t.2 h1 h2)).trans h).trans (D.height_eq h1 h2)
  let K₂ : T₂.Heights :=
    { loopHeight := fun i t => (loop i t).height
      loopLength := fun i t => (loop i t).vector.2
      arcHeight := fun i t => (arc i t).height
      arcLength := fun i t => (arc i t).vector.2
      contDiff_loopHeight := fun i => contMDiff_iff_contDiff.1
        (contMDiff_height.comp (hb.loops.smooth i))
      contDiff_loopLength := fun i => contMDiff_iff_contDiff.1
        (contMDiff_vectorSnd.comp (hb.loops.smooth i))
      contDiffOn_arcHeight := fun i => contMDiffOn_iff_contDiffOn.1
        (contMDiff_height.comp_contMDiffOn (hb.smooth i))
      contDiffOn_arcLength := fun i => contMDiffOn_iff_contDiffOn.1
        (contMDiff_vectorSnd.comp_contMDiffOn (hb.smooth i))
      periodic_loopHeight := fun i t => by
        show (loop i (t + 1)).height = (loop i t).height
        rw [hb.loops.periodic i t]
      periodic_loopLength := fun i t => by
        show (loop i (t + 1)).vector.2 = (loop i t).vector.2
        rw [hb.loops.periodic i t]
      loopHeight_mem := hb.loop_height
      arcHeight_mem := hb.arc_height
      loopLength_pos := fun i t => by
        obtain ⟨k, hk, e⟩ := hβ.loop i t
        exact (congrArg Prod.snd e : (loop i t).vector.2 = k) ▸ hk
      arcLength_pos := fun i t ht => by
        obtain ⟨k, hk, e⟩ := hβ.arc i t ht
        exact (congrArg Prod.snd e : (arc i t).vector.2 = k) ▸ hk
      mul_pos := fun x y hxy hor => by
        have hT : (T.pointAt x).proj ≠ (T.pointAt y).proj := fun e =>
          hxy (congrArg (·.proj) (Tangle.pointAt_eq_of_band (T := T)
            (loop := loop₂) (arc := arc₂) hb₂ e))
        rw [hsh₂, hsh₂] at hor
        have hN : ∀ z : T.Param, Sum.elim (fun a => (loop a.1 a.2).height)
            (fun a => (arc a.1 a.2).height) z = (T'.pointAt z).height := fun z => by
          rcases z with z | z <;> rfl
        rw [hN, hN]
        refine D.mul_pos_of_cases (f := fun x => (T₂.pointAt x).height)
          (g := fun x => (T'.pointAt x).height) ?_ (fun x y hxy hx hyP hyQ => ?_)
          (fun x y hxy hxP hxQ hyP hyQ => ?_) ⟨hT, hor⟩
        · show 0 < ((T₂.pointAt (T.endParam p)).height - (T₂.pointAt (T.endParam q)).height) * _
          rw [hh₂P, hh₂Q]
          exact mul_pos (by linarith [D.radius_pos]) (sub_pos.2 hswap)
        · have hs := hord x y hxy.1 hxy.2 fun h => h.elim (fun h => hyQ h.2) fun h => hyP h.2
          rw [hh₂keep y x hxy.symm hyP hyQ]
          obtain ⟨z, hzp, hzq, rfl, hez⟩ := D.exists_partner hxy hx hyP hyQ
          have hm := D.notMem_Icc hzp hzq hez
          refine mul_pos_trans (b := (T.pointAt x).height - (T.endPoint z).height) ?_ hs
          rcases hx with rfl | rfl
          · rw [hh₂P]
            exact mul_sub_pos_of_notMem D.high_mem ⟨le_rfl, hlt.le⟩ hm
          · rw [hh₂Q]
            exact mul_sub_pos_of_notMem D.low_mem ⟨hlt.le, le_rfl⟩ hm
        · rw [hh₂keep x y hxy hxP hxQ, hh₂keep y x hxy.symm hyP hyQ]
          exact hord x y hxy.1 hxy.2 fun h => h.elim (fun h => hxP h.1) fun h => hxQ h.1 }
  refine mk_congr ((Tangle.Heights.isIsotopic ⟨T₂, σ⟩ K₂ hT₂).trans _ _ _
    (StatedTangle.isIsotopic_of_support_eq ?_ fun z z' e => ?_))
  · show (K₂.tangle hT₂).support = T'.support
    rw [← Tangle.range_pointAt, ← Tangle.range_pointAt]
    refine congrArg range (funext fun x => ?_)
    rw [K₂.pointAt_tangle hT₂ x]
    erw [hsh₂ x, ← hshadow x]
    have hv : ∃ k, (T'.pointAt x).vector = (0, k) := by
      rcases x with ⟨i, t⟩ | ⟨i, t⟩
      · exact (hβ.loop i t).imp fun k h => h.2
      · exact (hβ.arc i t t.2).imp fun k h => h.2
    obtain ⟨k, hk⟩ := hv
    refine Eq.trans ?_ (eq_vertPoint hk).symm
    congr 1
    · rcases x with x | x <;> rfl
    · refine Eq.trans ?_ (congrArg Prod.snd hk)
      rcases x with x | x <;> rfl
  · have e' : z = z' := by
      refine T'.endPoint_injective ?_
      refine Eq.trans ?_ e
      rw [show ((⟨K₂.tangle hT₂, σ⟩ : StatedTangle F).endPoint z) = _ from
        K₂.pointAt_tangle hT₂ (T.endParam z), proj_vertPoint]
      exact Prod.ext ((hshadow (T.endParam z)).trans (hsh₂ (T.endParam z)).symm) rfl
    exact e' ▸ rfl

end Canon.Skein

end
