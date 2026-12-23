import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryFan
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.Landing

/-!
# The two pieces of the boundary at each marked point

In the box of a marked point the piece of the boundary before the point lies on the boundary edge
that ends there and the piece after it on the one that starts there. As one boundary edge ends and
one starts at each marked point, every boundary edge has one piece of each kind, so a landing
interval.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.exists_tailPath_mapsTo_inner`
* `Canon.MarkedSurface.ShiftBoxes.exists_headPath_mapsTo_inner`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {g : ℝ → S.carrier}
  {h : Fin T.numFaces × Fin 3} {n : Fin 3} {l : Filter ℝ}

/-- A tail tends to the vertex of its end. -/
lemma IsTail.tendsto [l.NeBot] (ht : T.IsTail g l h n) :
    Tendsto g l (𝓝 (T.face h.1 (stdTriangleVertex n))) := by
  obtain ⟨hq, -, -⟩ := T.sidePath_param h
  have key : ∀ e ∈ ({0, 1} : Set ℝ), sidePath h.2 e = stdTriangleVertex n →
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ δ : ℝ, 1 - δ < stdTriangleCoord n (sidePath h.2 r) →
        δ < 1 → |r - e| < δ) →
      Tendsto g l (𝓝 (T.face h.1 (stdTriangleVertex n))) := fun e he hen hdist => by
    refine tendsto_def.2 fun U hU => ?_
    rw [← hen] at hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ((hq e (by
      rcases he with rfl | rfl <;> simp)).preimage_mem_nhdsWithin hU)
    filter_upwards [ht (min δ (1 / 2)) (lt_min hδ one_half_pos)] with x ⟨z, hz, hzx, hn⟩
    obtain ⟨r, hr, rfl⟩ := (sidePath_image h.2).superset hz
    have := hdist r hr _ hn ((min_le_right _ _).trans_lt (by norm_num))
    rw [mem_preimage, ← hzx]
    exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact this.trans_le (min_le_left _ _),
      Ioo_subset_Icc_self hr⟩
  rcases ht.eq_or_eq with rfl | rfl
  · refine key 0 (.inl rfl) (by simp [sidePath]) fun r hr δ hn hδ => ?_
    rw [stdTriangleCoord_sidePath, if_pos rfl] at hn
    rw [sub_zero, abs_of_pos hr.1]
    linarith
  · refine key 1 (.inr rfl) (by simp [sidePath]) fun r hr δ hn hδ => ?_
    rw [stdTriangleCoord_sidePath, if_neg ((show ∀ j : Fin 3, j + 1 ≠ j by decide) h.2),
      if_pos rfl] at hn
    rw [abs_lt]
    constructor <;> linarith [hr.2]

variable (T)

/-- Boundary sides that end at one marked point are one side. -/
lemma eq_of_boundarySides_end {h s : Fin T.numFaces × Fin 3}
    (hh : T.gluing.IsBoundaryEdge (T.side h.1 h.2)) (hs : T.gluing.IsBoundaryEdge (T.side s.1 s.2))
    (e : T.face h.1 (stdTriangleVertex (h.2 + 1)) = T.face s.1 (stdTriangleVertex (s.2 + 1))) :
    h = s := by
  have hlast : ∀ {k : Fin T.numFaces × Fin 3}, T.gluing.IsBoundaryEdge (T.side k.1 k.2) →
      ∀ q, ¬T.gluing.NextCorner k q := fun {k} hk q hq => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hk
    exact hq.2 ((ha.subset (show (q.1, q.2 + 1) ∈ T.gluing.incidences _ from hq.1)).trans
      (ha.subset (show k ∈ T.gluing.incidences (T.side k.1 k.2) from rfl)).symm)
  exact (T.reflTransGen_last (hlast hs) e).cases_head.resolve_right
    fun ⟨q, hq, _⟩ => hlast hh q hq

/-- Boundary sides that start at one marked point are one side. -/
lemma eq_of_boundarySides_start {h s : Fin T.numFaces × Fin 3}
    (hh : T.gluing.IsBoundaryEdge (T.side h.1 h.2)) (hs : T.gluing.IsBoundaryEdge (T.side s.1 s.2))
    (e : T.face h.1 (stdTriangleVertex h.2) = T.face s.1 (stdTriangleVertex s.2)) :
    h = s := by
  have hfirst : ∀ {k : Fin T.numFaces × Fin 3}, T.gluing.IsBoundaryEdge (T.side k.1 k.2) →
      ∀ q, ¬T.gluing.NextCorner q (k.1, k.2 - 1) := fun {k} hk q hq => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hk
    have hs' : T.side k.1 (k.2 - 1 + 1) = T.side k.1 k.2 := by rw [sub_add_cancel]
    refine hq.2 ?_
    simp only [sub_add_cancel, Prod.mk.eta]
    exact (ha.subset (show k ∈ T.gluing.incidences (T.side k.1 k.2) from rfl)).trans
      (ha.subset (show q ∈ T.gluing.incidences (T.side k.1 k.2) from hq.1.symm.trans hs')).symm
  have := (T.reflTransGen_first (c := (s.1, s.2 - 1)) (d := (h.1, h.2 - 1)) (hfirst hs)
    (by simpa using e)).cases_tail.resolve_right fun ⟨q, _, hq⟩ => hfirst hh q hq
  simpa [Prod.ext_iff] using this

end IdealTriangulation

namespace MarkedSurface.ShiftBoxes

variable {S : MarkedSurface} (B : ShiftBoxes S) (p : S.marked)

lemma coord_tailPath {y : ℝ} (hy : y ∈ Icc (-2 : ℝ) 2) :
    B.tailPath p y ∈ (B.box p).nbhd ∧ (B.box p).coord (B.tailPath p y) = !₂[0, y] :=
  (B.box p).point_mem ((B.box p).mem_image _ (by simp) fun i => by
    fin_cases i
    · simp
    · simpa [abs_le] using hy)

lemma tailPath_mem_boundary_of_mem {y : ℝ} (hy : y ∈ Icc (-2 : ℝ) 2) :
    B.tailPath p y ∈ S.boundary :=
  ((B.box p).coord_zero_iff _ (B.coord_tailPath p hy).1).1 (by simp [(B.coord_tailPath p hy).2])

lemma tailPath_notMem_marked_of_ne {y : ℝ} (hy : y ∈ Icc (-2 : ℝ) 2) (h0 : y ≠ 0) :
    B.tailPath p y ∉ S.marked := fun h => by
  obtain ⟨hn, hc⟩ := B.coord_tailPath p hy
  rw [B.eq_of_mem p _ h hn, (B.box p).coord_self] at hc
  exact h0 (by simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc).symm)

lemma injOn_tailPath : InjOn (B.tailPath p) (Icc (-2) 2) := fun y hy z hz e => by
  have h := (B.coord_tailPath p hy).2
  rw [e, (B.coord_tailPath p hz).2] at h
  simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h).symm

lemma continuousOn_tailPath_Icc : ContinuousOn (B.tailPath p) (Icc (-2) 2) := by
  refine (B.box p).contMDiffOn_point.continuousOn.comp ?_ fun y hy =>
    ⟨_, (B.coord_tailPath p hy).1, (B.coord_tailPath p hy).2⟩
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)

variable (T : IdealTriangulation S)

/-- The piece of the boundary after a marked point lies in a side that starts there. -/
theorem exists_side_headPath :
    ∃ s : Fin T.numFaces × Fin 3, (T.edge (T.side s.1 s.2)).IsBoundary ∧
      MapsTo (B.tailPath p) (Ico (-2) 0) (T.edge (T.side s.1 s.2)).inner ∧
      T.face s.1 (stdTriangleVertex s.2) = p := by
  set g := B.tailPath p
  have hI : Ico (-2 : ℝ) 0 ⊆ Icc (-2) 2 := fun y hy => ⟨hy.1, hy.2.le.trans zero_le_two⟩
  have hgc : ContinuousOn g (Ico (-2) 0) := (B.continuousOn_tailPath_Icc p).mono hI
  obtain ⟨h, hhb, hh⟩ := T.exists_boundarySide ((nonempty_Ico.2 (by norm_num)).image g)
    (isPreconnected_Ico.image g hgc)
    (by rintro _ ⟨y, hy, rfl⟩; exact B.tailPath_mem_boundary_of_mem p (hI hy))
    (by rintro _ ⟨y, hy, rfl⟩; exact B.tailPath_notMem_marked_of_ne p (hI hy) hy.2.ne)
  have hsub : MapsTo g (Ico (-2) 0) (T.edge (T.side h.1 h.2)).inner := fun y hy => hh ⟨y, hy, rfl⟩
  have hlim : Tendsto g (𝓝[<] 0) (𝓝 (p : S.carrier)) := by
    have h2 : Icc (-2 : ℝ) 2 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) two_pos
    rw [← B.tailPath_zero p]
    exact ((B.continuousOn_tailPath_Icc p).continuousAt h2).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨n, hn, ht⟩ := IdealTriangulation.exists_isTail (T := T) (g := g) (h := h)
    (fun U hU => by
      obtain ⟨ε, hε, hεU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
      exact ⟨Ioo ε 0, Ioo_mem_nhdsLT hε, hεU, isPreconnected_Ioo⟩)
    (Ico_mem_nhdsLT (by norm_num)) hgc hsub p.2 hlim
  have hp : T.face h.1 (stdTriangleVertex n) = p := tendsto_nhds_unique ht.tendsto hlim
  refine ⟨h, hhb, hsub, ?_⟩
  rcases hn with rfl | rfl
  · exact hp
  -- the two pieces would be two tails at one end
  exfalso
  obtain ⟨s, hsb, hs, hts⟩ := B.exists_side_tailPath p T
  obtain rfl : h = s := by
    refine T.eq_of_boundarySides_end ((T.gluing_isBoundaryEdge_iff _).2 hhb)
      ((T.gluing_isBoundaryEdge_iff _).2 hsb) (hp.trans (tendsto_nhds_unique hts.tendsto ?_).symm)
    have h2 : Icc (-2 : ℝ) 2 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) two_pos
    rw [← B.tailPath_zero p]
    exact ((B.continuousOn_tailPath_Icc p).continuousAt h2).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨x, hx, x', hx', e⟩ := ht.exists_eq hts (Ico_mem_nhdsLT (show (-2 : ℝ) < 0 by norm_num))
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)) isPreconnected_Ioc
    ((B.continuousOn_tailPath_Icc p).mono fun y hy => ⟨by linarith [hy.1], hy.2⟩) hs
  have := B.injOn_tailPath p (hI hx) ⟨by linarith [hx'.1], hx'.2⟩ e
  linarith [hx.2, hx'.1]

/-- Every boundary edge has the piece before some marked point on it. -/
theorem exists_tailPath_mapsTo_inner {e : Fin T.numEdges} (he : (T.edge e).IsBoundary) :
    ∃ q : S.marked, MapsTo (B.tailPath q) (Ioc 0 2) (T.edge e).inner := by
  obtain ⟨h, rfl⟩ : ∃ h : Fin T.numFaces × Fin 3, T.side h.1 h.2 = e := T.gluing.exists_side_eq e
  let q : S.marked := ⟨_, T.face_vertex_mem_marked h.1 (h.2 + 1)⟩
  obtain ⟨s, hsb, hs, hts⟩ := B.exists_side_tailPath q T
  have hlim : Tendsto (B.tailPath q) (𝓝[>] 0) (𝓝 (q : S.carrier)) := by
    have h2 : Icc (-2 : ℝ) 2 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) two_pos
    rw [← B.tailPath_zero q]
    exact ((B.continuousOn_tailPath_Icc q).continuousAt h2).tendsto.mono_left nhdsWithin_le_nhds
  obtain rfl : s = h := T.eq_of_boundarySides_end ((T.gluing_isBoundaryEdge_iff _).2 hsb)
    ((T.gluing_isBoundaryEdge_iff _).2 he) (tendsto_nhds_unique hts.tendsto hlim)
  exact ⟨q, hs⟩

/-- Every boundary edge has the piece after some marked point on it. -/
theorem exists_headPath_mapsTo_inner {e : Fin T.numEdges} (he : (T.edge e).IsBoundary) :
    ∃ q : S.marked, MapsTo (B.tailPath q) (Ico (-2) 0) (T.edge e).inner := by
  obtain ⟨h, rfl⟩ : ∃ h : Fin T.numFaces × Fin 3, T.side h.1 h.2 = e := T.gluing.exists_side_eq e
  let q : S.marked := ⟨_, T.face_vertex_mem_marked h.1 h.2⟩
  obtain ⟨s, hsb, hs, hsp⟩ := B.exists_side_headPath q T
  obtain rfl : s = h := T.eq_of_boundarySides_start ((T.gluing_isBoundaryEdge_iff _).2 hsb)
    ((T.gluing_isBoundaryEdge_iff _).2 he) hsp
  exact ⟨q, hs⟩

end MarkedSurface.ShiftBoxes

end Canon

end
