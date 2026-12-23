import Canon.Geometry.Manifold.BoundaryArc
import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.MarkedSurface.HalfPlaneArcFamily
import Canon.Lemmas.Topology.IccOpenInterval
import Canon.Manifold.Models.ClosedBallArcs
import Canon.Skein.GeneralizedMarkedSurfaceBoundaryArc
import Canon.Skein.GeneralizedMarkedSurfacePLink.Sanity

/-!
# Tests for `Skein.PointedSurface.IsBoundaryArc`

* Properties: a boundary arc is a `P`-arc; a `P`-arc which lies in the boundary is a boundary
  arc; during a `P`-isotopy the two ends of the arc do not move, so a boundary arc has the same
  first end and the same last end as a `P`-arc in the boundary, and its ends are marked points
  of the boundary.
* Link with `Manifold.IsBoundaryArc`, the boundary edges of a punctured surface: a `P`-arc in the
  boundary, without its ends, runs inside one connected component of `∂Σ \ P`.
* Example on a compact surface, the bigon: in the closed disc with the marked points `west` and
  `east`, the upper half of the boundary circle is a boundary arc.
* Examples in the closed half-plane with the marked points `south` and `north`: the segment of
  the boundary line between them; the half circle between them, which is not in the boundary
  and is pushed onto the boundary segment by a `P`-isotopy.
* Non-examples: when the origin is marked as well, the half circle from `south` to `north` is an
  inner arc, although the surface has boundary arcs: an arc of the boundary line from `south` to
  `north` passes through the origin; a constant map.
-/

namespace Skein.PointedSurface.BoundaryArcSanity

open Manifold Set Topology
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F} {α : Icc (0 : ℝ) 1 → F}

/-- A boundary arc is a `P`-arc. -/
theorem isPLink_of_isBoundaryArc (h : S.IsBoundaryArc α) : S.IsPLink (𝓡∂ 1) α := by
  obtain ⟨g, -, hl, h0, -⟩ := h
  have h1 : (fun t => g (0, t)) = α := funext h0
  exact h1 ▸ hl 0

/-- A `P`-arc which lies in the boundary of the surface is a boundary arc: the constant family
is a `P`-isotopy. -/
theorem isBoundaryArc_of_forall_mem_boundary (hα : S.IsPLink (𝓡∂ 1) α)
    (hb : ∀ t, α t ∈ (𝓡∂ 2).boundary F) : S.IsBoundaryArc α :=
  ⟨fun p => α p.2, hα.2.1.comp contMDiff_snd, fun _ => hα, fun _ => rfl, hb⟩

/-- **The ends do not move.** In a continuous family of `P`-arcs the first end and the last end
are the same for all arcs of the family: they stay in the finite set `P`. -/
theorem apply_zero_eq_and_apply_one_eq {g : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → F}
    (hc : Continuous g) (hl : ∀ s, S.IsPLink (𝓡∂ 1) fun t => g (s, t)) (s s' : Icc (0 : ℝ) 1) :
    g (s, 0) = g (s', 0) ∧ g (s, 1) = g (s', 1) := by
  have hd : IsDiscrete (S.marked : Set F) := S.marked.finite_toSet.isDiscrete
  have key : ∀ e : Icc (0 : ℝ) 1, e ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) → g (s, e) = g (s', e) :=
    fun e he => isPreconnected_univ.constant_of_mapsTo hd
      (hc.comp (Continuous.prodMk continuous_id continuous_const)).continuousOn
      (fun r _ => Finset.mem_coe.2 ((hl r).2.2.2.2.2 e he)) (mem_univ s) (mem_univ s')
  exact ⟨key 0 ((mem_boundary_Icc_iff 0).2 (Or.inl rfl)),
    key 1 ((mem_boundary_Icc_iff 1).2 (Or.inr rfl))⟩

/-- **The ends of a boundary arc.** A boundary arc has the same first end and the same last end
as some `P`-arc which lies in the boundary. -/
theorem exists_isPLink_of_isBoundaryArc (h : S.IsBoundaryArc α) :
    ∃ β : Icc (0 : ℝ) 1 → F, S.IsPLink (𝓡∂ 1) β ∧ (∀ t, β t ∈ (𝓡∂ 2).boundary F) ∧
      β 0 = α 0 ∧ β 1 = α 1 := by
  obtain ⟨g, hg, hl, h0, h1⟩ := h
  obtain ⟨e0, e1⟩ := apply_zero_eq_and_apply_one_eq hg.continuous hl 1 0
  exact ⟨fun t => g (1, t), hl 1, h1, e0.trans (h0 0), e1.trans (h0 1)⟩

/-- The two ends of a boundary arc are marked points which lie on the boundary of the surface. -/
theorem mem_boundary_of_isBoundaryArc (h : S.IsBoundaryArc α) :
    (α 0 ∈ S.marked ∧ α 0 ∈ (𝓡∂ 2).boundary F) ∧ α 1 ∈ S.marked ∧ α 1 ∈ (𝓡∂ 2).boundary F := by
  obtain ⟨β, hβ, hb, e0, e1⟩ := exists_isPLink_of_isBoundaryArc h
  rw [← e0, ← e1]
  exact ⟨⟨hβ.2.2.2.2.2 0 ((mem_boundary_Icc_iff 0).2 (Or.inl rfl)), hb 0⟩,
    hβ.2.2.2.2.2 1 ((mem_boundary_Icc_iff 1).2 (Or.inr rfl)), hb 1⟩

/-- **Link with `Manifold.IsBoundaryArc`.** The boundary edges of the surface punctured at the
marked points are the connected components of `∂Σ \ P`. A `P`-arc which lies in the boundary,
without its two ends, runs inside one of them. -/
theorem exists_isBoundaryArc_image_subset (hα : S.IsPLink (𝓡∂ 1) α)
    (hb : ∀ t, α t ∈ (𝓡∂ 2).boundary F) :
    ∃ a : Set F, Manifold.IsBoundaryArc (𝓡∂ 2) (S.marked : Set F) a ∧
      α '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} ⊆ a := by
  have hsub : α '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} ⊆ (𝓡∂ 2).boundary F \ (S.marked : Set F) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hb t, fun hm => hα.2.2.2.2.1 t ((mem_interior_Icc_iff t).2 ht) (Finset.mem_coe.1 hm)⟩
  have hmem : α ⟨1 / 2, by norm_num, by norm_num⟩ ∈ α '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} :=
    mem_image_of_mem α (by constructor <;> norm_num)
  exact ⟨_, ⟨_, hsub hmem, rfl⟩,
    (isConnected_setOf_pos_lt_one.image α
      hα.2.1.continuous.continuousOn).isPreconnected.subset_connectedComponentIn hmem hsub⟩

end Properties

section Bigon

open Manifold.ClosedBall PLinkSanity

/-- **Example: the bigon.** In the closed unit disc with the marked points `west` and `east` of
its boundary circle, the upper half of the boundary circle is a boundary arc. -/
theorem isBoundaryArc_upperArc (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {west, east}) : S.IsBoundaryArc upperArc := by
  have hm : ∀ p : ClosedBall 2, p ∈ S.marked ↔ p ∈ ({west, east} : Set (ClosedBall 2)) :=
    fun p => by rw [← h]; exact Finset.mem_coe.symm
  refine isBoundaryArc_of_forall_mem_boundary ?_ fun t => ?_
  · rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_upperArc, injective_mfderiv_upperArc, fun s _ t _ hst => ?_,
      fun t ht hmem => ?_, fun t ht => ?_⟩
    · have h2 : upperPath s 0 = upperPath t 0 := congrArg (fun p : ClosedBall 2 => p.val 0) hst
      rw [upperPath_apply_zero, upperPath_apply_zero] at h2
      have hpi := Real.pi_pos
      exact Subtype.ext (mul_left_cancel₀ hpi.ne'
        (Real.injOn_cos ⟨mul_nonneg hpi.le s.2.1, by nlinarith [s.2.2]⟩
          ⟨mul_nonneg hpi.le t.2.1, by nlinarith [t.2.2]⟩ h2))
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      exact upperArc_notMem_pair t h0 h1 ((hm _).1 hmem)
    · rw [hm]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = ⊥ from Subtype.ext ht, upperArc_bot]
        exact mem_insert_of_mem _ rfl
      · rw [show t = ⊤ from Subtype.ext ht, upperArc_top]
        exact mem_insert _ _
  · rw [ClosedBall.boundary_eq]
    exact norm_upperPath t

end Bigon

section HalfPlane

open Manifold.HalfPlane PLinkSanity

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Example: an arc in the boundary.** In the closed half-plane with the marked points `south`
and `north`, the segment of the boundary line between them is a boundary arc. -/
theorem isBoundaryArc_boundarySegment (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) :
    S.IsBoundaryArc boundarySegment := by
  refine isBoundaryArc_of_forall_mem_boundary ?_ boundarySegment_mem_boundary
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_boundarySegment, injective_mfderiv_boundarySegment,
    injective_boundarySegment.injOn, fun t ht hm => ?_, fun t ht => ?_⟩
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    exact boundarySegment_notMem_pair t h0 h1 ((mem_marked_iff h _).1 hm)
  · rw [mem_marked_iff h]
    rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
    · rw [show t = ⊥ from Subtype.ext ht, boundarySegment_bot]
      exact mem_insert _ _
    · rw [show t = ⊤ from Subtype.ext ht, boundarySegment_top]
      exact mem_insert_of_mem _ rfl

/-- In the closed half-plane with the marked points `south` and `north`, every arc of the family
which pushes the half circle onto the boundary line is a `P`-arc. -/
theorem isPLink_pushArc (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) (s : Icc (0 : ℝ) 1) :
    S.IsPLink (𝓡∂ 1) (pushArc s) := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_pushArc_right s, injective_mfderiv_pushArc s,
    (injective_pushArc s).injOn, fun t ht hm => ?_, fun t ht => ?_⟩
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    exact pushArc_notMem_pair s t h0 h1 ((mem_marked_iff h _).1 hm)
  · rw [mem_marked_iff h]
    rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
    · rw [show t = 0 from Subtype.ext ht, pushArc_bot]
      exact mem_insert _ _
    · rw [show t = 1 from Subtype.ext ht, pushArc_top]
      exact mem_insert_of_mem _ rfl

/-- **Example: an arc off the boundary.** In the closed half-plane with the marked points `south`
and `north`, the half circle from `south` to `north` is a boundary arc, although it meets the
boundary line only at its two ends: a `P`-isotopy pushes it onto the boundary segment. -/
theorem isBoundaryArc_semicircle (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) :
    S.IsBoundaryArc semicircle :=
  ⟨fun p => pushArc p.1 p.2, contMDiff_pushArc, isPLink_pushArc S h, pushArc_zero,
    pushArc_one_mem_boundary⟩

/-- **Non-example: an inner arc.** In the closed half-plane with the marked points `south`,
`origin` and `north`, the half circle from `south` to `north` is a `P`-arc and the segment of the
boundary line from `south` to `origin` is a boundary arc, but the half circle is not a boundary
arc, so it is an inner arc: a `P`-isotopy would move it to an arc of the boundary line from
`south` to `north`, and such an arc passes through the marked point `origin`. -/
theorem not_isBoundaryArc_semicircle_of_origin_mem
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, origin, north}) :
    S.IsPLink (𝓡∂ 1) semicircle ∧ S.IsBoundaryArc lowerSegment ∧ ¬ S.IsBoundaryArc semicircle := by
  refine ⟨?_, isBoundaryArc_of_forall_mem_boundary ?_ lowerSegment_mem_boundary, ?_⟩
  · rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_semicircle, injective_mfderiv_semicircle,
      injective_semicircle.injOn, fun t ht hm => ?_, fun t ht => ?_⟩
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      refine semicircle_notMem_boundary t h0 h1 ((mem_boundary_euclideanHalfSpace_iff _).2 ?_)
      rcases (mem_marked_iff h _).1 hm with h2 | h2 | h2
      · rw [h2, val_south_zero]
      · rw [h2, val_origin_zero]
      · rw [mem_singleton_iff.1 h2, val_north_zero]
    · rw [mem_marked_iff h]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = ⊥ from Subtype.ext ht, semicircle_bot]
        exact mem_insert _ _
      · rw [show t = ⊤ from Subtype.ext ht, semicircle_top]
        exact mem_insert_of_mem _ (mem_insert_of_mem _ rfl)
  · rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_lowerSegment, injective_mfderiv_lowerSegment,
      injective_lowerSegment.injOn, fun t ht hm => ?_, fun t ht => ?_⟩
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      exact lowerSegment_notMem_triple t h0 h1 ((mem_marked_iff h _).1 hm)
    · rw [mem_marked_iff h]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = 0 from Subtype.ext ht, lowerSegment_bot]
        exact mem_insert _ _
      · rw [show t = 1 from Subtype.ext ht, lowerSegment_top]
        exact mem_insert_of_mem _ (mem_insert _ _)
  · rintro ⟨g, hg, hl, h0, h1⟩
    obtain ⟨e0, e1⟩ := apply_zero_eq_and_apply_one_eq hg.continuous hl 1 0
    have hs : g (1, 0) = south := e0.trans ((h0 0).trans semicircle_bot)
    have hn : g (1, 1) = north := e1.trans ((h0 1).trans semicircle_top)
    have hf : Continuous fun t : Icc (0 : ℝ) 1 => (g (1, t)).val 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp
        (hg.continuous.comp (Continuous.prodMk continuous_const continuous_id)))
    have hf0 : (g (1, 0)).val 1 = -1 := by rw [hs]; simp [south]
    have hf1 : (g (1, 1)).val 1 = 1 := by rw [hn]; simp [north]
    obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t : Icc (0 : ℝ) 1 => (g (1, t)).val 1 :=
      intermediate_value_univ 0 1 hf
        ⟨by change (g (1, 0)).val 1 ≤ 0; rw [hf0]; norm_num,
          by change 0 ≤ (g (1, 1)).val 1; rw [hf1]; norm_num⟩
    have ht' : (g (1, t)).val 1 = 0 := ht
    have ht0 : (0 : ℝ) < t := by
      refine lt_of_le_of_ne t.2.1 fun h2 => ?_
      rw [show t = 0 from Subtype.ext h2.symm, hf0] at ht'
      norm_num at ht'
    have ht1 : (t : ℝ) < 1 := by
      refine lt_of_le_of_ne t.2.2 fun h2 => ?_
      rw [show t = 1 from Subtype.ext h2, hf1] at ht'
      norm_num at ht'
    have hb : (g (1, t)).val 0 = 0 := (mem_boundary_euclideanHalfSpace_iff _).1 (h1 t)
    have ho : g (1, t) = origin := by
      refine Subtype.ext ?_
      ext i
      fin_cases i
      · exact hb
      · exact ht'
    refine (hl 1).2.2.2.2.1 t ((mem_interior_Icc_iff t).2 ⟨ht0, ht1⟩) ?_
    change g (1, t) ∈ S.marked
    rw [ho, mem_marked_iff h]
    exact mem_insert_of_mem _ (mem_insert _ _)

/-- **Non-example.** A constant map is not a boundary arc, whatever the marked points are: it is
not a `P`-arc. -/
theorem not_isBoundaryArc_const (S : PointedSurface (EuclideanHalfSpace 2))
    (q : EuclideanHalfSpace 2) : ¬ S.IsBoundaryArc fun _ => q := fun h =>
  not_isPLink_const S q (isPLink_of_isBoundaryArc h)

end HalfPlane

end Skein.PointedSurface.BoundaryArcSanity
