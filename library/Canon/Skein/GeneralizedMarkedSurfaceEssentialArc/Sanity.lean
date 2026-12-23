import Canon.Lemmas.MarkedSurface.HalfPlaneTouchArc
import Canon.Manifold.Models.ClosedBallDiagonal
import Canon.Manifold.Models.ClosedBallInnerLoop
import Canon.Skein.GeneralizedMarkedSurfaceBoundaryArc.Sanity
import Canon.Skein.GeneralizedMarkedSurfaceEssentialArc
import Canon.Skein.GeneralizedMarkedSurfaceEssentialPLink.Sanity

/-!
# Tests for `Skein.PointedSurface.IsEssentialArc`

* Properties: an arc is a `P`-arc; it meets the marked points and the boundary only at its two
  ends. A `P`-arc with two different ends which away from its ends is off the boundary is an arc
  as soon as it is not a boundary arc, and in particular as soon as one of its ends is a
  puncture, a marked point which is not on the boundary.
* Examples in the closed half-plane. With the marked points `south`, `origin` and `north`, the
  half circle from `south` to `north` is an arc: the digon which it cuts out has the marked
  point `origin` on its side in the boundary line. With the marked points `origin` and `(2, 0)`,
  the segment from `origin` to the puncture `(2, 0)` is an arc.
* Non-examples. With the marked points `south` and `north` only, the half circle cuts out an
  unpunctured digon. With the marked point `origin`, the circle about `(1, 0)` from `origin` to
  `origin` cuts out an unpunctured monogon. With the marked points `south`, `origin` and `north`,
  an arc from `south` to `north` which touches the boundary line on its way. The segment of the
  boundary line from `south` to `north`; a constant map.
* Examples in the closed unit disc, a compact connected surface. In the square, the disc with
  the four marked points `west`, `north`, `east` and `south` of its boundary circle, the
  diagonal from `west` to `east` is an arc. With the marked points `shrink east` and `centre`,
  the circle of radius `1 / 2` about the centre, run from `shrink east` back to it, is an arc
  whose two ends are one marked point: the disc which it bounds has the puncture `centre` in
  its interior.
* Non-examples in the closed unit disc. In a triangle, the disc with the marked points `west`,
  `east` and only one of `north` and `south`, the segment from `west` to `east` is a side: it
  cuts out an unpunctured digon, below it in the first case and above it in the second. With
  the marked point `shrink east` only, the circle of radius `1 / 2` cuts out an unpunctured
  monogon. The upper half of the boundary circle.
-/

namespace Skein.PointedSurface.EssentialArcSanity

open Manifold Set Topology
open scoped Manifold ContDiff

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F} {γ : Icc (0 : ℝ) 1 → F}

/-- An arc is a `P`-arc. -/
theorem isPLink_of_isEssentialArc (h : S.IsEssentialArc γ) : S.IsPLink (𝓡∂ 1) γ :=
  h.1.1

/-- An arc meets the marked points and the boundary of the surface only at its two ends. -/
theorem eq_zero_or_eq_one_of_isEssentialArc (h : S.IsEssentialArc γ) {t : Icc (0 : ℝ) 1}
    (ht : γ t ∈ S.marked ∨ γ t ∈ (𝓡∂ 2).boundary F) : t = 0 ∨ t = 1 := by
  by_contra hne
  have hint : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
    (mem_interior_Icc_iff t).2
      ⟨lt_of_le_of_ne t.2.1 fun h0 => hne (Or.inl (Subtype.ext h0.symm)),
        lt_of_le_of_ne t.2.2 fun h1 => hne (Or.inr (Subtype.ext h1))⟩
  rcases ht with ht | ht
  · exact h.1.1.2.2.2.2.1 t hint ht
  · exact h.2.1 t hint ht

/-- **Arcs between two different marked points.** A `P`-arc with two different ends which away
from its ends is off the boundary and which is not a boundary arc is an arc: it is not a closed
curve, so it bounds no disc. -/
theorem isEssentialArc_of_ne (hγ : S.IsPLink (𝓡∂ 1) γ) (hne : γ 0 ≠ γ 1)
    (hint : ∀ t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1), γ t ∉ (𝓡∂ 2).boundary F)
    (hb : ¬ S.IsBoundaryArc γ) : S.IsEssentialArc γ :=
  ⟨EssentialPLinkSanity.isEssentialPLink_arc_of_ne hγ hne, hint, hb⟩

/-- **Arcs to a puncture.** A `P`-arc with two different ends which away from its ends is off the
boundary is an arc as soon as one of its ends is a puncture, a marked point which is not on the
boundary: the ends of a boundary arc are on the boundary. -/
theorem isEssentialArc_of_notMem_boundary (hγ : S.IsPLink (𝓡∂ 1) γ) (hne : γ 0 ≠ γ 1)
    (hint : ∀ t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1), γ t ∉ (𝓡∂ 2).boundary F)
    (hp : γ 0 ∉ (𝓡∂ 2).boundary F ∨ γ 1 ∉ (𝓡∂ 2).boundary F) : S.IsEssentialArc γ :=
  isEssentialArc_of_ne hγ hne hint fun hb => by
    have h := BoundaryArcSanity.mem_boundary_of_isBoundaryArc hb
    rcases hp with hp | hp
    · exact hp h.1.2
    · exact hp h.2.2

end Properties

section HalfPlane

open Manifold.HalfPlane PLinkSanity

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

variable {S : PointedSurface (EuclideanHalfSpace 2)}
  {α : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2}

/-- In the closed half-plane the two ends of a boundary arc are different points: an arc of the
boundary line does not come back to its first point. -/
theorem apply_zero_ne_apply_one_of_isBoundaryArc (h : S.IsBoundaryArc α) : α 0 ≠ α 1 := by
  obtain ⟨β, hβ, hb, e0, e1⟩ := BoundaryArcSanity.exists_isPLink_of_isBoundaryArc h
  intro heq
  have hf : Continuous fun t : Icc (0 : ℝ) 1 => (β t).val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp hβ.2.1.continuous)
  obtain ⟨s, t, hs, ht, hst, hval⟩ := exists_ne_apply_eq_of_apply_zero_eq_apply_one hf
    (congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) (e0.trans (heq.trans e1.symm)))
  refine hst (injOn_interior_of_isPLink hβ ((mem_interior_Icc_iff s).2 hs)
    ((mem_interior_Icc_iff t).2 ht) (Subtype.ext ?_))
  ext i
  fin_cases i
  · exact ((mem_boundary_euclideanHalfSpace_iff _).1 (hb s)).trans
      ((mem_boundary_euclideanHalfSpace_iff _).1 (hb t)).symm
  · exact hval

/-- In the closed half-plane with `origin` marked, no boundary arc runs from `south` to `north`:
an arc of the boundary line from `south` to `north` passes through `origin`. -/
theorem not_isBoundaryArc_of_origin_mem (ho : origin ∈ S.marked) (h0 : α 0 = south)
    (h1 : α 1 = north) : ¬ S.IsBoundaryArc α := fun h => by
  obtain ⟨β, hβ, hb, e0, e1⟩ := BoundaryArcSanity.exists_isPLink_of_isBoundaryArc h
  have hf : Continuous fun t : Icc (0 : ℝ) 1 => (β t).val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp hβ.2.1.continuous)
  have hf0 : (β 0).val 1 = -1 := by rw [e0, h0]; simp [south]
  have hf1 : (β 1).val 1 = 1 := by rw [e1, h1]; simp [north]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t : Icc (0 : ℝ) 1 => (β t).val 1 :=
    intermediate_value_univ 0 1 hf
      ⟨by change (β 0).val 1 ≤ 0; rw [hf0]; norm_num,
        by change 0 ≤ (β 1).val 1; rw [hf1]; norm_num⟩
  have ht' : (β t).val 1 = 0 := ht
  have ht0 : (0 : ℝ) < t := by
    refine lt_of_le_of_ne t.2.1 fun h2 => ?_
    rw [show t = 0 from Subtype.ext h2.symm, hf0] at ht'
    norm_num at ht'
  have ht1 : (t : ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun h2 => ?_
    rw [show t = 1 from Subtype.ext h2, hf1] at ht'
    norm_num at ht'
  have hβo : β t = origin := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact (mem_boundary_euclideanHalfSpace_iff _).1 (hb t)
    · exact ht'
  exact hβ.2.2.2.2.1 t ((mem_interior_Icc_iff t).2 ⟨ht0, ht1⟩) (hβo ▸ ho)

/-- **Example.** In the closed half-plane with the marked points `south`, `origin` and `north`,
the half circle from `south` to `north` is an arc: the digon between the half circle and the
boundary line has the marked point `origin` on its side in the boundary line. -/
theorem isEssentialArc_semicircle_of_origin_mem
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, origin, north}) :
    S.IsEssentialArc semicircle := by
  have h3 := BoundaryArcSanity.not_isBoundaryArc_semicircle_of_origin_mem S h
  refine isEssentialArc_of_ne h3.1 ?_ (fun t ht => ?_) h3.2.2
  · rw [show semicircle 0 = south from semicircle_bot,
      show semicircle 1 = north from semicircle_top]
    exact south_ne_north
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    exact semicircle_notMem_boundary t h0 h1

/-- **Example: an arc to a puncture.** In the closed half-plane with the marked points `origin`
and `(2, 0)`, the segment from `origin` to the puncture `(2, 0)` is an arc. -/
theorem isEssentialArc_radialSegment (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin, radialSegment 1}) :
    S.IsEssentialArc radialSegment := by
  refine isEssentialArc_of_notMem_boundary ?_ (fun h01 => ?_) (fun t ht => ?_) (Or.inr ?_)
  · rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_radialSegment, injective_mfderiv_radialSegment,
      injective_radialSegment.injOn, fun t ht hm => ?_, fun t ht => ?_⟩
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      rcases (mem_marked_iff h _).1 hm with h2 | h2
      · rw [← radialSegment_bot] at h2
        exact h0.ne' (congrArg Subtype.val (injective_radialSegment h2))
      · exact h1.ne (congrArg Subtype.val (injective_radialSegment (mem_singleton_iff.1 h2)))
    · rw [mem_marked_iff h]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = 0 from Subtype.ext ht, radialSegment_bot]
        exact mem_insert _ _
      · rw [show t = 1 from Subtype.ext ht]
        exact mem_insert_of_mem _ rfl
  · exact zero_ne_one (congrArg Subtype.val (injective_radialSegment h01))
  · exact radialSegment_notMem_boundary t ((mem_interior_Icc_iff t).1 ht).1
  · exact radialSegment_notMem_boundary 1 one_pos

/-- **Non-example: an unpunctured digon.** In the closed half-plane with the marked points
`south` and `north` only, the half circle from `south` to `north` is an essential `P`-arc which
is off the boundary away from its ends, but it is not an arc: with the segment of the boundary
line it cuts out a digon without marked point, so it is a boundary arc. -/
theorem not_isEssentialArc_semicircle (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) :
    S.IsEssentialPLink (𝓡∂ 1) semicircle ∧ ¬ S.IsEssentialArc semicircle :=
  ⟨EssentialPLinkSanity.isEssentialPLink_semicircle S h,
    fun ha => ha.2.2 (BoundaryArcSanity.isBoundaryArc_semicircle S h)⟩

/-- **Non-example: an unpunctured monogon.** In the closed half-plane with the marked point
`origin`, the circle about `(1, 0)` from `origin` to `origin` is a `P`-arc which is off the
boundary away from its ends, and it is not a boundary arc; but it is not an arc: it bounds a disc
without marked point in its interior. -/
theorem not_isEssentialArc_tangentArc (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin}) :
    S.IsPLink (𝓡∂ 1) tangentArc ∧ ¬ S.IsBoundaryArc tangentArc ∧
      ¬ S.IsEssentialArc tangentArc := by
  have h2 := EssentialPLinkSanity.not_isEssentialPLink_tangentArc S h
  exact ⟨h2.1, fun hb => apply_zero_ne_apply_one_of_isBoundaryArc hb
    (tangentArc_bot.trans tangentArc_top.symm), fun ha => h2.2 ha.1⟩

/-- **Non-example: an arc touching the boundary.** In the closed half-plane with the marked
points `south`, `origin` and `north`, the arc `t ↦ (t (1 - t) (4 t - 1)², 2 t - 1)` from `south`
to `north` is an essential `P`-arc and not a boundary arc, but it is not an arc: at the
parameter `1 / 4` it touches the boundary line. -/
theorem not_isEssentialArc_touchArc (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, origin, north}) :
    S.IsEssentialPLink (𝓡∂ 1) touchArc ∧ ¬ S.IsBoundaryArc touchArc ∧
      ¬ S.IsEssentialArc touchArc := by
  have hP : S.IsPLink (𝓡∂ 1) touchArc := by
    rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_touchArc, injective_mfderiv_touchArc, injective_touchArc.injOn,
      fun t ht hm => ?_, fun t ht => ?_⟩
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      exact touchArc_notMem_triple t h0 h1 ((mem_marked_iff h _).1 hm)
    · rw [mem_marked_iff h]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = 0 from Subtype.ext ht, touchArc_bot]
        exact mem_insert _ _
      · rw [show t = 1 from Subtype.ext ht, touchArc_top]
        exact mem_insert_of_mem _ (mem_insert_of_mem _ rfl)
  refine ⟨EssentialPLinkSanity.isEssentialPLink_arc_of_ne hP ?_,
    not_isBoundaryArc_of_origin_mem ((mem_marked_iff h _).2 (mem_insert_of_mem _ (mem_insert _ _)))
      touchArc_bot touchArc_top, fun ha => ?_⟩
  · rw [show touchArc ⊥ = south from touchArc_bot, show touchArc ⊤ = north from touchArc_top]
    exact south_ne_north
  · exact ha.2.1 ⟨1 / 4, by norm_num, by norm_num⟩
      ((mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩) touchArc_quarter_mem_boundary

/-- **Non-example.** The segment of the boundary line from `south` to `north` is not an arc,
whatever the marked points are: it lies in the boundary. -/
theorem not_isEssentialArc_boundarySegment
    (S : PointedSurface (EuclideanHalfSpace 2)) :
    ¬ S.IsEssentialArc boundarySegment := fun ha =>
  ha.2.1 ⟨1 / 2, by norm_num, by norm_num⟩
    ((mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩) (boundarySegment_mem_boundary _)

/-- **Non-example.** A constant map is not an arc: it is not a `P`-arc. -/
theorem not_isEssentialArc_const (S : PointedSurface (EuclideanHalfSpace 2))
    (q : EuclideanHalfSpace 2) : ¬ S.IsEssentialArc fun _ => q := fun ha =>
  not_isPLink_const S q ha.1.1

end HalfPlane

section ClosedDisc

open Manifold.ClosedBall PLinkSanity

variable {S : PointedSurface (ClosedBall 2)}

/-- **Marked discs.** The closed unit disc is a compact connected surface, and every finite set
of its points is the set of marked points of a generalized marked surface on it. -/
theorem exists_marked_eq {B : Set (ClosedBall 2)} (hB : B.Finite) :
    CompactSpace (ClosedBall 2) ∧ ConnectedSpace (ClosedBall 2) ∧
      ∃ S : PointedSurface (ClosedBall 2), (S.marked : Set (ClosedBall 2)) = B :=
  ⟨inferInstance, inferInstance, ⟨ClosedBall.orientation 2, hB.toFinset⟩, hB.coe_toFinset⟩

/-- Membership in the marked points of a generalized marked surface on the closed unit disc with
a given set of marked points. -/
theorem mem_marked_closedBall_iff {B : Set (ClosedBall 2)}
    (h : (S.marked : Set (ClosedBall 2)) = B) (p : ClosedBall 2) : p ∈ S.marked ↔ p ∈ B := by
  rw [← h]
  exact Finset.mem_coe.symm

/-- In the closed unit disc the diameter from `west` to `east` is a `P`-arc as soon as `west`
and `east` are marked and all marked points are on the boundary circle. -/
theorem isPLink_diameter (hw : west ∈ S.marked) (he : east ∈ S.marked)
    (hb : ∀ p ∈ S.marked, ‖p.val‖ = 1) : S.IsPLink (𝓡∂ 1) diameter := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_diameter, injective_mfderiv_diameter, fun s _ t _ hst => ?_,
    fun t ht hmem => ?_, fun t ht => ?_⟩
  · have h2 : diameterPath s 0 = diameterPath t 0 :=
      congrArg (fun p : ClosedBall 2 => p.val 0) hst
    simp only [diameterPath, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
      mul_one] at h2
    exact Subtype.ext (by linarith)
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    exact (norm_val_diameter_lt t h0 h1).ne (hb _ hmem)
  · rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
    · rw [show t = ⊥ from Subtype.ext ht, diameter_bot]
      exact hw
    · rw [show t = ⊤ from Subtype.ext ht, diameter_top]
      exact he

/-- Away from its two ends the diameter of the closed unit disc is off the boundary circle. -/
theorem diameter_notMem_boundary (t : Icc (0 : ℝ) 1)
    (ht : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) :
    diameter t ∉ (𝓡∂ 2).boundary (ClosedBall 2) := by
  obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
  rw [ClosedBall.boundary_eq]
  exact (norm_val_diameter_lt t h0 h1).ne

/-- **Pushing the diameter to one side.** In the closed unit disc let `west` and `east` be
marked, and let all other marked points lie strictly on one side of the horizontal axis: below
it for `ε = 1` and above it for `ε = -1`. Then the diameter from `west` to `east` is a boundary
arc: it is moved through `P`-arcs onto the half of the boundary circle on the other side. -/
theorem isBoundaryArc_diameter {ε : ℝ} (hε : ε ^ 2 = 1) (hw : west ∈ S.marked)
    (he : east ∈ S.marked)
    (hside : ∀ p ∈ S.marked, p = west ∨ p = east ∨ ε * p.val 1 < 0) :
    S.IsBoundaryArc diameter := by
  refine ⟨fun q => bendArc hε q.1 q.2, contMDiff_bendArc hε, fun s => ?_,
    fun t => bendArc_zero hε t, fun t => ?_⟩
  · rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_bendArc_right hε s, injective_mfderiv_bendArc hε s,
      (injective_bendArc hε s).injOn, fun t ht hmem => ?_, fun t ht => ?_⟩
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      rcases hside _ hmem with h2 | h2 | h2
      · exact bendArc_notMem_pair hε s t h0 h1 (Or.inl h2)
      · exact bendArc_notMem_pair hε s t h0 h1 (Or.inr h2)
      · exact bendArc_ne_of_mul_neg hε s t h2 rfl
    · rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = 0 from Subtype.ext ht]
        change bendArc hε s 0 ∈ S.marked
        rw [bendArc_bot]
        exact hw
      · rw [show t = 1 from Subtype.ext ht]
        change bendArc hε s 1 ∈ S.marked
        rw [bendArc_top]
        exact he
  · rw [ClosedBall.boundary_eq]
    exact norm_val_bendArc_one hε t

/-- **Example: a diagonal of the square.** In the closed unit disc with the four marked points
`west`, `north`, `east` and `south` of its boundary circle, the diagonal from `west` to `east`
is an arc. It cuts the square into two triangles: the digon on either side of it has a marked
point, `north` or `south`, on its side in the boundary circle. -/
theorem isEssentialArc_diameter (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {west, north, east, south}) :
    S.IsEssentialArc diameter := by
  have hm := mem_marked_closedBall_iff h
  have hP : S.IsPLink (𝓡∂ 1) diameter :=
    isPLink_diameter ((hm _).2 (by simp)) ((hm _).2 (by simp)) fun p hp => by
      rcases (hm p).1 hp with rfl | rfl | rfl | rfl
      exacts [norm_val_west, norm_val_north, norm_val_east, norm_val_south]
  refine isEssentialArc_of_ne hP ?_ diameter_notMem_boundary fun hb => ?_
  · rw [show diameter 0 = west from diameter_bot, show diameter 1 = east from diameter_top]
    exact west_ne_east
  · obtain ⟨β, hβ, hbd, e0, e1⟩ := BoundaryArcSanity.exists_isPLink_of_isBoundaryArc hb
    have hbd' : ∀ t, ‖(β t).val‖ = 1 := fun t => by
      have h1 := hbd t
      rwa [ClosedBall.boundary_eq] at h1
    obtain ⟨t, ht0, ht1, ht⟩ := exists_eq_north_or_eq_south hβ.2.1.continuous hbd'
      (e0.trans diameter_bot) (e1.trans diameter_top)
    refine hβ.2.2.2.2.1 t ((mem_interior_Icc_iff t).2 ⟨ht0, ht1⟩) ((hm _).2 ?_)
    rcases ht with ht | ht <;> rw [ht] <;> simp

/-- **Non-example: a side of a triangle, with the digon below.** In the closed unit disc with
the marked points `west`, `north` and `east`, the segment from `west` to `east` is an essential
`P`-arc which is off the boundary away from its ends, but it is not an arc: with the lower half
of the boundary circle it cuts out a digon without marked point. -/
theorem not_isEssentialArc_diameter_north (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {west, north, east}) :
    S.IsEssentialPLink (𝓡∂ 1) diameter ∧ ¬ S.IsEssentialArc diameter := by
  have hm := mem_marked_closedBall_iff h
  have hb : S.IsBoundaryArc diameter :=
    isBoundaryArc_diameter (ε := -1) (by norm_num) ((hm _).2 (by simp)) ((hm _).2 (by simp))
      fun p hp => by
        rcases (hm p).1 hp with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp [north]))
        · exact Or.inr (Or.inl rfl)
  refine ⟨EssentialPLinkSanity.isEssentialPLink_arc_of_ne
    (BoundaryArcSanity.isPLink_of_isBoundaryArc hb) ?_, fun ha => ha.2.2 hb⟩
  rw [diameter_bot, diameter_top]
  exact west_ne_east

/-- **Non-example: a side of a triangle, with the digon above.** In the closed unit disc with
the marked points `west`, `east` and `south`, the segment from `west` to `east` is an essential
`P`-arc which is off the boundary away from its ends, but it is not an arc: with the upper half
of the boundary circle it cuts out a digon without marked point. -/
theorem not_isEssentialArc_diameter_south (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {west, east, south}) :
    S.IsEssentialPLink (𝓡∂ 1) diameter ∧ ¬ S.IsEssentialArc diameter := by
  have hm := mem_marked_closedBall_iff h
  have hb : S.IsBoundaryArc diameter :=
    isBoundaryArc_diameter (ε := 1) (by norm_num) ((hm _).2 (by simp)) ((hm _).2 (by simp))
      fun p hp => by
        rcases (hm p).1 hp with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [south]))
  refine ⟨EssentialPLinkSanity.isEssentialPLink_arc_of_ne
    (BoundaryArcSanity.isPLink_of_isBoundaryArc hb) ?_, fun ha => ha.2.2 hb⟩
  rw [diameter_bot, diameter_top]
  exact west_ne_east

/-- In the closed unit disc the circle of radius `1 / 2` about the centre, run once from the
point `shrink east` back to it, is a `P`-arc as soon as `shrink east` is the only marked point
on it. -/
theorem isPLink_innerLoop (hs : shrink east ∈ S.marked)
    (hm : ∀ t, innerLoop t ∈ S.marked → innerLoop t = shrink east) :
    S.IsPLink (𝓡∂ 1) innerLoop := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_innerLoop, injective_mfderiv_innerLoop, fun s hs' t ht hst => ?_,
    fun t ht hmem => ?_, fun t ht => ?_⟩
  · exact injOn_innerLoop ((mem_interior_Icc_iff s).1 hs') ((mem_interior_Icc_iff t).1 ht) hst
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    rcases (innerLoop_eq_shrink_east_iff t).1 (hm t hmem) with h2 | h2
    · exact h0.ne' (congrArg Subtype.val h2)
    · exact h1.ne (congrArg Subtype.val h2)
  · rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
    · rw [show t = ⊥ from Subtype.ext ht, innerLoop_bot]
      exact hs
    · rw [show t = ⊤ from Subtype.ext ht, innerLoop_top]
      exact hs

/-- The circle of radius `1 / 2` about the centre of the closed unit disc does not meet the
boundary circle. -/
theorem innerLoop_notMem_boundary (t : Icc (0 : ℝ) 1) :
    innerLoop t ∉ (𝓡∂ 2).boundary (ClosedBall 2) := by
  rw [ClosedBall.boundary_eq]
  intro h1
  have h2 : ‖(innerLoop t).val‖ = 1 := h1
  rw [norm_val_innerLoop] at h2
  norm_num at h2

/-- The circle of radius `1 / 2` about the centre of the closed unit disc is not a boundary arc,
whatever the marked points are: its ends are not on the boundary circle. -/
theorem not_isBoundaryArc_innerLoop : ¬ S.IsBoundaryArc innerLoop := fun hb =>
  innerLoop_notMem_boundary 0 (BoundaryArcSanity.mem_boundary_of_isBoundaryArc hb).1.2

/-- **Example: an arc whose two ends meet.** In the closed unit disc with the marked points
`shrink east` and `centre`, the circle of radius `1 / 2` about the centre, run once from
`shrink east` back to it, is an arc with one and the same marked point at its two ends: every
disc which it bounds has the puncture `centre` in its interior, so it cuts out no unpunctured
monogon. -/
theorem isEssentialArc_innerLoop (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {shrink east, centre}) :
    S.IsEssentialArc innerLoop ∧ innerLoop 0 = innerLoop 1 := by
  have hm := mem_marked_closedBall_iff h
  have hP : S.IsPLink (𝓡∂ 1) innerLoop :=
    isPLink_innerLoop ((hm _).2 (mem_insert _ _)) fun t ht => by
      rcases (hm _).1 ht with h2 | h2
      · exact h2
      · exact absurd h2 (innerLoop_ne_centre t)
  refine ⟨⟨⟨hP, fun c => ?_⟩, fun t _ => innerLoop_notMem_boundary t,
    not_isBoundaryArc_innerLoop⟩, innerLoop_bot.trans innerLoop_top.symm⟩
  rintro ⟨e, he, hcirc, hint⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ, image_univ] at hcirc
  obtain ⟨z, hz, hzc⟩ :=
    exists_eq_centre_of_image_sphere_eq he.continuous he.injective hcirc
  exact hint z hz ((hm _).2 (hzc ▸ mem_insert_of_mem _ rfl))

/-- **Non-example: an unpunctured monogon.** In the closed unit disc with the marked point
`shrink east` only, the circle of radius `1 / 2` about the centre is a `P`-arc which does not
meet the boundary, and it is not a boundary arc; but it is not an arc: it bounds the round disc
of radius `1 / 2`, which has no marked point in its interior. -/
theorem not_isEssentialArc_innerLoop (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {shrink east}) :
    S.IsPLink (𝓡∂ 1) innerLoop ∧ ¬ S.IsBoundaryArc innerLoop ∧ ¬ S.IsEssentialArc innerLoop := by
  have hm := mem_marked_closedBall_iff h
  refine ⟨isPLink_innerLoop ((hm _).2 rfl) fun t ht => (hm _).1 ht, not_isBoundaryArc_innerLoop,
    fun ha => ha.1.2 ⊥ ⟨innerDisc, isEmbedding_innerDisc, ?_, fun z hz hmem => ?_⟩⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ, image_univ, image_innerDisc_sphere]
  · exact innerDisc_ne_shrink_east hz ((hm _).1 hmem)

/-- **Non-example.** In the closed unit disc with the marked points `west` and `east`, the upper
half of the boundary circle is a boundary arc and not an arc: it lies in the boundary. -/
theorem not_isEssentialArc_upperArc (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {west, east}) :
    S.IsBoundaryArc upperArc ∧ ¬ S.IsEssentialArc upperArc := by
  refine ⟨BoundaryArcSanity.isBoundaryArc_upperArc S h, fun ha => ?_⟩
  refine ha.2.1 ⟨1 / 2, by norm_num, by norm_num⟩
    ((mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩) ?_
  rw [ClosedBall.boundary_eq]
  exact norm_upperPath _

end ClosedDisc

end Skein.PointedSurface.EssentialArcSanity
