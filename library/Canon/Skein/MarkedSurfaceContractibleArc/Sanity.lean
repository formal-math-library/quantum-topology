import Canon.Lemmas.MarkedSurface.HalfPlaneTangentArc
import Canon.Manifold.Models.ClosedBallBoundaryArc
import Canon.Skein.HomotopicMulticurves.Sanity
import Canon.Skein.MarkedSurfaceContractibleArc
import Canon.Skein.MarkedSurfaceCurve.Sanity
import Canon.Skein.SimpleMulticurveClass

/-!
# Tests for `Skein.MarkedSurface.IsContractibleArc`

* Properties: a contractible arc is a curve; its ends are at one marked point, the only marked
  point on it; it does not cross itself, being injective on its interior together with any one
  end; its image is a simple closed curve; a loop is never a contractible arc, and a surface
  without marked points has no contractible arc; the condition does not depend on the
  orientation.
* On the interval `[0, 1]`, the source's arcs: the condition says that the two ends coincide,
  that the arc is injective between them, and that it bounds an embedded disc whose only marked
  point is the common end.
* Example: in the closed half-plane the circle of radius one about `(1, 0)`, run once from the
  origin to the origin, is a contractible arc exactly when the origin is marked; other marked
  points, which are outside the disc, do not matter.
* Non-examples: the half circle and the boundary segment from `south` to `north`, whose ends are
  different; a round circle, which bounds a disc but is a loop.
* Example on a compact surface: in the closed unit disc the boundary circle, run once from
  `east = (1, 0)` to `east`, is a contractible arc exactly when `east` is the only marked point;
  so it is one in the monogon and not in the bigon. The straight arc of the bigon is a curve
  which is not a contractible arc.
* Link: on the interval `[0, 1]` the contractible arcs are the restrictions of the parametrised
  contractible arcs of `Skein.HomotopicMulticurves.MarkedCurve`.
-/

namespace Skein.MarkedSurface.ContractibleArcSanity

open Manifold Set
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] [ChartedSpace H C] [IsManifold J ∞ C] {x : C → F}

/-- A contractible arc is a curve. -/
theorem isCurve_of_isContractibleArc {S : MarkedSurface F B} (h : S.IsContractibleArc J x) :
    S.IsCurve J x :=
  h.1

/-- All the ends of a contractible arc are at one marked point. -/
theorem exists_mem_marked_of_isContractibleArc {S : MarkedSurface F B}
    (h : S.IsContractibleArc J x) : ∃ p ∈ B, ∀ c ∈ J.boundary C, x c = p := by
  obtain ⟨-, -, -, p, hpB, hp, -⟩ := h
  exact ⟨p, hpB, hp⟩

/-- A contractible arc passes through exactly one marked point. -/
theorem exists_range_inter_marked_eq_singleton {S : MarkedSurface F B}
    (h : S.IsContractibleArc J x) : ∃ p, range x ∩ B = {p} := by
  obtain ⟨hc, ⟨c, hcb⟩, -, p, hpB, hp, -⟩ := h
  refine ⟨p, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨c', rfl⟩, hq⟩
    have h1 : c' ∈ J.boundary C := by
      rw [← CurveSanity.preimage_marked_eq_boundary hc]
      exact hq
    exact hp c' h1
  · rintro _ rfl
    exact ⟨⟨c, hp c hcb⟩, hpB⟩

/-- A contractible arc does not cross itself: it is injective on the set of the interior points
of its source together with any one of its ends. -/
theorem injOn_insert_interior {S : MarkedSurface F B} (h : S.IsContractibleArc J x) (c : C) :
    InjOn x (insert c (J.interior C)) := by
  obtain ⟨hc, -, hinj, -⟩ := h
  have key : ∀ a b : C, a ∈ J.interior C → b ∉ J.interior C → x a ≠ x b := fun a b ha hb hab => by
    have hb' : b ∈ J.boundary C := by rwa [← J.compl_interior]
    exact hc.2.2.2.2 a ha (hab ▸ hc.2.2.2.1 b hb')
  intro a ha b hb hab
  by_cases ha' : a ∈ J.interior C <;> by_cases hb' : b ∈ J.interior C
  · exact hinj ha' hb' hab
  · exact absurd hab (key a b ha' hb')
  · exact absurd hab.symm (key b a hb' ha')
  · rw [ha.resolve_right ha', hb.resolve_right hb']

/-- The image of a contractible arc is a simple closed curve: the image of a topological
embedding of the circle. -/
theorem exists_isEmbedding_circle {S : MarkedSurface F B} (h : S.IsContractibleArc J x) :
    ∃ f : Circle → F, Topology.IsEmbedding f ∧ range f = range x := by
  obtain ⟨-, -, -, p, -, -, e, he, him, -⟩ := h
  have hmem : ∀ z : Circle, (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  refine ⟨fun z => e ⟨(z : ℂ), hmem z⟩,
    he.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ hmem), ?_⟩
  rw [← him]
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨(z : ℂ), hmem z⟩, Circle.norm_coe z, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- A map of a manifold without boundary, a loop, is never a contractible arc. -/
theorem not_isContractibleArc_of_boundaryless [BoundarylessManifold J C] (S : MarkedSurface F B) :
    ¬ S.IsContractibleArc J x := by
  rintro ⟨-, ⟨c, hc⟩, -⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hc
  exact hc

/-- A surface without marked points has no contractible arc. -/
theorem not_isContractibleArc_of_marked_empty (S : MarkedSurface F ∅) :
    ¬ S.IsContractibleArc J x := fun h => by
  obtain ⟨p, hp, -⟩ := exists_mem_marked_of_isContractibleArc h
  exact hp

/-- Being a contractible arc does not depend on the orientation of the marked surface. -/
theorem isContractibleArc_iff_of_marked (S S' : MarkedSurface F B) :
    S.IsContractibleArc J x ↔ S'.IsContractibleArc J x :=
  Iff.rfl

/-- **The notion on an interval.** An arc `x : [0, 1] → F` of the marked surface is contractible
exactly when its two ends coincide, it is injective between them, and its image is the boundary
circle of an embedded disc in which only the common end can be marked. -/
theorem isContractibleArc_Icc_iff (S : MarkedSurface F B) (x : Icc (0 : ℝ) 1 → F) :
    S.IsContractibleArc (𝓡∂ 1) x ↔ S.IsCurve (𝓡∂ 1) x ∧ x ⊥ = x ⊤ ∧
      InjOn x {t | (0 : ℝ) < t ∧ (t : ℝ) < 1} ∧
      ∃ e : Metric.closedBall (0 : ℂ) 1 → F, Topology.IsEmbedding e ∧
        e '' {z | ‖(z : ℂ)‖ = 1} = range x ∧ ∀ z, e z ∈ B → e z = x ⊥ := by
  have hint : (𝓡∂ 1).interior (Icc (0 : ℝ) 1) =
      {t : Icc (0 : ℝ) 1 | (0 : ℝ) < t ∧ (t : ℝ) < 1} :=
    Set.ext fun t => mem_interior_Icc_iff t
  have hbot : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]; exact mem_insert _ _
  have htop : (⊤ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]; exact mem_insert_of_mem _ rfl
  constructor
  · rintro ⟨hc, -, hinj, p, -, hp, e, he, him, hB⟩
    rw [hint] at hinj
    exact ⟨hc, (hp ⊥ hbot).trans (hp ⊤ htop).symm, hinj, e, he, him,
      fun z hz => (hB z hz).trans (hp ⊥ hbot).symm⟩
  · rintro ⟨hc, hends, hinj, e, he, him, hB⟩
    refine ⟨hc, ⟨⊥, hbot⟩, hint ▸ hinj, x ⊥, hc.2.2.2.1 ⊥ hbot, fun t ht => ?_, e, he, him, hB⟩
    rw [boundary_Icc] at ht
    rcases ht with rfl | rfl
    exacts [rfl, hends.symm]

end Properties

section HalfPlane

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- In the closed half-plane the circle of radius one about `(1, 0)`, run once from the origin
to the origin, is a contractible arc exactly when the origin is marked: it bounds the disc of
radius one about `(1, 0)`, which meets the boundary line, where the marked points lie, only at
the origin. -/
theorem isContractibleArc_tangentArc_iff {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) :
    S.IsContractibleArc (𝓡∂ 1) tangentArc ↔ origin ∈ B := by
  have hbot : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]; exact mem_insert _ _
  constructor
  · intro h
    have h0 := h.1.2.2.2.1 ⊥ hbot
    rwa [tangentArc_bot] at h0
  · intro h0
    have hends : ∀ t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1), tangentArc t = origin := fun t ht => by
      rw [boundary_Icc] at ht
      exact (tangentArc_eq_origin_iff t).2 ht
    refine ⟨⟨by simp, contMDiff_tangentArc, injective_mfderiv_tangentArc,
      fun t ht => hends t ht ▸ h0, fun t ht hB => ?_⟩, ⟨⊥, hbot⟩, fun s hs t ht hst => ?_, origin,
      h0, hends, disc 1 le_rfl, isEmbedding_disc 1 le_rfl, image_disc_sphere_one,
      fun z hz => disc_one_eq_origin_of_mem_boundary z (S.subset_boundary hz)⟩
    · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
      exact tangentArc_notMem_boundary t ht0 ht1 (S.subset_boundary hB)
    · exact injOn_tangentArc ((mem_interior_Icc_iff s).1 hs) ((mem_interior_Icc_iff t).1 ht) hst

/-- **Example.** In the closed half-plane with the origin as its marked point, the circle of
radius one about `(1, 0)` run once from the origin to the origin is a contractible arc. -/
theorem isContractibleArc_tangentArc (S : MarkedSurface (EuclideanHalfSpace 2) {origin}) :
    S.IsContractibleArc (𝓡∂ 1) tangentArc :=
  (isContractibleArc_tangentArc_iff S).2 rfl

/-- **Example.** The same arc is contractible when `north` is marked as well: a marked point
outside the disc does not matter. -/
theorem isContractibleArc_tangentArc_pair
    (S : MarkedSurface (EuclideanHalfSpace 2) {origin, north}) :
    S.IsContractibleArc (𝓡∂ 1) tangentArc :=
  (isContractibleArc_tangentArc_iff S).2 (mem_insert _ _)

/-- **Non-example.** When the origin is not marked the tangent arc is not a contractible arc: it
is not even a curve. -/
theorem not_isContractibleArc_tangentArc (S : MarkedSurface (EuclideanHalfSpace 2) {north}) :
    ¬ S.IsContractibleArc (𝓡∂ 1) tangentArc := by
  rw [isContractibleArc_tangentArc_iff]
  intro h
  have h1 : origin = north := h
  have h2 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h1
  simp [origin, north] at h2

/-- **Non-example.** The half circle from `south` to `north` is never a contractible arc, even
when it is a curve: its two ends are different points. -/
theorem not_isContractibleArc_semicircle {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) : ¬ S.IsContractibleArc (𝓡∂ 1) semicircle := by
  intro h
  have h1 := ((isContractibleArc_Icc_iff S semicircle).1 h).2.1
  rw [semicircle_bot, semicircle_top] at h1
  exact south_ne_north h1

/-- **Non-example.** The segment of the boundary line from `south` to `north` is never a
contractible arc: its two ends are different points. -/
theorem not_isContractibleArc_boundarySegment {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) :
    ¬ S.IsContractibleArc (𝓡∂ 1) boundarySegment := by
  intro h
  have h1 := ((isContractibleArc_Icc_iff S boundarySegment).1 h).2.1
  rw [boundarySegment_bot, boundarySegment_top] at h1
  exact south_ne_north h1

/-- **Non-example.** A round circle in the half-plane bounds a disc, but it is a loop and not a
contractible arc: it has no ends. -/
theorem not_isContractibleArc_roundCircle {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) (a : ℝ) (ha : 1 ≤ a) :
    ¬ S.IsContractibleArc (𝓡 1) (roundCircle a ha) :=
  not_isContractibleArc_of_boundaryless S

end HalfPlane

section Disc

open Manifold.ClosedBall

/-- In the closed unit disc, a compact surface, the boundary circle run once from `east` to
`east` is a contractible arc exactly when `east` is the only marked point: it passes through
every point of the boundary, where the marked points lie, and it bounds the whole disc. -/
theorem isContractibleArc_boundaryArc_iff {B : Set (ClosedBall 2)}
    (S : MarkedSurface (ClosedBall 2) B) :
    S.IsContractibleArc (𝓡∂ 1) boundaryArc ↔ B = {east} := by
  have hbot : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]; exact mem_insert _ _
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_range_inter_marked_eq_singleton h
    have h0 : east ∈ range boundaryArc ∩ B :=
      ⟨⟨⊥, boundaryArc_bot⟩, boundaryArc_bot ▸ h.1.2.2.2.1 ⊥ hbot⟩
    rw [hp] at h0
    rw [← mem_singleton_iff.1 h0] at hp
    rw [← hp]
    refine (inter_eq_right.2 fun q hq => ?_).symm
    have hq1 : ‖q.val‖ = 1 := (isBoundaryPoint_iff q).1 (S.subset_boundary hq)
    have hq2 : q ∈ unitDisc '' {z | ‖(z : ℂ)‖ = 1} := by
      refine ⟨⟨HalfPlane.planeEquiv.symm q.val, mem_closedBall_zero_iff.2 ?_⟩, ?_, ext ?_⟩
      · rw [← norm_planeEquiv, ContinuousLinearEquiv.apply_symm_apply, hq1]
      · change ‖HalfPlane.planeEquiv.symm q.val‖ = 1
        rw [← norm_planeEquiv, ContinuousLinearEquiv.apply_symm_apply, hq1]
      · rw [val_unitDisc, ContinuousLinearEquiv.apply_symm_apply]
    rwa [image_unitDisc_sphere] at hq2
  · rintro rfl
    have hends : ∀ t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1), boundaryArc t = east := fun t ht => by
      rw [boundary_Icc] at ht
      exact (boundaryArc_eq_east_iff t).2 ht
    refine ⟨⟨by simp, contMDiff_boundaryArc, injective_mfderiv_boundaryArc, fun t ht => hends t ht,
      fun t ht hB => ?_⟩, ⟨⊥, hbot⟩, fun s hs t ht hst => ?_, east, rfl, hends, unitDisc,
      isEmbedding_unitDisc, image_unitDisc_sphere, fun z hz => hz⟩
    · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
      rcases (boundaryArc_eq_east_iff t).1 hB with rfl | rfl
      · exact lt_irrefl _ ht0
      · exact lt_irrefl _ ht1
    · exact injOn_boundaryArc ((mem_interior_Icc_iff s).1 hs) ((mem_interior_Icc_iff t).1 ht) hst

/-- **Example.** In the monogon, the closed unit disc with the single marked point `east`, the
boundary circle run once from `east` to `east` is a contractible arc. -/
theorem isContractibleArc_boundaryArc (S : MarkedSurface (ClosedBall 2) {east}) :
    S.IsContractibleArc (𝓡∂ 1) boundaryArc :=
  (isContractibleArc_boundaryArc_iff S).2 rfl

/-- **Non-example.** In the bigon, the disc with the marked points `west` and `east`, the
boundary circle run from `east` to `east` is not a contractible arc: it passes through the marked
point `west` on its way. -/
theorem not_isContractibleArc_boundaryArc_discBigon :
    ¬ discBigon.IsContractibleArc (𝓡∂ 1) boundaryArc := by
  rw [isContractibleArc_boundaryArc_iff]
  intro h
  have h1 : west ∈ ({west, east} : Set (ClosedBall 2)) := mem_insert _ _
  rw [h] at h1
  exact west_ne_east h1

/-- **Non-example.** The straight arc of the bigon, from `west` to `east`, is a curve which is
not a contractible arc: its two ends are different points. -/
theorem not_isContractibleArc_diameter {B : Set (ClosedBall 2)}
    (S : MarkedSurface (ClosedBall 2) B) : ¬ S.IsContractibleArc (𝓡∂ 1) diameter := by
  intro h
  have h1 := ((isContractibleArc_Icc_iff S diameter).1 h).2.1
  rw [diameter_bot, diameter_top] at h1
  exact west_ne_east h1

end Disc

section Link

open HomotopicMulticurves

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The vector space of the closed half-plane has dimension two. -/
theorem fact_finrank_halfPlane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_halfPlane

/-- **Link with `MarkedCurve`.** For a parametrised arc of
`Skein.HomotopicMulticurves.MarkedCurve`, the restriction to the interval `[0, 1]` is a
contractible arc exactly when the parametrised arc is one: it does not cross itself, its two
ends are at one marked point and it is the boundary circle of an embedded closed disc which
contains no other marked point. -/
theorem isContractibleArc_restrict_iff (c : MarkedCurve (𝓡∂ 2) F B) (hc : c.loop = false)
    (S : MarkedSurface F B) :
    S.IsContractibleArc (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => c.toFun t) ↔ c.IsContractibleArc := by
  have hrange : range (fun t : Icc (0 : ℝ) 1 => c.toFun t) = range c.toFun := by
    refine Subset.antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨projIcc 0 1 zero_le_one t, (c.2.2.1 hc t).symm⟩
  have hcurve : S.IsCurve (𝓡∂ 1) (fun t : Icc (0 : ℝ) 1 => c.toFun t) :=
    (HomotopicMulticurvesSanity.isCurve_iff_exists_arc S _).2 ⟨c, hc, fun _ => rfl⟩
  rw [isContractibleArc_Icc_iff]
  constructor
  · rintro ⟨-, h01, hinj, e, he, him, hB⟩
    exact ⟨hc, fun s hs t ht hst => congrArg Subtype.val (@hinj ⟨s, Ioo_subset_Icc_self hs⟩ hs
      ⟨t, Ioo_subset_Icc_self ht⟩ ht hst), h01, e, he, him.trans hrange, hB⟩
  · rintro ⟨-, hinj, h01, e, he, him, hB⟩
    exact ⟨hcurve, h01, fun s hs t ht hst => Subtype.ext (hinj hs ht hst), e, he,
      him.trans hrange.symm, hB⟩

end Link

end Skein.MarkedSurface.ContractibleArcSanity
