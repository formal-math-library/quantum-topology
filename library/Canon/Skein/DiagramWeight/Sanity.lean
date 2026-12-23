/-
Tests for the weight of a link diagram with respect to a multicurve.
-/
import Canon.Skein.DiagramWeight
import Canon.Lemmas.SurfaceDiagram.BoundaryOrder

/-!
# Tests for the weight of a link diagram

The examples live on the closed half-plane `x₀ ≥ 0` with the orientation of the plane and the
single marked point `(0, 1/2)`.  Its boundary, oriented with the outward normal first, runs in
the direction of decreasing `x₁`, so that later means lower (`isLater_halfPlane_iff`).  The
diagrams are parabola arcs: the arc from `(0, -1)` to `(0, 1)` lies over the arc from `(0, 0)`
to `(0, 2)` in the given position, the two cross once, and no isotopy fixing the marked point
takes them apart while the ends keep their order: the weight is `1`.  An arc beyond the marked
point has weight `0` with respect to it in the given position, and the other way round after a
homothety about the marked point.  The weight is defined with respect to every diagram, reduced
multicurve or not: the arcs of these tests are parallel to the boundary of the half-plane.
-/

namespace Skein.DiagramWeightSanity

open scoped Manifold ContDiff Topology

open Set SurfaceDiagram Parabolas

/-! ### The direction of the boundary -/

/-- **Later is lower.**  On the half-plane `x₀ ≥ 0` with the orientation of the plane, the point
`q` comes later than the point `p` on an interval of the boundary exactly when both are
boundary points, `q` lies below `p`, and no boundary point between the two is marked. -/
theorem isLater_halfPlane_iff {B : Set (EuclideanHalfSpace 2)} {p q : EuclideanHalfSpace 2} :
    weight.IsLater halfPlaneOrientation B q p ↔ p.1 0 = 0 ∧ q.1 0 = 0 ∧ q.1 1 < p.1 1 ∧
      ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ Icc (q.1 1) (p.1 1) → z ∉ B :=
  ⟨lt_and_notMem_of_chart, fun h => exists_chart_of_lt h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-- The boundary point `(0, -1)` comes later than `(0, 0)`: the marked point `(0, 1/2)` is not
between them. -/
theorem isLater_neg_one_zero :
    weight.IsLater halfPlaneOrientation B₁ (pt 0 (-1) le_rfl) (pt 0 0 le_rfl) := by
  refine isLater_halfPlane_iff.2 ⟨rfl, rfl, by norm_num, fun z _ hz hB => ?_⟩
  rw [show z = b₁ from hB] at hz
  have h : (1 / 2 : ℝ) ≤ 0 := hz.2
  norm_num at h

/-- The boundary point `(0, 0)` does not come later than `(0, -1)`: it lies above it. -/
theorem not_isLater_zero_neg_one :
    ¬ weight.IsLater halfPlaneOrientation B₁ (pt 0 0 le_rfl) (pt 0 (-1) le_rfl) := fun h => by
  have h' : (0 : ℝ) < -1 := (isLater_halfPlane_iff.1 h).2.2.1
  norm_num at h'

/-- The boundary point `(0, 0)` does not come later than `(0, 1)` on an interval without marked
points: the marked point `(0, 1/2)` lies between them. -/
theorem not_isLater_zero_one :
    ¬ weight.IsLater halfPlaneOrientation B₁ (pt 0 0 le_rfl) (pt 0 1 le_rfl) := fun h =>
  (isLater_halfPlane_iff.1 h).2.2.2 b₁ rfl (by constructor <;> norm_num [b₁]) rfl

/-- Nothing comes later than an interior point: the point `(1, 0)` is not on the boundary. -/
theorem not_isLater_interior :
    ¬ weight.IsLater halfPlaneOrientation B₁ (pt 0 (-1) le_rfl) (pt 1 0 zero_le_one) := fun h => by
  have h' : (1 : ℝ) = 0 := (isLater_halfPlane_iff.1 h).1
  norm_num at h'

/-! ### General position -/

/-- General position does not depend on the order of the two diagrams. -/
theorem isTransverse_comm {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
    {D M : SurfaceDiagram B} : weight.IsTransverse D M ↔ weight.IsTransverse M D := by
  constructor <;> intro h p hp <;> obtain ⟨h1, h2, h3⟩ := h p ⟨hp.2, hp.1⟩
  · exact ⟨h2, h1, by rwa [union_comm]⟩
  · exact ⟨h2, h1, by rwa [union_comm]⟩

/-- The parabola arcs `x₀ = 1 - (x₁ - 1)²` and `x₀ = 1 - x₁²` are in general position: they
meet in the point `(3/4, 1/2)` only, and cross there. -/
theorem isTransverse_nextArc_midArc : weight.IsTransverse nextArc midArc := by
  rintro p ⟨h1, h0⟩
  obtain rfl : p = c₀ := eq_c₀_of_mem_arc h0 h1
  have hpos : (0 : ℝ) < c₀.1 0 := by
    show (0 : ℝ) < 3 / 4
    norm_num
  refine ⟨isArcAt_arc h1 hpos, isArcAt_arc h0 hpos, m₀, ?_⟩
  show IsCrossingAt (arc 1 ∪ arc 0) c₀ m₀
  rw [union_comm]
  exact isCrossingAt_c₀

/-- A parabola arc is not in general position with itself. -/
theorem not_isTransverse_midArc_midArc : ¬ weight.IsTransverse midArc midArc := fun h => by
  have hmem : pt 0 1 le_rfl ∈ arc 0 := by
    show (0 : ℝ) = 1 - (1 - 0) ^ 2
    norm_num
  have hint := isInteriorPoint_of_isArcAt (h (pt 0 1 le_rfl) ⟨hmem, hmem⟩).1
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
    ((isBoundaryPoint_halfSpace_iff _).2 rfl)

/-! ### The weight -/

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The empty diagram has weight `0` with respect to every diagram. -/
theorem weight_emptyDiagram (o : Manifold.Orientation (𝓡∂ 2) F) (M : SurfaceDiagram B) :
    weight o M (emptyDiagram B) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨emptyDiagram B, M, IsotopicB.refl _, IsotopicB.refl _,
    fun _ hp => absurd hp.1 (notMem_empty _), fun _ hp => absurd hp (notMem_empty _),
    by rw [emptyDiagram_carrier, empty_inter, encard_empty]; rfl⟩)

/-- Every diagram has weight `0` with respect to the empty multicurve. -/
theorem weight_emptyDiagram_left (o : Manifold.Orientation (𝓡∂ 2) F) (D : SurfaceDiagram B) :
    weight o (emptyDiagram B) D = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨D, emptyDiagram B, IsotopicB.refl _, IsotopicB.refl _,
    fun _ hp => absurd hp.2 (notMem_empty _), fun _ _ _ hq => absurd hq (notMem_empty _),
    by rw [emptyDiagram_carrier, inter_empty, encard_empty]; rfl⟩)

/-- The weight depends only on the isotopy class of the diagram. -/
theorem weight_congr_right (o : Manifold.Orientation (𝓡∂ 2) F) (M : SurfaceDiagram B)
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') : weight o M D = weight o M D' := by
  refine congrArg sInf (Set.ext fun n => ⟨?_, ?_⟩)
  · rintro ⟨D₁, M₁, hD, hM, hrest⟩
    exact ⟨D₁, M₁, h.symm.trans hD, hM, hrest⟩
  · rintro ⟨D₁, M₁, hD, hM, hrest⟩
    exact ⟨D₁, M₁, h.trans hD, hM, hrest⟩

/-- The weight depends only on the isotopy class of the multicurve. -/
theorem weight_congr_left (o : Manifold.Orientation (𝓡∂ 2) F) {M M' : SurfaceDiagram B}
    (D : SurfaceDiagram B) (h : M.IsotopicB M') : weight o M D = weight o M' D := by
  refine congrArg sInf (Set.ext fun n => ⟨?_, ?_⟩)
  · rintro ⟨D₁, M₁, hD, hM, hrest⟩
    exact ⟨D₁, M₁, hD, h.symm.trans hM, hrest⟩
  · rintro ⟨D₁, M₁, hD, hM, hrest⟩
    exact ⟨D₁, M₁, hD, h.trans hM, hrest⟩

end General

/-- On one interval of the boundary of the half-plane without marked points, the lower of two
points comes later. -/
theorem isLater_of_mem_connectedComponentIn {B : Set (EuclideanHalfSpace 2)}
    {p q : EuclideanHalfSpace 2}
    (h : q ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B) p)
    (hlt : q.1 1 < p.1 1) : weight.IsLater halfPlaneOrientation B q p := by
  obtain ⟨hp0, hq0, hfree⟩ := notMem_of_mem_connectedComponentIn_boundary_diff h
  exact isLater_halfPlane_iff.2 ⟨hp0, hq0, hlt, fun z hz0 hz => hfree z hz0 (Icc_subset_uIcc' hz)⟩

/-- **A weight.**  On the half-plane marked at `(0, 1/2)`, the weight of the parabola arc from
`(0, 0)` to `(0, 2)` with respect to the parabola arc from `(0, -1)` to `(0, 1)` is `1`.  In the
given position the second arc lies over the first, its ends being the lower ones on both sides
of the marked point, and the two arcs cross once; in every such position the ends of the two
arcs alternate along the boundary, so that the arcs meet. -/
theorem weight_midArc_nextArc : weight halfPlaneOrientation midArc nextArc = 1 := by
  have h1 : (1 : ℕ) ∈ {n : ℕ | ∃ D' M' : SurfaceDiagram B₁, nextArc.IsotopicB D' ∧
      midArc.IsotopicB M' ∧ weight.IsTransverse D' M' ∧
      (∀ p ∈ D'.carrier, ∀ q ∈ M'.carrier, (𝓡∂ 2).IsBoundaryPoint p →
        q ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B₁) p →
        weight.IsLater halfPlaneOrientation B₁ q p) ∧
      (D'.carrier ∩ M'.carrier).encard = n} := by
    refine ⟨nextArc, midArc, IsotopicB.refl _, IsotopicB.refl _, isTransverse_nextArc_midArc,
      fun p hp q hq _ hcomp => ?_, ?_⟩
    · obtain ⟨hp0, hq0, hfree⟩ := notMem_of_mem_connectedComponentIn_boundary_diff hcomp
      rcases eq_pt_of_mem_arc hp hp0 with rfl | rfl <;>
        rcases eq_pt_of_mem_arc hq hq0 with rfl | rfl
      · exact isLater_of_mem_connectedComponentIn hcomp (by norm_num)
      · exact isLater_of_mem_connectedComponentIn hcomp (by norm_num)
      · exact absurd rfl (hfree b₁ rfl (by constructor <;> norm_num [b₁]))
      · exact isLater_of_mem_connectedComponentIn hcomp (by norm_num)
    · show (arc 1 ∩ arc 0).encard = 1
      rw [arc_one_inter_arc_zero, encard_singleton]
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ ?_)
  rintro n ⟨D', M', hD, hM, -, hord, hn⟩
  have hne : (D'.carrier ∩ M'.carrier).Nonempty := by
    refine inter_nonempty_of_isotopicB hD hM (c := 1) (c' := 0) rfl rfl (b := b₁) rfl rfl
      (by norm_num [b₁]) (by norm_num [b₁]) (by norm_num [b₁]) (by norm_num [b₁])
      fun d m hd hm hside => ?_
    have hdb : (𝓡∂ 2).IsBoundaryPoint (pt 0 d le_rfl) := (isBoundaryPoint_halfSpace_iff _).2 rfl
    have hmb : (𝓡∂ 2).IsBoundaryPoint (pt 0 m le_rfl) := (isBoundaryPoint_halfSpace_iff _).2 rfl
    have hd' : d ≠ 1 / 2 := fun h => (D'.end_mem _ hd hdb).1 (by rw [h]; rfl)
    have hm' : m ≠ 1 / 2 := fun h => (M'.end_mem _ hm hmb).1 (by rw [h]; rfl)
    have hcomp : pt 0 m le_rfl ∈ connectedComponentIn
        ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B₁) (pt 0 d le_rfl) := by
      refine mem_connectedComponentIn_boundary_diff rfl rfl fun z _ hz hB => ?_
      rw [show z = b₁ from hB] at hz
      have hz' : (1 / 2 : ℝ) ∈ uIcc d m := hz
      have hside' : d < 1 / 2 ↔ m < 1 / 2 := hside
      rcases lt_or_gt_of_ne hd' with h | h
      · exact absurd hz'.2 (not_le.2 (max_lt h (hside'.1 h)))
      · have hm'' : 1 / 2 < m :=
          lt_of_le_of_ne (not_lt.1 fun hh => lt_asymm h (hside'.2 hh)) (Ne.symm hm')
        exact absurd hz'.1 (not_le.2 (lt_min h hm''))
    exact (isLater_halfPlane_iff.1 (hord _ hd _ hm hdb hcomp)).2.2.1
  have hn0 : n ≠ 0 := fun h0 => by
    rw [h0] at hn
    exact hne.ne_empty (encard_eq_zero.1 hn)
  exact Nat.one_le_iff_ne_zero.2 hn0

/-- **A weight.**  On the half-plane marked at `(0, 1/2)`, the weight of the parabola arc from
`(0, 2)` to `(0, 4)` with respect to the parabola arc from `(0, -1)` to `(0, 1)` is `0`: the two
arcs do not meet, and the end `(0, 1)` lies below the ends `(0, 2)` and `(0, 4)`, which are on
the same side of the marked point. -/
theorem weight_midArc_farArc : weight halfPlaneOrientation midArc farArc = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨farArc, midArc, IsotopicB.refl _, IsotopicB.refl _,
    fun p hp => ?_, fun p hp q hq _ hcomp => ?_, ?_⟩)
  · have hp' : p ∈ arc 3 ∩ arc 0 := hp
    rw [arc_three_inter_arc_zero] at hp'
    exact absurd hp' (notMem_empty p)
  · obtain ⟨hp0, hq0, -⟩ := notMem_of_mem_connectedComponentIn_boundary_diff hcomp
    rcases eq_pt_of_mem_arc hp hp0 with rfl | rfl <;>
      rcases eq_pt_of_mem_arc hq hq0 with rfl | rfl <;>
      exact isLater_of_mem_connectedComponentIn hcomp (by norm_num)
  · show (arc 3 ∩ arc 0).encard = ((0 : ℕ) : ℕ∞)
    rw [arc_three_inter_arc_zero, encard_empty]
    rfl

/-- **A weight attained after an isotopy.**  With the two arcs of the last test exchanged the
weight is again `0`, but not in the given position: the ends `(0, 2)` and `(0, 4)` of the arc
that now lies over the other come before its end `(0, 1)`.  The homothety of ratio `1/8` about
the marked point `(0, 1/2)` moves them below `(0, 1)`, and the shrunken arc does not meet the
other. -/
theorem weight_farArc_midArc : weight halfPlaneOrientation farArc midArc = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨midArc, scaled (1 / 8) farArc, IsotopicB.refl _,
    isotopic_scaled _ _, fun p hp => ?_, fun p hp q hq _ hcomp => ?_, ?_⟩)
  · rw [disjoint_midArc_scaled_farArc] at hp
    exact absurd hp (notMem_empty p)
  · obtain ⟨hp0, -, hfree⟩ := notMem_of_mem_connectedComponentIn_boundary_diff hcomp
    obtain ⟨hq1, hq2⟩ := lt_one_of_mem_scaled_farArc hq
    rcases eq_pt_of_mem_arc hp hp0 with rfl | rfl
    · exact isLater_of_mem_connectedComponentIn hcomp (by
        show q.1 1 < 0 + 1
        linarith)
    · refine absurd rfl (hfree b₁ rfl ⟨?_, ?_⟩)
      · show min ((0 : ℝ) + -1) (q.1 1) ≤ 1 / 2
        exact (min_le_left _ _).trans (by norm_num)
      · show (1 / 2 : ℝ) ≤ max (0 + -1) (q.1 1)
        exact hq1.le.trans (le_max_right _ _)
  · rw [disjoint_midArc_scaled_farArc, encard_empty]
    rfl

end Skein.DiagramWeightSanity
