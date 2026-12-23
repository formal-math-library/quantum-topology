import Canon.Lemmas.Manifold.HalfSpaceCollar
import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.Surface.AnnulusIdealArcs
import Canon.Lemmas.Topology.IccOpenInterval
import Canon.Manifold.Models.ClosedBallBoundaryArc
import Canon.Manifold.Models.ClosedBallSegment
import Canon.Skein.GeneralizedMarkedSurfaceIdealArc
import Canon.Skein.GeneralizedMarkedSurfacePLink.Sanity

/-!
# Tests for `Skein.PointedSurface.IsIdealArc`

* The setting: a surface with an ideal arc is compact, and every component of its boundary
  contains a puncture.
* Explicit form, in that setting: the conditions on the boundary points and on the interior of
  the closed interval are conditions at `0` and `1` and at the points strictly between them.
  Since the closed interval is compact, a smooth map which sends the ends to punctures is an
  embedding of the open interval into the punctured surface as soon as it is an injective
  immersion there with no puncture as a value.
* Properties: an ideal arc contains no puncture; it is not empty, it is connected, and as a
  space it is the open interval; it is not compact; its closure adds to it its ends, which are
  one or two punctures.
* Link with `Skein.PointedSurface.IsPLink`: the image of the open interval under a
  `P`-arc is an ideal arc.
* Examples in the closed disc. The bigon, with the punctures `west` and `east`: the diameter
  without its ends, the arc joining the two punctures. The polygon `P₄`, with the four punctures
  `(±1/4, ±√15/4)`: the chords `x = 1/4` and `x = -1/4` without their ends, two disjoint ideal
  arcs with different ends. The monogon, with the puncture `east`: the boundary circle without
  `east`, an ideal arc in the boundary with both ends at the one puncture. The whole boundary
  circle is compact, so it is not an ideal arc.
* Examples in the closed annulus `circle × [0, 1]`, with one puncture on each of its two boundary
  circles: the radial arc between the two punctures without its ends; the boundary circle
  `circle × {0}` without its puncture, an ideal arc with both ends at one puncture.
* Non-examples in the annulus: the radial arc with its ends, which contains punctures; the radial
  arc without its ends when its middle point is a puncture, or when its upper end is not a
  puncture.
* Outside the setting: when no puncture is on the boundary circle of the disc, or none on the
  circle `circle × {1}` of the annulus, no subset is an ideal arc; the closed half-plane, which
  is not compact, has no ideal arc.
-/

namespace Skein.PointedSurface.IdealArcSanity

open Manifold Set Topology
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F} {A : Set F}

/-- **The setting.** A surface which has an ideal arc is compact. -/
theorem compactSpace_of_isIdealArc (h : S.IsIdealArc A) : CompactSpace F :=
  h.1

/-- **The setting.** On a surface which has an ideal arc, every boundary point is in the same
component of the boundary as some puncture. -/
theorem exists_marked_of_isIdealArc (h : S.IsIdealArc A) {x : F}
    (hx : x ∈ (𝓡∂ 2).boundary F) :
    ∃ v ∈ S.marked, v ∈ (𝓡∂ 2).boundary F ∧
      connectedComponentIn ((𝓡∂ 2).boundary F) v = connectedComponentIn ((𝓡∂ 2).boundary F) x := by
  obtain ⟨v, hv, hvx⟩ := h.2.1 x hx
  exact ⟨v, hv, connectedComponentIn_subset _ _ hvx, (connectedComponentIn_eq hvx).symm⟩

/-- **Explicit form.** On a compact surface with a puncture on every component of the boundary,
the boundary points of the closed interval being `0` and `1` and its interior the open interval:
a subset `A` is an ideal arc exactly when it is the image of the points strictly between `0` and
`1` under a smooth map `a` of the closed interval which sends `0` and `1` to punctures, which at
every point strictly between `0` and `1` takes no puncture as a value and has injective
differential, and whose restriction to these points is a topological embedding. -/
theorem isIdealArc_iff [CompactSpace F]
    (hV : ∀ x ∈ (𝓡∂ 2).boundary F,
      ∃ v ∈ S.marked, v ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x) :
    S.IsIdealArc A ↔
      ∃ a : Icc (0 : ℝ) 1 → F, ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ a ∧
        (∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → a t ∈ S.marked) ∧
        (∀ t : Icc (0 : ℝ) 1, 0 < (t : ℝ) → (t : ℝ) < 1 →
          a t ∉ S.marked ∧ Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) a t)) ∧
        IsEmbedding (fun t : {t : Icc (0 : ℝ) 1 // 0 < (t : ℝ) ∧ (t : ℝ) < 1} => a t) ∧
        A = a '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
  unfold IsIdealArc
  rw [interior_Icc_eq_setOf]
  refine ⟨fun h => ?_, fun h => ⟨inferInstance, hV, ?_⟩⟩
  · obtain ⟨-, -, a, ha, hend, hint, hemb, hA⟩ := h
    exact ⟨a, ha, fun t ht => hend t ((mem_boundary_Icc_iff t).2 ht),
      fun t h0 h1 => hint t ⟨h0, h1⟩, hemb, hA⟩
  · obtain ⟨a, ha, hend, hint, hemb, hA⟩ := h
    exact ⟨a, ha, fun t ht => hend t ((mem_boundary_Icc_iff t).1 ht),
      fun t ht => hint t ht.1 ht.2, hemb, hA⟩

/-- The parametrisation of an ideal arc, in explicit form. -/
theorem exists_of_isIdealArc (h : S.IsIdealArc A) :
    ∃ a : Icc (0 : ℝ) 1 → F, ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ a ∧
      (∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → a t ∈ S.marked) ∧
      (∀ t : Icc (0 : ℝ) 1, 0 < (t : ℝ) → (t : ℝ) < 1 →
        a t ∉ S.marked ∧ Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) a t)) ∧
      IsEmbedding (fun t : {t : Icc (0 : ℝ) 1 // 0 < (t : ℝ) ∧ (t : ℝ) < 1} => a t) ∧
      A = a '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} :=
  haveI := h.1
  (isIdealArc_iff h.2.1).1 h

/-- An ideal arc contains no puncture: it lies in the punctured surface. -/
theorem disjoint_marked_of_isIdealArc (h : S.IsIdealArc A) : Disjoint A (S.marked : Set F) := by
  obtain ⟨a, -, -, hint, -, rfl⟩ := exists_of_isIdealArc h
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ hm
  exact (hint t ht.1 ht.2).1 (Finset.mem_coe.1 hm)

/-- An ideal arc is connected, and in particular not empty. -/
theorem isConnected_of_isIdealArc (h : S.IsIdealArc A) : IsConnected A := by
  obtain ⟨a, ha, -, -, -, rfl⟩ := exists_of_isIdealArc h
  exact isConnected_setOf_pos_lt_one.image a ha.continuous.continuousOn

/-- As a topological space, an ideal arc is the open interval. -/
theorem nonempty_homeomorph_of_isIdealArc (h : S.IsIdealArc A) :
    Nonempty (Ioo (0 : ℝ) 1 ≃ₜ A) := by
  obtain ⟨a, -, -, -, hemb, rfl⟩ := exists_of_isIdealArc h
  exact ⟨homeomorphSetOfPosLtOne.trans
    (hemb.toHomeomorph.trans (Homeomorph.setCongr (image_eq_range a _).symm))⟩

/-- **The ends of an ideal arc.** The closure of an ideal arc adds to it two punctures, its
ends, which may be one and the same puncture. -/
theorem exists_closure_eq_of_isIdealArc (h : S.IsIdealArc A) :
    ∃ p ∈ S.marked, ∃ q ∈ S.marked, closure A = A ∪ {p, q} := by
  obtain ⟨a, ha, hend, -, -, rfl⟩ := exists_of_isIdealArc h
  refine ⟨a ⊥, hend ⊥ (Or.inl rfl), a ⊤, hend ⊤ (Or.inr rfl), ?_⟩
  have hr : range a = a '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} ∪ {a ⊥, a ⊤} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1
      · exact Or.inl ⟨t, ht, rfl⟩
      · rcases not_and_or.1 ht with h0 | h1
        · exact Or.inr (Or.inl (congrArg a (Subtype.ext (le_antisymm (not_lt.1 h0) t.2.1))))
        · exact Or.inr (Or.inr (congrArg a (Subtype.ext (le_antisymm t.2.2 (not_lt.1 h1)))))
    · rintro (⟨t, -, rfl⟩ | rfl | rfl)
      exacts [mem_range_self t, mem_range_self _, mem_range_self _]
  rw [← hr]
  refine Subset.antisymm
    (closure_minimal (image_subset_range _ _) (isCompact_range ha.continuous).isClosed) ?_
  rintro _ ⟨t, rfl⟩
  exact image_closure_subset_closure_image ha.continuous
    (mem_image_of_mem a (dense_setOf_pos_lt_one t))

/-- The closure of an ideal arc adds only punctures to it. -/
theorem closure_subset_of_isIdealArc (h : S.IsIdealArc A) :
    closure A ⊆ A ∪ (S.marked : Set F) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_closure_eq_of_isIdealArc h
  rw [hpq]
  refine union_subset_union_right A ?_
  rintro x (rfl | rfl)
  exacts [Finset.mem_coe.2 hp, Finset.mem_coe.2 hq]

/-- An ideal arc is not compact: its ends are missing. So no closed curve and no arc with its
ends is an ideal arc. -/
theorem not_isCompact_of_isIdealArc (h : S.IsIdealArc A) : ¬ IsCompact A := by
  intro hc
  obtain ⟨a, ha, hend, hint, -, rfl⟩ := exists_of_isIdealArc h
  have h0 : a ⊥ ∈ closure (a '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) :=
    image_closure_subset_closure_image ha.continuous
      (mem_image_of_mem a (dense_setOf_pos_lt_one ⊥))
  rw [hc.isClosed.closure_eq] at h0
  obtain ⟨t, ht, h1⟩ := h0
  exact (hint t ht.1 ht.2).1 (h1 ▸ hend ⊥ (Or.inl rfl))

/-- **Injectivity suffices.** On a compact surface with a puncture on every component of the
boundary, a subset is an ideal arc exactly when it is the image of the open interval under a
smooth map of the closed interval which sends the two ends to punctures and which on the open
interval takes no puncture as a value, is an immersion and is injective. -/
theorem isIdealArc_iff_injOn [CompactSpace F]
    (hV : ∀ x ∈ (𝓡∂ 2).boundary F,
      ∃ v ∈ S.marked, v ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x) :
    S.IsIdealArc A ↔
      ∃ a : Icc (0 : ℝ) 1 → F, ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ a ∧
        (∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → a t ∈ S.marked) ∧
        (∀ t : Icc (0 : ℝ) 1, 0 < (t : ℝ) → (t : ℝ) < 1 →
          a t ∉ S.marked ∧ Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) a t)) ∧
        InjOn a {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} ∧ A = a '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
  rw [isIdealArc_iff hV]
  constructor
  · rintro ⟨a, ha, hend, hint, hemb, hA⟩
    exact ⟨a, ha, hend, hint, fun s hs t ht hst =>
      congrArg Subtype.val (hemb.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) hst), hA⟩
  · rintro ⟨a, ha, hend, hint, hinj, hA⟩
    refine ⟨a, ha, hend, hint, ?_, hA⟩
    refine Topology.isEmbedding_restrict_of_injOn ha.continuous hinj fun x hx u hu hxu => ?_
    have hx' : (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
      rcases not_and_or.1 hx with h0 | h1
      · exact Or.inl (le_antisymm (not_lt.1 h0) x.2.1)
      · exact Or.inr (le_antisymm x.2.2 (not_lt.1 h1))
    exact (hint u hu.1 hu.2).1 (hxu ▸ hend x hx')

/-- **Link with `Skein.PointedSurface.IsPLink`.** On a compact surface with a marked
point on every component of the boundary, the image of the open interval under a `P`-arc is an
ideal arc of the surface punctured at the marked points. -/
theorem isIdealArc_of_isPLink [CompactSpace F]
    (hV : ∀ x ∈ (𝓡∂ 2).boundary F,
      ∃ v ∈ S.marked, v ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x)
    {α : Icc (0 : ℝ) 1 → F} (h : S.IsPLink (𝓡∂ 1) α) :
    S.IsIdealArc (α '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  rw [isIdealArc_iff_injOn hV]
  refine ⟨α, h.2.1, fun t ht => ?_, fun t h0 h1 => ?_, fun s hs t ht hst => ?_, rfl⟩
  · refine h.2.2.2.2.2 t ?_
    rw [boundary_Icc]
    rcases ht with ht | ht
    · exact Or.inl (Subtype.ext ht)
    · exact Or.inr (Subtype.ext ht)
  · exact ⟨h.2.2.2.2.1 t ((mem_interior_Icc_iff t).2 ⟨h0, h1⟩), h.2.2.1 t⟩
  · exact PLinkSanity.injOn_interior_of_isPLink h ((mem_interior_Icc_iff s).2 hs)
      ((mem_interior_Icc_iff t).2 ht) hst

/-- The empty set is not an ideal arc. -/
theorem not_isIdealArc_empty : ¬ S.IsIdealArc ∅ := fun hA =>
  (isConnected_of_isIdealArc hA).nonempty.ne_empty rfl

end Properties

section Disc

open Manifold.ClosedBall

/-- Every finite set of points of the closed disc is the set of punctures of a generalized marked
surface on the disc. -/
theorem exists_marked_eq {B : Set (ClosedBall 2)} (hB : B.Finite) :
    ∃ S : PointedSurface (ClosedBall 2), (S.marked : Set (ClosedBall 2)) = B :=
  ⟨⟨ClosedBall.orientation 2, hB.toFinset⟩, hB.coe_toFinset⟩

variable {S : PointedSurface (ClosedBall 2)}

/-- The boundary of the closed disc is one circle: a puncture on it is in the boundary component
of every boundary point. -/
theorem exists_marked_disc {v : ClosedBall 2} (hv : v ∈ S.marked) (hv1 : ‖v.val‖ = 1) :
    ∀ x ∈ (𝓡∂ 2).boundary (ClosedBall 2),
      ∃ v ∈ S.marked, v ∈ connectedComponentIn ((𝓡∂ 2).boundary (ClosedBall 2)) x :=
  fun x hx => ⟨v, hv, mem_connectedComponentIn_boundary_disc ((isBoundaryPoint_iff x).1 hx) hv1⟩

/-- **Chords of a polygon.** In the closed disc with all punctures on the boundary circle, the
chord between two different punctures, without its ends, is an ideal arc. -/
theorem isIdealArc_segment (hS : ∀ v ∈ S.marked, ‖v.val‖ = 1) {p q : ClosedBall 2}
    (hp : p ∈ S.marked) (hq : q ∈ S.marked) (hpq : p ≠ q) :
    S.IsIdealArc (segment p q '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  rw [isIdealArc_iff_injOn (exists_marked_disc hp (hS p hp))]
  refine ⟨segment p q, contMDiff_segment p q, fun t ht => ?_,
    fun t h0 h1 => ⟨fun hm => ?_, injective_mfderiv_segment hpq t⟩,
    (injective_segment hpq).injOn, rfl⟩
  · rcases ht with ht | ht
    · rw [show t = ⊥ from Subtype.ext ht, segment_bot]
      exact hp
    · rw [show t = ⊤ from Subtype.ext ht, segment_top]
      exact hq
  · exact (norm_val_segment_lt hpq t h0 h1).ne (hS _ hm)

/-- **Example: the bigon.** In the closed disc with the punctures `west` and `east`, the diameter
without its two ends, the arc joining the two punctures, is an ideal arc. -/
theorem isIdealArc_segment_west_east (h : (S.marked : Set (ClosedBall 2)) = {west, east}) :
    S.IsIdealArc (segment west east '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  have hm : ∀ p : ClosedBall 2, p ∈ S.marked ↔ p = west ∨ p = east := fun p => by
    rw [← Finset.mem_coe, h, mem_insert_iff, mem_singleton_iff]
  refine isIdealArc_segment (fun v hv => ?_) ((hm _).2 (Or.inl rfl)) ((hm _).2 (Or.inr rfl))
    west_ne_east
  rcases (hm v).1 hv with rfl | rfl
  exacts [norm_val_west, norm_val_east]

/-- The square of `1/4` is at most one. -/
theorem quarter_sq_le : ((1 : ℝ) / 4) ^ 2 ≤ 1 := by norm_num

/-- The square of `-1/4` is at most one. -/
theorem neg_quarter_sq_le : (-((1 : ℝ) / 4)) ^ 2 ≤ 1 := by norm_num

/-- The four punctures of the polygon `P₄`: the points `(±1/4, ±√15/4)` of the boundary circle of
the closed disc. -/
def polygonFour : Set (ClosedBall 2) :=
  {lowerPoint (1 / 4) quarter_sq_le, upperPoint (1 / 4) quarter_sq_le,
    lowerPoint (-(1 / 4)) neg_quarter_sq_le, upperPoint (-(1 / 4)) neg_quarter_sq_le}

/-- The puncture of `P₄` at the upper end of the chord `x = 1/4` is the point `(1/4, √15/4)`. -/
theorem val_upperPoint_quarter :
    (upperPoint (1 / 4) quarter_sq_le).val 0 = 1 / 4 ∧
      (upperPoint (1 / 4) quarter_sq_le).val 1 = Real.sqrt 15 / 4 := by
  refine ⟨rfl, ?_⟩
  change Real.sqrt (1 - (1 / 4) ^ 2) = Real.sqrt 15 / 4
  rw [show (1 - (1 / 4) ^ 2 : ℝ) = 15 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- The four punctures of `P₄` are four different points of the boundary circle. -/
theorem ncard_polygonFour : polygonFour.ncard = 4 ∧ ∀ v ∈ polygonFour, ‖v.val‖ = 1 := by
  have h1 : lowerPoint (1 / 4) quarter_sq_le ≠ upperPoint (1 / 4) quarter_sq_le :=
    lowerPoint_ne_upperPoint (by norm_num)
  have h2 : lowerPoint (-(1 / 4)) neg_quarter_sq_le ≠ upperPoint (-(1 / 4)) neg_quarter_sq_le :=
    lowerPoint_ne_upperPoint (by norm_num)
  have h3 : ∀ p q : ClosedBall 2, p.val 0 = 1 / 4 → q.val 0 = -(1 / 4) → p ≠ q :=
    fun p q hp hq => val_zero_ne_of_ne (by rw [hp, hq]; norm_num)
  refine ⟨?_, ?_⟩
  · rw [polygonFour, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair h2]
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨h3 _ _ rfl rfl, h3 _ _ rfl rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨h1, h3 _ _ rfl rfl, h3 _ _ rfl rfl⟩
  · rintro v (rfl | rfl | rfl | rfl)
    exacts [norm_val_lowerPoint _ _, norm_val_upperPoint _ _, norm_val_lowerPoint _ _,
      norm_val_upperPoint _ _]

/-- **Example: the polygon `P₄`.** In the closed disc with the four punctures `(±1/4, ±√15/4)`,
the chord `x = 1/4` without its two ends is an ideal arc. -/
theorem isIdealArc_chord_quarter (h : (S.marked : Set (ClosedBall 2)) = polygonFour) :
    S.IsIdealArc (chord (1 / 4) quarter_sq_le '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  have hm : ∀ p : ClosedBall 2, p ∈ S.marked ↔ p ∈ polygonFour := fun p => by
    rw [← h]
    exact Finset.mem_coe.symm
  exact isIdealArc_segment (fun v hv => ncard_polygonFour.2 v ((hm v).1 hv))
    ((hm _).2 (Or.inl rfl)) ((hm _).2 (Or.inr (Or.inl rfl))) (lowerPoint_ne_upperPoint (by norm_num))

/-- **Example: the polygon `P₄`.** In the closed disc with the four punctures `(±1/4, ±√15/4)`,
the chord `x = -1/4` without its two ends is an ideal arc. -/
theorem isIdealArc_chord_neg_quarter (h : (S.marked : Set (ClosedBall 2)) = polygonFour) :
    S.IsIdealArc (chord (-(1 / 4)) neg_quarter_sq_le '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  have hm : ∀ p : ClosedBall 2, p ∈ S.marked ↔ p ∈ polygonFour := fun p => by
    rw [← h]
    exact Finset.mem_coe.symm
  exact isIdealArc_segment (fun v hv => ncard_polygonFour.2 v ((hm v).1 hv))
    ((hm _).2 (Or.inr (Or.inr (Or.inl rfl)))) ((hm _).2 (Or.inr (Or.inr (Or.inr rfl))))
    (lowerPoint_ne_upperPoint (by norm_num))

/-- The two ideal arcs `x = 1/4` and `x = -1/4` of the polygon `P₄` are disjoint, and so are
their closures: they have no end in common. -/
theorem disjoint_chord_quarter :
    Disjoint (range (chord (1 / 4) quarter_sq_le)) (range (chord (-(1 / 4)) neg_quarter_sq_le)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h1 := congrArg (fun p : ClosedBall 2 => p.val 0) ht
  simp only [val_chord_zero] at h1
  norm_num at h1

/-- **Example: the monogon.** In the closed disc with the one puncture `east`, the boundary
circle without `east` is an ideal arc: it lies in the boundary, and its two ends are at the same
puncture. -/
theorem isIdealArc_boundaryArc (h : (S.marked : Set (ClosedBall 2)) = {east}) :
    S.IsIdealArc (boundaryArc '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  have hm : ∀ p : ClosedBall 2, p ∈ S.marked ↔ p = east := fun p => by
    rw [← Finset.mem_coe, h, mem_singleton_iff]
  rw [isIdealArc_iff_injOn (exists_marked_disc ((hm east).2 rfl) norm_val_east)]
  refine ⟨boundaryArc, contMDiff_boundaryArc, fun t ht => (hm _).2 ?_,
    fun t h0 h1 => ⟨fun hmem => ?_, injective_mfderiv_boundaryArc t⟩, injOn_boundaryArc, rfl⟩
  · rcases ht with ht | ht
    · rw [show t = ⊥ from Subtype.ext ht, boundaryArc_bot]
    · rw [show t = ⊤ from Subtype.ext ht, boundaryArc_top]
  · rcases (boundaryArc_eq_east_iff t).1 ((hm _).1 hmem) with rfl | rfl
    · exact lt_irrefl _ h0
    · exact lt_irrefl _ h1

/-- **Non-example.** The whole boundary circle of the disc is not an ideal arc: it is compact. -/
theorem not_isIdealArc_range_boundaryArc : ¬ S.IsIdealArc (range boundaryArc) := fun hA =>
  not_isCompact_of_isIdealArc hA (isCompact_range contMDiff_boundaryArc.continuous)

/-- **Outside the setting.** When no puncture of the closed disc is on its boundary circle, no
subset of the disc is an ideal arc. -/
theorem not_isIdealArc_of_forall_norm_lt (hS : ∀ v ∈ S.marked, ‖v.val‖ < 1)
    (A : Set (ClosedBall 2)) : ¬ S.IsIdealArc A := fun hA => by
  obtain ⟨v, hv, hvb, -⟩ := exists_marked_of_isIdealArc hA
    (x := east) ((isBoundaryPoint_iff east).2 norm_val_east)
  exact (hS v hv).ne ((isBoundaryPoint_iff v).1 hvb)

end Disc

section Annulus

open Surface.CutExamples

variable {S : PointedSurface Annulus}

/-- **Example: the annulus.** In the closed annulus with one puncture on each boundary circle,
at the angle `0`, the radial arc between the two punctures, without its two ends, is an ideal
arc. -/
theorem isIdealArc_annulusRadialArc
    (h : (S.marked : Set Annulus) = {annulusPt 0, annulusTopPt 0}) :
    S.IsIdealArc (annulusRadialArc 0 '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  have hm : ∀ p : Annulus, p ∈ S.marked ↔ p = annulusPt 0 ∨ p = annulusTopPt 0 := fun p => by
    rw [← Finset.mem_coe, h, mem_insert_iff, mem_singleton_iff]
  rw [isIdealArc_iff_injOn (exists_mem_connectedComponentIn_boundary_annulus
    ((hm _).2 (Or.inl rfl)) ((hm _).2 (Or.inr rfl)))]
  refine ⟨annulusRadialArc 0, contMDiff_annulusRadialArc 0, fun t ht => (hm _).2 ?_,
    fun t h0 h1 => ⟨fun hmem => annulusRadialArc_notMem_boundary 0 t h0 h1 ?_,
      injective_mfderiv_annulusRadialArc 0 t⟩, (injective_annulusRadialArc 0).injOn, rfl⟩
  · rcases ht with ht | ht
    · exact Or.inl (by rw [show t = ⊥ from Subtype.ext ht, annulusRadialArc_bot])
    · exact Or.inr (by rw [show t = ⊤ from Subtype.ext ht, annulusRadialArc_top])
  · rcases (hm _).1 hmem with h2 | h2
    · rw [h2]
      exact annulusPt_mem_boundary 0
    · rw [h2]
      exact annulusTopPt_mem_boundary 0

/-- **Example: both ends at one puncture.** In the closed annulus with one puncture on each
boundary circle, at the angle `0`, the circle `circle × {0}` without its puncture is an ideal
arc: it lies in the boundary, and its two ends are at the same puncture. -/
theorem isIdealArc_annulusCircleArc_two_pi
    (h : (S.marked : Set Annulus) = {annulusPt 0, annulusTopPt 0}) :
    S.IsIdealArc (annulusCircleArc (2 * π) '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := by
  have hm : ∀ p : Annulus, p ∈ S.marked ↔ p = annulusPt 0 ∨ p = annulusTopPt 0 := fun p => by
    rw [← Finset.mem_coe, h, mem_insert_iff, mem_singleton_iff]
  rw [isIdealArc_iff_injOn (exists_mem_connectedComponentIn_boundary_annulus
    ((hm _).2 (Or.inl rfl)) ((hm _).2 (Or.inr rfl)))]
  refine ⟨annulusCircleArc (2 * π), contMDiff_annulusCircleArc _, fun t ht => (hm _).2 ?_,
    fun t h0 h1 => ⟨fun hmem => ?_,
      injective_mfderiv_annulusCircleArc (by positivity) t⟩, fun s hs t ht hst => ?_, rfl⟩
  · rcases ht with ht | ht
    · exact Or.inl (by rw [show t = ⊥ from Subtype.ext ht, annulusCircleArc_bot])
    · exact Or.inl (by rw [show t = ⊤ from Subtype.ext ht, annulusCircleArc_two_pi_top])
  · rcases (hm _).1 hmem with h2 | h2
    · rw [← annulusCircleArc_bot (2 * π), annulusCircleArc_two_pi_eq_iff] at h2
      rcases h2 with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact lt_irrefl _ h0
      · exact lt_irrefl _ h0
      · exact lt_irrefl _ h1
    · exact annulusTopPt_ne_annulusPt 0 _ h2.symm
  · rcases (annulusCircleArc_two_pi_eq_iff s t).1 hst with h2 | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h2
    · exact absurd hs.1 (lt_irrefl _)
    · exact absurd hs.2 (lt_irrefl _)

/-- **Non-example.** In the annulus with one puncture on each boundary circle, the radial arc
between the punctures with its two ends is not an ideal arc: it contains the punctures. -/
theorem not_isIdealArc_range_annulusRadialArc
    (h : (S.marked : Set Annulus) = {annulusPt 0, annulusTopPt 0}) :
    ¬ S.IsIdealArc (range (annulusRadialArc 0)) := fun hA =>
  Set.disjoint_left.1 (disjoint_marked_of_isIdealArc hA) ⟨⊥, annulusRadialArc_bot 0⟩
    (h ▸ mem_insert (annulusPt 0) {annulusTopPt 0})

/-- **Non-example.** When the middle point of the radial arc is a puncture, the radial arc
without its two ends is not an ideal arc. -/
theorem not_isIdealArc_annulusRadialArc_of_mid_mem
    (h : annulusRadialArc 0 ⟨1 / 2, by norm_num, by norm_num⟩ ∈ S.marked) :
    ¬ S.IsIdealArc (annulusRadialArc 0 '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := fun hA =>
  Set.disjoint_left.1 (disjoint_marked_of_isIdealArc hA)
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, rfl⟩ (Finset.mem_coe.2 h)

/-- **Non-example.** When the puncture of the circle `circle × {1}` is at the angle `1`, the
radial arc at the angle `0` without its two ends is not an ideal arc: its upper end is not a
puncture. -/
theorem not_isIdealArc_annulusRadialArc_of_top_notMem
    (h : (S.marked : Set Annulus) = {annulusPt 0, annulusTopPt 1}) :
    ¬ S.IsIdealArc (annulusRadialArc 0 '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) := fun hA => by
  have h2 : annulusRadialArc 0 ⊤ ∈
      closure (annulusRadialArc 0 '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}) :=
    image_closure_subset_closure_image (contMDiff_annulusRadialArc 0).continuous
      (mem_image_of_mem _ (dense_setOf_pos_lt_one ⊤))
  rcases closure_subset_of_isIdealArc hA h2 with ⟨t, ht, h3⟩ | h3
  · have h4 : (t : ℝ) = 1 := congrArg Subtype.val (injective_annulusRadialArc 0 h3)
    exact ht.2.ne h4
  · rw [annulusRadialArc_top, h] at h3
    rcases h3 with h3 | h3
    · exact annulusTopPt_ne_annulusPt 0 0 h3
    · have h5 : (0 : ℝ) = 1 := injOn_annulusTopPt (by norm_num) (by norm_num) h3
      exact zero_ne_one h5

/-- **Outside the setting.** When no puncture of the annulus is on the circle `circle × {1}`, no
subset of the annulus is an ideal arc: with two punctures on the circle `circle × {0}`, the arc
of this circle between them is not one. -/
theorem not_isIdealArc_of_forall_annulusHeight_ne (hS : ∀ v ∈ S.marked, annulusHeight v ≠ 1)
    (A : Set Annulus) : ¬ S.IsIdealArc A := fun hA => by
  obtain ⟨v, hv, h1⟩ := hA.2.1 _ (annulusTopPt_mem_boundary 0)
  rw [connectedComponentIn_boundary_annulusTopPt] at h1
  obtain ⟨u, rfl⟩ := h1
  exact hS _ hv (annulusHeight_annulusTopPt u)

end Annulus

section HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Outside the setting.** The closed half-plane is not compact, so none of its subsets is an
ideal arc, for any set of punctures: the half circle from `south` to `north` without its two
ends is not one. -/
theorem not_isIdealArc_halfPlane (S : PointedSurface (EuclideanHalfSpace 2))
    (A : Set (EuclideanHalfSpace 2)) : ¬ S.IsIdealArc A := fun hA =>
  HalfSpaceCollar.not_compactSpace (compactSpace_of_isIdealArc hA)

end HalfPlane

end Skein.PointedSurface.IdealArcSanity
