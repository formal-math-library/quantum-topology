import Canon.Lemmas.MarkedSurface.HalfPlaneCircleArcs
import Canon.Skein.GeneralizedMarkedSurfaceIntersectionNumber.Sanity
import Canon.Skein.GeneralizedMarkedSurfaceIntersectionVector

/-!
# Tests for `Skein.PointedSurface.intersectionVector`

* Properties: the values are natural numbers; a value is `0` exactly when the knot and the edge
  are disjoint, and `1` exactly when they have a single common point; the vector depends on the
  knot and on each edge through their images only, so a point is counted once however often it
  is passed; the vector of a subcollection is the restriction of the vector.
* Link with `Skein.PointedSurface.geometricIntersectionNumber`: for a `P`-knot the
  value at an edge is the number of the internal common points, the points which `µ` counts;
  for a `P`-knot in general position with a `P`-arc the value is at least `µ`, and it is `µ`,
  the knot being normal at that edge, exactly when no pair in the two `P`-isotopy classes has
  fewer internal common points.
* Example with a puncture: in the closed half-plane with the marked points `(0, 0)` and
  `(2, 0)`, the round circle about `(2, 0)` meets the segment between the two marked points
  once; it is normal, `µ = 1`: every knot in its class winds once around the puncture and so
  meets every arc in the class of the segment.
* Examples with marked points on the boundary line: the round circle about `(5/4, 0)` meets a
  parabola arc twice and another arc not at all, its vector is `(2, 0)`; it is not normal,
  since the first arc can be moved off the circle, `µ = 0`. The round circle about `(3, 0)`
  has the vector `0` on the same arcs and is normal. The circle about `(5/4, 0)` run twice has
  the same vector as the circle run once.
-/

namespace Skein.PointedSurface.IntersectionVectorSanity

open Manifold Set
open scoped Manifold ContDiff

section Properties

variable {F ι : Type*} {α α' : Circle → F} {Δ Δ' : ι → Icc (0 : ℝ) 1 → F}

/-- The values of an intersection vector are natural numbers. -/
theorem intersectionVector_nonneg (α : Circle → F) (Δ : ι → Icc (0 : ℝ) 1 → F) (a : ι) :
    0 ≤ intersectionVector α Δ a :=
  Int.natCast_nonneg _

/-- **Zero.** When the knot and the edge `a` have finitely many common points, the value at
`a` is `0` exactly when they are disjoint. -/
theorem intersectionVector_eq_zero_iff {a : ι} (hfin : (range α ∩ range (Δ a)).Finite) :
    intersectionVector α Δ a = 0 ↔ Disjoint (range α) (range (Δ a)) := by
  rw [intersectionVector, Int.natCast_eq_zero, Set.ncard_eq_zero hfin,
    Set.disjoint_iff_inter_eq_empty]

/-- **One.** The value at the edge `a` is `1` exactly when the knot and the edge have a single
common point. -/
theorem intersectionVector_eq_one_iff {a : ι} :
    intersectionVector α Δ a = 1 ↔ ∃! x, x ∈ range α ∧ x ∈ range (Δ a) := by
  rw [intersectionVector, Nat.cast_eq_one, Set.ncard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hmem : x ∈ range α ∩ range (Δ a) := hx ▸ mem_singleton x
    exact ⟨x, hmem, fun y hy => (hx ▸ hy : y ∈ ({x} : Set F))⟩
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, huniq⟩⟩

/-- **Images only.** The intersection vector depends on the knot and on each edge through
their images: a knot and an edge are identified with their images, and a point is counted
once, however often it is passed. -/
theorem intersectionVector_congr (hα : range α = range α')
    (hΔ : ∀ a, range (Δ a) = range (Δ' a)) :
    intersectionVector α Δ = intersectionVector α' Δ' := by
  funext a
  rw [intersectionVector, intersectionVector, hα, hΔ]

/-- **Subcollections.** The value at an edge does not depend on the other edges: the vector
of a subcollection, or of a collection indexed in another way, is the vector of the collection
taken at the same edges. -/
theorem intersectionVector_comp {κ : Type*} (α : Circle → F) (Δ : ι → Icc (0 : ℝ) 1 → F)
    (e : κ → ι) : intersectionVector α (Δ ∘ e) = intersectionVector α Δ ∘ e :=
  rfl

end Properties

section Surface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F} {ι : Type*} {α : Circle → F}
  {Δ : ι → Icc (0 : ℝ) 1 → F}

open IntersectionNumberSanity

/-- **Internal common points.** A `P`-knot does not pass through a marked point, so its common
points with an edge are the internal common points of the two, the points which the geometric
intersection number counts: the value of the vector at the edge is their number. -/
theorem intersectionVector_eq_encard_internalCommonPoints (hα : S.IsPLink (𝓡 1) α) {a : ι}
    (hfin : (range α ∩ range (Δ a)).Finite) :
    ((intersectionVector α Δ a).toNat : ℕ∞) = (S.internalCommonPoints α (Δ a)).encard := by
  have h1 : S.internalCommonPoints α (Δ a) = range α ∩ range (Δ a) := by
    rw [internalCommonPoints]
    refine sdiff_eq_left.2 (Set.disjoint_left.2 ?_)
    rintro x ⟨⟨z, rfl⟩, -⟩ hm
    exact hα.2.2.2.2.1 z (by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ z)
      (Finset.mem_coe.1 hm)
  rw [h1, intersectionVector, Int.toNat_natCast, hfin.cast_ncard_eq]

/-- **An upper bound for `µ`.** For a `P`-knot and an edge which is a `P`-arc, in general
position, the value of the vector at the edge is at least their geometric intersection
number. -/
theorem geometricIntersectionNumber_le_intersectionVector (hα : S.IsPLink (𝓡 1) α) {a : ι}
    (hΔ : S.IsPLink (𝓡∂ 1) (Δ a)) (ht : S.IsTransversePair (𝓡 1) (𝓡∂ 1) α (Δ a))
    (hfin : (range α ∩ range (Δ a)).Finite) :
    S.geometricIntersectionNumber (𝓡 1) (𝓡∂ 1) α (Δ a) ≤
      ((intersectionVector α Δ a).toNat : ℕ∞) := by
  rw [intersectionVector_eq_encard_internalCommonPoints hα hfin]
  exact geometricIntersectionNumber_le (isPIsotopic_refl hα) (isPIsotopic_refl hΔ) ht

/-- **Normal knots.** A `P`-knot in general position with an edge is normal at that edge, the
value of its vector being the geometric intersection number `µ` of the knot and the edge,
exactly when no transverse pair in the two `P`-isotopy classes has fewer internal common
points than the knot and the edge have common points. -/
theorem intersectionVector_eq_geometricIntersectionNumber_iff (hα : S.IsPLink (𝓡 1) α)
    {a : ι} (hΔ : S.IsPLink (𝓡∂ 1) (Δ a))
    (ht : S.IsTransversePair (𝓡 1) (𝓡∂ 1) α (Δ a))
    (hfin : (range α ∩ range (Δ a)).Finite) :
    ((intersectionVector α Δ a).toNat : ℕ∞) =
        S.geometricIntersectionNumber (𝓡 1) (𝓡∂ 1) α (Δ a) ↔
      ∀ (α' : Circle → F) (β' : Icc (0 : ℝ) 1 → F), S.IsPIsotopic (𝓡 1) α α' →
        S.IsPIsotopic (𝓡∂ 1) (Δ a) β' → S.IsTransversePair (𝓡 1) (𝓡∂ 1) α' β' →
          ((intersectionVector α Δ a).toNat : ℕ∞) ≤ (S.internalCommonPoints α' β').encard := by
  rw [← le_geometricIntersectionNumber_iff]
  exact ⟨fun h => h.le, fun h =>
    le_antisymm h (geometricIntersectionNumber_le_intersectionVector hα hΔ ht hfin)⟩

end Surface

section HalfPlane

open Manifold.HalfPlane IntersectionNumberSanity PLinkSanity

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

variable {S : PointedSurface (EuclideanHalfSpace 2)}

/-- **Example: one common point.** The round circle about `(2, 0)` and the segment from the
origin to `(2, 0)` have one common point: the intersection vector of the circle relative to
the collection of this one edge has the value `1`. -/
theorem intersectionVector_roundCircle_radialSegment :
    intersectionVector (roundCircle 2 one_le_two) ![radialSegment] = ![1] := by
  funext a
  fin_cases a
  change ((range (roundCircle 2 one_le_two) ∩ range radialSegment).ncard : ℤ) = 1
  rw [range_roundCircle_inter_range_radialSegment, Set.ncard_singleton]
  rfl

/-- In the closed half-plane whose marked points are the origin and `(2, 0)`, the round circle
about the puncture `(2, 0)` is a `P`-knot. -/
theorem isPLink_roundCircle_two
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin, radialSegment 1}) :
    S.IsPLink (𝓡 1) (roundCircle 2 one_le_two) := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_roundCircle 2 one_le_two, injective_mfderiv_roundCircle 2 one_le_two,
    (injective_roundCircle 2 one_le_two).injOn, fun z _ hm => ?_, fun z hz => ?_⟩
  · rcases (mem_marked_iff h _).1 hm with h1 | h1
    · have h2 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h1
      simp only [val_roundCircle_zero, val_origin_zero] at h2
      have h3 := circle_re_sq_add_im_sq z
      nlinarith [sq_nonneg (z : ℂ).im]
    · rw [mem_singleton_iff, radialSegment_one] at h1
      exact roundCircle_ne_center 2 one_le_two z h1
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
    exact hz.elim

/-- In the closed half-plane whose marked points are the origin and `(2, 0)`, the segment
between them is a `P`-arc. -/
theorem isPLink_radialSegment
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin, radialSegment 1}) :
    S.IsPLink (𝓡∂ 1) radialSegment := by
  rw [isPLink_iff_injOn]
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

/-- **Example: a normal knot around a puncture.** In the closed half-plane whose marked points
are the origin and `(2, 0)`, the round circle about the puncture `(2, 0)` is normal with
respect to the segment between the two marked points: the value `1` of its intersection vector
is the geometric intersection number. No `P`-isotopy removes the common point, since every
knot in the class of the circle winds once around the puncture, and so meets every arc from
the boundary line to the puncture. -/
theorem geometricIntersectionNumber_roundCircle_radialSegment
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin, radialSegment 1}) :
    S.geometricIntersectionNumber (𝓡 1) (𝓡∂ 1) (roundCircle 2 one_le_two)
        (![radialSegment] 0) =
      ((intersectionVector (roundCircle 2 one_le_two) ![radialSegment] 0).toNat : ℕ∞) := by
  have hα := isPLink_roundCircle_two h
  have hβ : S.IsPLink (𝓡∂ 1) (![radialSegment] 0) := isPLink_radialSegment h
  have hfin : (range (roundCircle 2 one_le_two) ∩ range (![radialSegment] 0)).Finite := by
    change (range (roundCircle 2 one_le_two) ∩ range radialSegment).Finite
    rw [range_roundCircle_inter_range_radialSegment]
    exact finite_singleton _
  have ht : S.IsTransversePair (𝓡 1) (𝓡∂ 1) (roundCircle 2 one_le_two) (![radialSegment] 0) :=
    fun z t e _ => by
      refine range_mfderiv_roundCircle_inf_range_mfderiv_radialSegment ?_ t
      have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) e
      simp only [val_roundCircle_one] at h1
      rw [h1]
      change radialPath t 1 = 0
      simp [radialPath]
  refine ((intersectionVector_eq_geometricIntersectionNumber_iff hα hβ ht hfin).2 ?_).symm
  intro α' β' hα' hβ' _
  rw [intersectionVector_roundCircle_radialSegment]
  change ((1 : ℕ) : ℕ∞) ≤ _
  rw [Nat.cast_one, one_le_encard_iff_nonempty]
  obtain ⟨g, hg, hl, h0, h1⟩ := hα'
  have hc : ∀ p, g p ≠ center 2 one_le_two := fun p e => by
    refine (hl p.1).2.2.2.2.1 p.2
      (by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) ?_
    rw [mem_marked_iff h]
    change g p ∈ ({origin, radialSegment 1} : Set (EuclideanHalfSpace 2))
    rw [e, ← radialSegment_one]
    exact mem_insert_of_mem _ rfl
  have b0 : (0 : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) :=
    (mem_boundary_Icc_iff 0).2 (Or.inl rfl)
  have b1 : (1 : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) :=
    (mem_boundary_Icc_iff 1).2 (Or.inr rfl)
  have e0 : β' 0 = origin := (apply_eq_of_isPIsotopic hβ' b0).symm.trans radialSegment_bot
  have e1 : β' 1 = center 2 one_le_two :=
    (apply_eq_of_isPIsotopic hβ' b1).symm.trans radialSegment_one
  obtain ⟨u, t, e⟩ := exists_eq_of_homotopy_roundCircle one_le_two hg.continuous hc h0
    (isPLink_of_isPIsotopic hβ').2.2.1.continuous (by rw [e0]; exact val_origin_zero) e1
  refine ⟨α' u, ⟨⟨u, rfl⟩, ⟨t, ?_⟩⟩, fun hm => ?_⟩
  · rw [← h1 u, e]
  · have hl1 := hl 1
    rw [show (fun c => g (1, c)) = α' from funext h1] at hl1
    exact hl1.2.2.2.2.1 u (by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
      (Finset.mem_coe.1 hm)

/-- **Example: two common points.** The round circle about `(5/4, 0)` meets the parabola arc
through its centre in two points and does not meet the parabola arc from `(0, 3/4)` to
`(0, 2)`: its intersection vector relative to these two edges is `(2, 0)`. -/
theorem intersectionVector_roundCircle_crossingParabola :
    intersectionVector (roundCircle (5 / 4) (by norm_num)) ![crossingParabola, topParabola] =
      ![2, 0] := by
  funext a
  fin_cases a
  · change ((range (roundCircle (5 / 4) (by norm_num)) ∩ range crossingParabola).ncard : ℤ) = 2
    rw [range_roundCircle_inter_range_crossingParabola, Set.ncard_pair crossingParabola_tenth_ne]
    rfl
  · change ((range (roundCircle (5 / 4) (by norm_num)) ∩ range topParabola).ncard : ℤ) = 0
    rw [disjoint_range_roundCircle_range_topParabola.inter_eq, Set.ncard_empty]
    rfl

/-- A round circle off the boundary line is a `P`-knot of the closed half-plane when all the
marked points lie on the boundary line. -/
theorem isPLink_roundCircle_of_lt (hS : ∀ m ∈ S.marked, m.val 0 = 0) {a : ℝ} (ha : 1 < a) :
    S.IsPLink (𝓡 1) (roundCircle a ha.le) := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_roundCircle a ha.le, injective_mfderiv_roundCircle a ha.le,
    (injective_roundCircle a ha.le).injOn, fun z _ hm => ?_, fun z hz => ?_⟩
  · exact roundCircle_notMem_boundary ha z
      ((mem_boundary_euclideanHalfSpace_iff _).2 (hS _ hm))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
    exact hz.elim

/-- **Non-example: a knot which is not normal.** In the closed half-plane with marked points
on the boundary line, among them `(0, -3/4)` and `(0, 3/4)`, the round circle about
`(5/4, 0)` is not normal with respect to the parabola arc through its centre: the arc can be
moved off the circle, so the geometric intersection number is `0`, less than the value `2` of
the intersection vector. The vector is not an invariant of the `P`-isotopy classes. -/
theorem geometricIntersectionNumber_lt_intersectionVector_roundCircle
    (hS : ∀ m ∈ S.marked, m.val 0 = 0) (hm : linePoint (-3 / 4) ∈ S.marked)
    (hp : linePoint (3 / 4) ∈ S.marked) :
    S.geometricIntersectionNumber (𝓡 1) (𝓡∂ 1) (roundCircle (5 / 4) (by norm_num))
        (![crossingParabola, topParabola] 0) <
      ((intersectionVector (roundCircle (5 / 4) (by norm_num))
        ![crossingParabola, topParabola] 0).toNat : ℕ∞) := by
  have hα : S.IsPLink (𝓡 1) (roundCircle (5 / 4) (by norm_num)) :=
    isPLink_roundCircle_of_lt hS (by norm_num)
  have hβ : S.IsPIsotopic (𝓡∂ 1) crossingParabola slimParabola :=
    exists_isotopy_parabolaArc hS (by norm_num) (by norm_num) (by norm_num) hm hp
  have h0 : S.geometricIntersectionNumber (𝓡 1) (𝓡∂ 1) (roundCircle (5 / 4) (by norm_num))
      (![crossingParabola, topParabola] 0) = 0 := by
    refine geometricIntersectionNumber_eq_zero_iff.2 ⟨_, _, isPIsotopic_refl hα, hβ, ?_⟩
    rw [internalCommonPoints, disjoint_range_roundCircle_range_slimParabola.inter_eq,
      empty_sdiff]
  rw [h0, intersectionVector_roundCircle_crossingParabola]
  change (0 : ℕ∞) < ((2 : ℕ) : ℕ∞)
  exact_mod_cast Nat.zero_lt_two

/-- **Example: a normal knot off the edges.** The round circle about `(3, 0)` does not meet
the two parabola arcs: its intersection vector relative to them is `0`. -/
theorem intersectionVector_roundCircle_three :
    intersectionVector (roundCircle 3 (by norm_num)) ![crossingParabola, topParabola] = 0 := by
  have hc : Disjoint (range (roundCircle 3 (by norm_num))) (range crossingParabola) :=
    disjoint_range_roundCircle_range_parabolaArc _ _ (by norm_num)
  have ht : Disjoint (range (roundCircle 3 (by norm_num))) (range topParabola) :=
    disjoint_range_roundCircle_range_parabolaArc _ _ (by norm_num)
  funext a
  fin_cases a
  · change ((range (roundCircle 3 (by norm_num)) ∩ range crossingParabola).ncard : ℤ) = 0
    rw [hc.inter_eq, Set.ncard_empty]
    rfl
  · change ((range (roundCircle 3 (by norm_num)) ∩ range topParabola).ncard : ℤ) = 0
    rw [ht.inter_eq, Set.ncard_empty]
    rfl

/-- **Example: a normal knot off the edges, continued.** In the closed half-plane with marked
points on the boundary line, among them `(0, -3/4)`, `(0, 3/4)` and `(0, 2)`, the round circle
about `(3, 0)` is normal with respect to the two parabola arcs: at each of them the value `0`
of its intersection vector is the geometric intersection number. -/
theorem geometricIntersectionNumber_roundCircle_three (hS : ∀ m ∈ S.marked, m.val 0 = 0)
    (hm : linePoint (-3 / 4) ∈ S.marked) (hp : linePoint (3 / 4) ∈ S.marked)
    (ht : linePoint 2 ∈ S.marked) (a : Fin 2) :
    S.geometricIntersectionNumber (𝓡 1) (𝓡∂ 1) (roundCircle 3 (by norm_num))
        (![crossingParabola, topParabola] a) =
      ((intersectionVector (roundCircle 3 (by norm_num))
        ![crossingParabola, topParabola] a).toNat : ℕ∞) := by
  have hα : S.IsPLink (𝓡 1) (roundCircle 3 (by norm_num)) :=
    isPLink_roundCircle_of_lt hS (by norm_num)
  have hc : Disjoint (range (roundCircle 3 (by norm_num))) (range crossingParabola) :=
    disjoint_range_roundCircle_range_parabolaArc _ _ (by norm_num)
  have hd : Disjoint (range (roundCircle 3 (by norm_num))) (range topParabola) :=
    disjoint_range_roundCircle_range_parabolaArc _ _ (by norm_num)
  rw [intersectionVector_roundCircle_three]
  change _ = ((0 : ℕ) : ℕ∞)
  rw [Nat.cast_zero]
  fin_cases a
  · refine geometricIntersectionNumber_eq_zero hα
      (isPLink_parabolaArc hS (by norm_num) (by norm_num) hm hp) ?_
    rw [internalCommonPoints]
    change (range (roundCircle 3 (by norm_num)) ∩ range crossingParabola) \ _ = ∅
    rw [hc.inter_eq, empty_sdiff]
  · refine geometricIntersectionNumber_eq_zero hα
      (isPLink_parabolaArc hS (by norm_num) (by norm_num) hp ht) ?_
    rw [internalCommonPoints]
    change (range (roundCircle 3 (by norm_num)) ∩ range topParabola) \ _ = ∅
    rw [hd.inter_eq, empty_sdiff]

/-- **Example: a circle run twice.** The round circle about `(5/4, 0)` run twice has the same
intersection vector `(2, 0)` as the circle run once: a common point is counted once, although
the doubled circle passes it twice. -/
theorem intersectionVector_doubleCircle :
    intersectionVector (doubleCircle (5 / 4) (by norm_num)) ![crossingParabola, topParabola] =
      ![2, 0] := by
  rw [← intersectionVector_roundCircle_crossingParabola]
  refine intersectionVector_congr ?_ fun a => rfl
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z * z, rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨Circle.exp (Complex.arg (w : ℂ) / 2), ?_⟩
    rw [doubleCircle, ← Circle.exp_add, add_halves, Circle.exp_arg]

end HalfPlane

end Skein.PointedSurface.IntersectionVectorSanity
