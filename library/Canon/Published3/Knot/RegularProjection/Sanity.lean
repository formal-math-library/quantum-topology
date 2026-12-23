/-
Tests for regular projections of links.
-/
import Canon.Published3.Knot.RegularProjection
import Canon.Lemmas.Links3.LinkProjection.IrregularLinks
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.KinkKnot

/-!
# Tests for `Published3.LinkProjection`

* A link has a regular projection exactly if some plane diagram, in the sense of
  `Diagram.PlaneDiagram`, is its vertical projection; the multiple points are then the crossings of
  that diagram.
* Examples: the round circle has no multiple point, the trefoil has three, the origin is a double
  point for the kinked unknot; every link is isotopic to a link with a regular projection.
* Links without a regular projection: a knot over a curve with cusps, a link over two circles that
  touch, a knot over a curve with a triple point, and the Hopf link with one circle in a vertical
  plane.
-/

namespace Published3.LinkProjection

open scoped Manifold ContDiff

variable {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### Values -/

/-- The shadow of the unknot is the unit circle. -/
theorem shadow_unknot (i : Fin 1) (t : ℝ) :
    shadow Knot.unknot i t = !₂[Real.cos t, Real.sin t] := rfl

/-- The shadow of the left trefoil is the curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t)`. -/
theorem shadow_leftTrefoil (i : Fin 1) (t : ℝ) :
    shadow Knot.leftTrefoil i t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t)] := rfl

/-- The points of a link over a point of the plane, in terms of the parameters. -/
theorem mem_pointsOver_iff {p : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ pointsOver L p ↔ ∃ i t, L i t = x ∧ shadow L i t = p := by
  constructor
  · rintro ⟨hx, hp⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨i, t, rfl, hp⟩
  · rintro ⟨i, t, rfl, hp⟩
    exact ⟨Set.mem_iUnion.2 ⟨i, t, rfl⟩, hp⟩

/-- A multiple point is a point where two branches meet. -/
theorem mem_multiplePoints_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ multiplePoints L ↔ ∃ i j s t, shadow L i s = p ∧ shadow L j t = p ∧ L i s ≠ L j t :=
  mem_crossings_vertProj_iff

/-- Different points of a link are the values at different points of the circles. -/
theorem apply_ne_iff {i j : Fin n} {s t : ℝ} :
    L i s ≠ L j t ↔ ¬ Diagram.SameParam i j s t :=
  not_congr ⟨fun h => L.injective h, Diagram.PlaneDiagram.link_apply_eq_of_sameParam L⟩

/-! ### Regular projections and plane diagrams -/

/-- If the plane diagram `D` is the vertical projection of a link, then the multiple points of the
projection are the crossings of `D`. -/
theorem multiplePoints_eq_crossings {D : Diagram.PlaneDiagram n} (h : D.IsProjectionOf L) :
    multiplePoints L = D.crossings := by
  ext p
  rw [h.mem_crossings_iff, mem_multiplePoints_iff]
  simp only [apply_ne_iff]
  rfl

/-- **A link has a regular projection exactly if a plane diagram is its vertical projection.** -/
theorem isRegular_iff_exists_isProjectionOf :
    IsRegular L ↔ ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L := by
  constructor
  · rintro ⟨h1, -, h3⟩
    have hd : ∀ i t, deriv (shadow L i) t = Diagram.vertProj (deriv (L i) t) := fun i t =>
      Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)
    refine ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLink L (fun i t => hd i t ▸ h1 i t)
      (fun i j s t h hne => ?_) fun i j k s t u h h' => ?_⟩
    · have hne' : L i s ≠ L j t := apply_ne_iff.2 hne
      have hp : shadow L i s ∈ multiplePoints L :=
        mem_multiplePoints_iff.2 ⟨i, j, s, t, rfl, h.symm, hne'⟩
      have h4 := (h3 _ hp).2 i j s t rfl h.symm hne'
      rwa [hd, hd] at h4
    · by_contra hcon
      rw [not_or, not_or, ← apply_ne_iff (L := L), ← apply_ne_iff (L := L),
        ← apply_ne_iff (L := L)] at hcon
      obtain ⟨h12, h23, h13⟩ := hcon
      have hp : shadow L i s ∈ multiplePoints L :=
        mem_multiplePoints_iff.2 ⟨i, j, s, t, rfl, h.symm, h12⟩
      have h4 : (pointsOver L (shadow L i s)).encard = 2 := (h3 _ hp).1
      have h5 : ({L i s, L j t, L k u} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          pointsOver L (shadow L i s) := by
        rintro x (rfl | rfl | rfl)
        · exact mem_pointsOver_iff.2 ⟨i, s, rfl, rfl⟩
        · exact mem_pointsOver_iff.2 ⟨j, t, rfl, h.symm⟩
        · exact mem_pointsOver_iff.2 ⟨k, u, rfl, (h.trans h').symm⟩
      have h6 := Set.encard_le_encard h5
      rw [h4, Set.encard_insert_of_notMem (by simp [h12, h13]), Set.encard_pair h23] at h6
      exact absurd h6 (by decide)
  · rintro ⟨D, hD⟩
    have hs : ∀ i, shadow L i = D i := fun i => funext fun t => (hD.1 i t).symm
    refine ⟨fun i t => hs i ▸ D.deriv_ne_zero i t, ?_, fun p hp => ⟨?_, ?_⟩⟩
    · rw [multiplePoints_eq_crossings hD]
      exact D.finite_crossings
    · obtain ⟨i, j, s, t, h1, h2, h3⟩ := mem_multiplePoints_iff.1 hp
      have h4 : pointsOver L p = {L i s, L j t} := by
        ext x
        rw [mem_pointsOver_iff]
        constructor
        · rintro ⟨k, u, rfl, h5⟩
          rw [hs] at h1 h2 h5
          rcases D.no_triple (h5.trans h1.symm) (h1.trans h2.symm) with h6 | h6 | h6
          · exact Or.inl (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h6)
          · exact absurd h6 (apply_ne_iff.1 h3)
          · exact Or.inr (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h6)
        · rintro (rfl | rfl)
          · exact ⟨i, s, rfl, h1⟩
          · exact ⟨j, t, rfl, h2⟩
      rw [IsDoublePoint, h4, Set.encard_pair h3]
    · intro i j s t h1 h2 h3
      rw [hs] at h1 h2 ⊢
      rw [hs]
      exact D.transversal (h1.trans h2.symm) (apply_ne_iff.1 h3)

/-! ### Examples -/

/-- Every link is isotopic to a link with a regular projection. -/
theorem exists_isotopic_isRegular
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L', L.IsotopicB L' ∧ IsRegular L' := by
  obtain ⟨L', D, h, hD⟩ := L.exists_isProjectionOf_isotopic
  exact ⟨L', h, isRegular_iff_exists_isProjectionOf.2 ⟨D, hD⟩⟩

/-- The unknot `t ↦ (cos t, sin t, 0)` has a regular projection, without multiple points. -/
theorem isRegular_unknot : IsRegular Knot.unknot ∧ multiplePoints Knot.unknot = ∅ :=
  ⟨isRegular_iff_exists_isProjectionOf.2 ⟨_, Diagram.Example.roundPlane_isProjectionOf_unknot⟩,
    (multiplePoints_eq_crossings Diagram.Example.roundPlane_isProjectionOf_unknot).trans
      Diagram.Example.roundPlane_crossings⟩

/-- The left trefoil has a regular projection with three multiple points. -/
theorem isRegular_leftTrefoil :
    IsRegular Knot.leftTrefoil ∧ (multiplePoints Knot.leftTrefoil).ncard = 3 :=
  ⟨isRegular_iff_exists_isProjectionOf.2 ⟨_, Diagram.Example.trefoilPlane_isProjectionOf⟩, by
    rw [multiplePoints_eq_crossings Diagram.Example.trefoilPlane_isProjectionOf]
    exact Diagram.Example.trefoilPlane_crossingNumber⟩

/-- The origin is a double point of the projection of the kinked unknot
`t ↦ (sin t, sin t cos t, cos t + c)`, at every height `c`: the two points over it are
`(0, 0, 1 + c)` and `(0, 0, -1 + c)`. -/
theorem isDoublePoint_kinkKnot (c : ℝ) : IsDoublePoint (Knot.kinkKnot c) !₂[0, 0] := by
  have h : pointsOver (Knot.kinkKnot c) !₂[0, 0] = {!₂[0, 0, 1 + c], !₂[0, 0, -1 + c]} := by
    ext x
    rw [mem_pointsOver_iff]
    constructor
    · rintro ⟨i, t, rfl, h⟩
      have h0 : Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      have h1 : Knot.kinkKnot c i t = !₂[0, 0, Real.cos t + c] := by
        rw [Knot.kinkKnot_apply, Knot.kinkKnotCurve, h0, zero_mul]
      rw [h1]
      rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h2 | h2
      · exact Or.inl (by rw [h2])
      · exact Or.inr (congrArg (fun r : ℝ => (!₂[0, 0, r + c] : EuclideanSpace ℝ (Fin 3))) h2)
    · rintro (rfl | rfl)
      · refine ⟨0, 0, ?_, ?_⟩
        · rw [Knot.kinkKnot_apply, Knot.kinkKnotCurve, Real.sin_zero, Real.cos_zero, zero_mul]
        · exact mk_eq_mk_iff.2 ⟨Real.sin_zero, by
            show Real.sin 0 * Real.cos 0 = 0
            rw [Real.sin_zero, zero_mul]⟩
      · refine ⟨0, Real.pi, ?_, ?_⟩
        · rw [Knot.kinkKnot_apply, Knot.kinkKnotCurve, Real.sin_pi, Real.cos_pi, zero_mul]
        · exact mk_eq_mk_iff.2 ⟨Real.sin_pi, by
            show Real.sin Real.pi * Real.cos Real.pi = 0
            rw [Real.sin_pi, zero_mul]⟩
  rw [IsDoublePoint, h, Set.encard_pair]
  intro h1
  have h2 : (1 + c : ℝ) = -1 + c := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
  linarith

/-! ### Links without a regular projection -/

/-- The projection of the Hopf link made of a horizontal and a vertical circle is not regular: the
vertical circle `t ↦ (1 + cos t, 0, sin t)` projects to a segment, which has a cusp at each end. -/
theorem not_isRegular_hopfLink : ¬ IsRegular Knot.hopfLink := by
  intro h
  refine h.1 1 0 ?_
  show deriv (fun t => Diagram.vertProj (Knot.hopfCurve 1 t)) 0 = 0
  rw [Knot.hopfCurve_one, deriv_vertProj_mk (Knot.hasDerivAt_xzCircle 1 0), Real.sin_zero, neg_zero]
  exact mk_zero_zero

/-- The knot `t ↦ (cos t, sin³ t, sin t)` has no regular projection, although no two of its points
are projected to the same point: the projected curve has a cusp at `(1, 0)`. -/
theorem not_isRegular_cuspKnot : ¬ IsRegular cuspKnot ∧ multiplePoints cuspKnot = ∅ := by
  constructor
  · intro h
    refine h.1 0 0 ?_
    show deriv (fun t => Diagram.vertProj (cuspCurve t)) 0 = 0
    rw [deriv_vertProj_mk (hasDerivAt_cuspCurve 0), Real.sin_zero, neg_zero, zero_pow two_ne_zero,
      mul_zero, zero_mul]
    exact mk_zero_zero
  · exact Set.eq_empty_of_forall_notMem fun p hp =>
      not_nontrivial_over_cuspKnot p (mem_crossings_iff.1 hp)

/-- The link of the circles `t ↦ (cos t, sin t, 0)` and `t ↦ (2 + cos t, sin t, 1)` has no regular
projection: the two projected circles touch at the point `(1, 0)`. -/
theorem not_isRegular_tangentLink : ¬ IsRegular tangentLink := by
  intro h
  have h0 : shadow tangentLink 0 0 = !₂[1, 0] := tangentLink_touch.1
  have h1 : shadow tangentLink 1 Real.pi = !₂[1, 0] := tangentLink_touch.2.1
  have hp := mem_multiplePoints_iff.2 ⟨0, 1, 0, Real.pi, h0, h1, tangentLink_touch.2.2.1⟩
  exact tangentLink_touch.2.2.2 ((h.2.2 _ hp).2 0 1 0 Real.pi h0 h1 tangentLink_touch.2.2.1)

/-- The knot `t ↦ (cos 2t + cos t, sin 2t - sin t, sin t)` has no regular projection: its projection
passes through the origin three times, so that the origin is a multiple point but no double point.
There are no other multiple points. -/
theorem not_isRegular_roseKnot :
    ¬ IsRegular roseKnot ∧ multiplePoints roseKnot = {!₂[0, 0]} ∧
      ¬ IsDoublePoint roseKnot !₂[0, 0] := by
  have h1 : multiplePoints roseKnot = {!₂[0, 0]} := by
    ext p
    rw [mem_multiplePoints_iff]
    constructor
    · rintro ⟨i, j, s, t, h1, h2, h3⟩
      exact h1.symm.trans (vertProj_roseCurve_eq_of_ne (h1.trans h2.symm) h3)
    · rintro rfl
      exact ⟨0, 0, Real.pi, Real.pi / 3, roseKnot_triple.1, roseKnot_triple.2.1, roseKnot_triple.2.2.2.1⟩
  have h2 : ¬ IsDoublePoint roseKnot !₂[0, 0] := by
    intro h
    have h5 : ({roseKnot 0 Real.pi, roseKnot 0 (Real.pi / 3), roseKnot 0 (-(Real.pi / 3))} :
        Set (EuclideanSpace ℝ (Fin 3))) ⊆ pointsOver roseKnot !₂[0, 0] := by
      rintro x (rfl | rfl | rfl)
      · exact mem_pointsOver_iff.2 ⟨0, _, rfl, roseKnot_triple.1⟩
      · exact mem_pointsOver_iff.2 ⟨0, _, rfl, roseKnot_triple.2.1⟩
      · exact mem_pointsOver_iff.2 ⟨0, _, rfl, roseKnot_triple.2.2.1⟩
    have h6 := Set.encard_le_encard h5
    rw [show (pointsOver roseKnot !₂[0, 0]).encard = 2 from h,
      Set.encard_insert_of_notMem (by simp [roseKnot_triple.2.2.2]),
      Set.encard_pair roseKnot_triple.2.2.2.2.2] at h6
    exact absurd h6 (by decide)
  exact ⟨fun h => h2 (h.2.2 _ (h1 ▸ rfl)).1, h1, h2⟩

end Published3.LinkProjection
