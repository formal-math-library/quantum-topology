import Canon.Manifold.Models.ClosedBallArcs
import Canon.Skein.MarkedSurfaceCurve
import Canon.Skein.MarkedSurfaceLoop

/-!
# Tests for `Skein.MarkedSurface.IsCurve`

* Arcs in the closed unit disc, a compact oriented surface with boundary. The disc with the two
  marked points `west = (-1, 0)` and `east = (1, 0)` is the bigon, and its straight arc, the
  diameter from `west` to `east`, is a curve. The upper half of the boundary circle is a curve
  from `east` to `west`. In general the arc of a plane path with non-zero velocity which stays
  in the disc is a curve exactly when its two end points are marked and no other point of it is.
* Arcs in the closed half-plane: the half circle from `south = (0, -1)` to `north = (0, 1)` is a
  curve exactly when both points are marked; the segment of the boundary line between them is a
  curve when they are the marked points.
* Loops: in the disc the round circles of radius `0 < |r| < 1`, and the boundary circle exactly
  when no point is marked. A round circle run twice is a curve which is not injective.
* Non-examples: the diameter and the half circle when one end is not marked; the upper half
  circle of the disc and the boundary segment of the half-plane when a point in the middle is
  marked; a constant map; a map of a point.
* Properties: a curve is continuous with compact connected image; the points of its source
  sent to marked points are exactly the boundary points; a curve of a manifold without boundary
  avoids the marked points, and in a surface without marked points the source of every curve
  has no boundary; an arc needs a marked point; the condition depends on the marked points only
  through those on the image, and not on the orientation.
* Link: on a manifold modelled on the line the curves are the loops of
  `Skein.MarkedSurface.IsLoop`.
-/

namespace Skein.MarkedSurface.CurveSanity

open Manifold Set
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B B' : Set F}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] [ChartedSpace H C] [IsManifold J ∞ C] {x : C → F}

/-- A curve is a continuous map. -/
theorem continuous_of_isCurve {S : MarkedSurface F B} (h : S.IsCurve J x) : Continuous x :=
  h.2.1.continuous

/-- The image of a curve is compact. -/
theorem isCompact_range_of_isCurve {S : MarkedSurface F B} (h : S.IsCurve J x) :
    IsCompact (range x) :=
  isCompact_range (continuous_of_isCurve h)

/-- The image of a curve is connected. -/
theorem isConnected_range_of_isCurve {S : MarkedSurface F B} (h : S.IsCurve J x) :
    IsConnected (range x) :=
  isConnected_range (continuous_of_isCurve h)

/-- The points of the source of a curve which are sent to marked points are exactly its boundary
points. -/
theorem preimage_marked_eq_boundary {S : MarkedSurface F B} (h : S.IsCurve J x) :
    x ⁻¹' B = J.boundary C := by
  ext c
  refine ⟨fun hc => ?_, fun hc => h.2.2.2.1 c hc⟩
  by_contra hb
  rw [← J.compl_interior, mem_compl_iff, not_not] at hb
  exact h.2.2.2.2 c hb hc

/-- A curve whose source has no boundary, a loop, does not meet the marked points. -/
theorem disjoint_range_of_isCurve_of_boundaryless [BoundarylessManifold J C]
    {S : MarkedSurface F B} (h : S.IsCurve J x) : Disjoint (range x) B := by
  rw [disjoint_left]
  rintro _ ⟨c, rfl⟩ hc
  have h1 : c ∈ J.boundary C := by rw [← preimage_marked_eq_boundary h]; exact hc
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
  exact h1

/-- In a surface without marked points the source of every curve has no boundary: every curve is
a loop. -/
theorem boundary_eq_empty_of_isCurve {S : MarkedSurface F ∅} (h : S.IsCurve J x) :
    J.boundary C = ∅ := by
  rw [← preimage_marked_eq_boundary h, preimage_empty]

/-- An arc, a curve whose source has a boundary point, passes through a marked point. -/
theorem nonempty_range_inter_of_isCurve {S : MarkedSurface F B} (h : S.IsCurve J x)
    (hC : (J.boundary C).Nonempty) : (range x ∩ B).Nonempty := by
  obtain ⟨c, hc⟩ := hC
  exact ⟨x c, mem_range_self c, h.2.2.2.1 c hc⟩

/-- Being a curve does not depend on the orientation of the marked surface. -/
theorem isCurve_iff_of_marked (S S' : MarkedSurface F B) : S.IsCurve J x ↔ S'.IsCurve J x :=
  Iff.rfl

/-- Being a curve depends on the marked points only through those which lie on its image. -/
theorem isCurve_of_inter_range_eq {S : MarkedSurface F B} (S' : MarkedSurface F B')
    (hB : B' ∩ range x = B ∩ range x) (h : S.IsCurve J x) : S'.IsCurve J x := by
  have key : ∀ c, x c ∈ B' ↔ x c ∈ B := fun c => by
    have h1 : x c ∈ B' ∩ range x ↔ x c ∈ B ∩ range x := by rw [hB]
    simpa [mem_inter_iff] using h1
  exact ⟨h.1, h.2.1, h.2.2.1, fun c hc => (key c).2 (h.2.2.2.1 c hc),
    fun c hc hc' => h.2.2.2.2 c hc ((key c).1 hc')⟩

/-- A constant map is not a curve: its differential is zero. -/
theorem not_isCurve_const (S : MarkedSurface F B) (q : F) : ¬ S.IsCurve J (fun _ : C => q) := by
  intro h
  obtain ⟨c⟩ := (inferInstance : Nonempty C)
  have hE : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    have h0 := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E)
    have h1 := h.1
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hinj := h.2.2.1 c
  rw [mfderiv_const] at hinj
  exact hv (hinj (a₁ := v) (a₂ := (0 : E)) rfl)

end Properties

section Disc

open Manifold.ClosedBall

/-- **Arcs of the disc.** The arc along a smooth plane path with non-zero velocity which stays
in the disc is a curve exactly when its two end points are marked and no other point of it is
marked. -/
theorem isCurve_arc_iff {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1)
    (hsm : ContDiff ℝ ∞ γ) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) :
    S.IsCurve (𝓡∂ 1) (arc γ hγ) ↔ arc γ hγ ⊥ ∈ B ∧ arc γ hγ ⊤ ∈ B ∧
      ∀ t : Icc (0 : ℝ) 1, (0 : ℝ) < t → (t : ℝ) < 1 → arc γ hγ t ∉ B := by
  constructor
  · intro h
    refine ⟨h.2.2.2.1 _ ?_, h.2.2.2.1 _ ?_, fun t h0 h1 => h.2.2.2.2 t ?_⟩
    · rw [boundary_Icc]; exact mem_insert _ _
    · rw [boundary_Icc]; exact mem_insert_of_mem _ rfl
    · exact (mem_interior_Icc_iff t).2 ⟨h0, h1⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨by simp, contMDiff_arc hγ hsm, fun t => injective_mfderiv_arc hγ hsm t (hd t t.2),
      fun t ht => ?_, fun t ht => ?_⟩
    · rw [boundary_Icc] at ht
      rcases ht with rfl | rfl
      exacts [h0, h1]
    · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
      exact h2 t ht0 ht1

/-- The diameter is a curve exactly when `west` and `east` are marked: its other points are
interior points of the disc, and marked points lie on the boundary. -/
theorem isCurve_diameter_iff {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B) :
    S.IsCurve (𝓡∂ 1) diameter ↔ west ∈ B ∧ east ∈ B := by
  rw [diameter, isCurve_arc_iff S norm_diameterPath_le contDiff_diameterPath
    fun t _ => deriv_diameterPath_ne_zero t]
  change diameter ⊥ ∈ B ∧ diameter ⊤ ∈ B ∧ _ ↔ _
  rw [diameter_bot, diameter_top]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun t h0 h1 ht => ?_⟩⟩
  have h2 := (isBoundaryPoint_iff _).1 (S.subset_boundary ht)
  exact (norm_val_diameter_lt t h0 h1).ne h2

/-- **Example.** The straight arc of the bigon, from one marked point to the other, is a
curve. -/
theorem isCurve_diameter : discBigon.IsCurve (𝓡∂ 1) diameter :=
  (isCurve_diameter_iff discBigon).2 ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩

/-- **Non-example.** In the disc with the single marked point `east`, the diameter is not a
curve: its end `west` is not marked. -/
theorem not_isCurve_diameter_singleton (S : MarkedSurface (ClosedBall 2) {east}) :
    ¬ S.IsCurve (𝓡∂ 1) diameter := by
  rw [isCurve_diameter_iff]
  rintro ⟨h, -⟩
  exact west_ne_east h

/-- **Non-example.** In the disc without marked points, the diameter is not a curve. -/
theorem not_isCurve_diameter_empty (S : MarkedSurface (ClosedBall 2) ∅) :
    ¬ S.IsCurve (𝓡∂ 1) diameter := by
  rw [isCurve_diameter_iff]
  rintro ⟨h, -⟩
  exact h

/-- **Example.** The upper half of the boundary circle is a curve of the bigon: an arc may run
along the boundary of the surface. -/
theorem isCurve_upperArc : discBigon.IsCurve (𝓡∂ 1) upperArc := by
  rw [upperArc, isCurve_arc_iff discBigon _ contDiff_upperPath
    fun t _ => deriv_upperPath_ne_zero t]
  change upperArc ⊥ ∈ _ ∧ upperArc ⊤ ∈ _ ∧ ∀ t : Icc (0 : ℝ) 1, _ → _ → upperArc t ∉ _
  rw [upperArc_bot, upperArc_top]
  exact ⟨mem_insert_of_mem _ rfl, mem_insert _ _, upperArc_notMem_pair⟩

/-- **Non-example.** When the point `north` in the middle of the upper half circle is marked,
the upper half circle is not a curve: it passes through a marked point which is not one of its
ends. -/
theorem not_isCurve_upperArc_of_north_mem {B : Set (ClosedBall 2)}
    (S : MarkedSurface (ClosedBall 2) B) (h : north ∈ B) : ¬ S.IsCurve (𝓡∂ 1) upperArc := by
  rw [upperArc, isCurve_arc_iff S _ contDiff_upperPath fun t _ => deriv_upperPath_ne_zero t]
  rintro ⟨-, -, h2⟩
  refine h2 ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_
  change upperArc ⟨1 / 2, by norm_num, by norm_num⟩ ∈ B
  rw [upperArc_half]
  exact h

end Disc

section HalfPlane

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- In the closed half-plane, the half circle from `south` to `north` is a curve exactly when
`south` and `north` are marked: its other points are off the boundary line, where the marked
points lie. -/
theorem isCurve_semicircle_iff {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) :
    S.IsCurve (𝓡∂ 1) semicircle ↔ south ∈ B ∧ north ∈ B := by
  constructor
  · intro h
    have h0 := h.2.2.2.1 ⊥ (by rw [boundary_Icc]; exact mem_insert _ _)
    have h1 := h.2.2.2.1 ⊤ (by rw [boundary_Icc]; exact mem_insert_of_mem _ rfl)
    rw [semicircle_bot] at h0
    rw [semicircle_top] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨by simp, contMDiff_semicircle, injective_mfderiv_semicircle, fun t ht => ?_,
      fun t ht hB => ?_⟩
    · rw [boundary_Icc] at ht
      rcases ht with rfl | rfl
      · rw [semicircle_bot]
        exact h0
      · rw [semicircle_top]
        exact h1
    · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
      exact semicircle_notMem_boundary t ht0 ht1 (S.subset_boundary hB)

/-- **Example.** In the closed half-plane with the marked points `south` and `north`, the half
circle from `south` to `north` is a curve. -/
theorem isCurve_semicircle (S : MarkedSurface (EuclideanHalfSpace 2) {south, north}) :
    S.IsCurve (𝓡∂ 1) semicircle :=
  (isCurve_semicircle_iff S).2 ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩

/-- **Non-example.** When `north` alone is marked, the half circle is not a curve: it starts at
`south`, a point of the boundary which is not marked. -/
theorem not_isCurve_semicircle_singleton (S : MarkedSurface (EuclideanHalfSpace 2) {north}) :
    ¬ S.IsCurve (𝓡∂ 1) semicircle := by
  rw [isCurve_semicircle_iff]
  rintro ⟨h, -⟩
  exact south_ne_north h

/-- **Non-example.** In the half-plane without marked points, the half circle is not a
curve. -/
theorem not_isCurve_semicircle_empty (S : MarkedSurface (EuclideanHalfSpace 2) ∅) :
    ¬ S.IsCurve (𝓡∂ 1) semicircle := by
  rw [isCurve_semicircle_iff]
  rintro ⟨h, -⟩
  exact h

/-- **Example.** The segment of the boundary line from `south` to `north` is a curve when
these two points are the marked points. -/
theorem isCurve_boundarySegment (S : MarkedSurface (EuclideanHalfSpace 2) {south, north}) :
    S.IsCurve (𝓡∂ 1) boundarySegment := by
  refine ⟨by simp, contMDiff_boundarySegment, injective_mfderiv_boundarySegment, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [boundary_Icc] at ht
    rcases ht with rfl | rfl
    · rw [boundarySegment_bot]
      exact mem_insert _ _
    · rw [boundarySegment_top]
      exact mem_insert_of_mem _ rfl
  · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
    exact boundarySegment_notMem_pair t ht0 ht1

/-- **Non-example.** When the point `origin` in the middle of the boundary segment is marked,
the segment is not a curve: it passes through a marked point which is not one of its ends. -/
theorem not_isCurve_boundarySegment_of_origin_mem {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) (h : origin ∈ B) :
    ¬ S.IsCurve (𝓡∂ 1) boundarySegment := fun hc =>
  hc.2.2.2.2 ⟨1 / 2, by norm_num, by norm_num⟩
    ((mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩) (by rw [boundarySegment_half]; exact h)

/-- **Non-example.** A constant map of the circle is not a curve. -/
theorem not_isCurve_const_circle (S : MarkedSurface (EuclideanHalfSpace 2) ∅) :
    ¬ S.IsCurve (𝓡 1) (fun _ : Circle => origin) :=
  not_isCurve_const S origin

/-- **Non-example.** A map of a point is not a curve: the source of a curve has dimension
one. -/
theorem not_isCurve_point (S : MarkedSurface (EuclideanHalfSpace 2) ∅) :
    ¬ S.IsCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (fun _ : EuclideanSpace ℝ (Fin 0) => origin) :=
  not_isCurve_const S origin

/-- **Example.** In the closed half-plane with any marked points, the circle of radius one about
`(a, 0)`, `1 < a`, run twice is a curve, although it is not injective: a curve is an immersion
and may cross itself. -/
theorem isCurve_halfPlane_doubleCircle {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) {a : ℝ} (ha : 1 < a) :
    S.IsCurve (𝓡 1) (doubleCircle a ha.le) := by
  refine ⟨by simp, contMDiff_doubleCircle a ha.le, injective_mfderiv_doubleCircle a ha.le,
    fun z hz => ?_, fun z _ hz => doubleCircle_notMem_boundary ha z (S.subset_boundary hz)⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
  exact hz.elim

end HalfPlane

section Loops

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
  {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] {x : C → F}

/-- **Link with `Skein.MarkedSurface.IsLoop`.** On a compact connected manifold modelled on the
line, which has no boundary, the curves are the loops. -/
theorem isLoop_iff_isCurve (S : MarkedSurface F B) : S.IsLoop x ↔ S.IsCurve (𝓡 1) x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simp, h1, h2, fun c hc => ?_, fun c _ => h3 c⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hc
    exact hc.elim
  · rintro ⟨-, h1, h2, -, h3⟩
    exact ⟨h1, h2, fun c => h3 c (by rw [ModelWithCorners.interior_eq_univ]; trivial)⟩

open Manifold.ClosedBall in
/-- **Example.** In the closed unit disc with any marked points, the round circle of radius
`0 < |r| < 1` about the centre is a curve, a loop. -/
theorem isCurve_roundCircle {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B)
    {r : ℝ} (hr : |r| < 1) (hr0 : r ≠ 0) : S.IsCurve (𝓡 1) (roundCircle r hr.le) := by
  rw [← isLoop_iff_isCurve]
  refine ⟨contMDiff_roundCircle r hr.le, injective_mfderiv_roundCircle hr.le hr0, fun z hz => ?_⟩
  have h1 := (isBoundaryPoint_iff _).1 (S.subset_boundary hz)
  rw [norm_val_roundCircle] at h1
  exact hr.ne h1

open Manifold.ClosedBall in
/-- The boundary circle of the closed unit disc is a curve exactly when no point is marked: it
passes through every point of the boundary, where the marked points lie. -/
theorem isCurve_boundaryCircle_iff {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B) :
    S.IsCurve (𝓡 1) (roundCircle 1 (by simp)) ↔ B = ∅ := by
  rw [← isLoop_iff_isCurve]
  constructor
  · intro h
    by_contra hB
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hB
    obtain ⟨z, hz⟩ := exists_roundCircle_one_eq p
      ((isBoundaryPoint_iff p).1 (S.subset_boundary hp))
    exact h.2.2 z (hz ▸ hp)
  · rintro rfl
    exact ⟨contMDiff_roundCircle 1 _, injective_mfderiv_roundCircle _ one_ne_zero, fun _ h => h⟩

open Manifold.ClosedBall in
/-- **Example.** The round circle of radius `0 < |r| < 1` run twice is a curve, although it is
not injective: a curve is an immersion and may cross itself. -/
theorem isCurve_doubleCircle {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B)
    {r : ℝ} (hr : |r| < 1) (hr0 : r ≠ 0) : S.IsCurve (𝓡 1) (doubleCircle r hr.le) := by
  refine ⟨by simp, contMDiff_doubleCircle r hr.le, injective_mfderiv_doubleCircle hr.le hr0,
    fun z hz => ?_, fun z _ hz => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
    exact hz.elim
  · have h1 := (isBoundaryPoint_iff _).1 (S.subset_boundary hz)
    rw [norm_val_doubleCircle] at h1
    exact hr.ne h1

end Loops

end Skein.MarkedSurface.CurveSanity
