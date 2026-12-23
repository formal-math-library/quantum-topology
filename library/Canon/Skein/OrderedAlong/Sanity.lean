/-
Tests for `Skein.StatedTangle.IsOrderedAlong`.
-/
import Canon.Skein.OrderedAlong
import Canon.Skein.IncreasingState.Sanity
import Canon.Lemmas.Skein.TangleDiagram.Examples
import Canon.Lemmas.Skein.DiagramClass.TurnArc
import Canon.Lemmas.Skein.BigonCrossingPosition
import Canon.Lemmas.Skein.DiagramClass.Bigon

/-!
# Tests for the orders along an orientation of the boundary

An ordered tangle is the tangle of a diagram: no double point lies on the boundary.  For a
diagram, all signs `1` give the positive order and all signs `-1` its opposite; only the signs of
the edges that the diagram reaches matter.

Examples: of the two directions of the boundary line of the half-plane the U-turn follows exactly
one; the arc across the strip follows every orientation; two crossed arcs of the bigon follow the
induced orientation only, one sign for each edge; an arc with both ends on one boundary circle
follows none, and so does the teardrop, whose two ends lie over one
boundary point.
-/

namespace Skein.OrderedAlongSanity

open scoped Manifold ContDiff

open Set Skein.HalfPlaneBoundary Skein.StripBoundary Skein.MullerBasisSanity Skein.AnnulusArc

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- A boundary point that comes before another one, and that other one, lie on the boundary. -/
theorem mem_boundary_of_boundaryPrecedes {v w : S} (h : BoundaryPrecedes o v w) :
    v ∈ I.boundary S ∧ w ∈ I.boundary S := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, rfl, rfl⟩ := h
  exact ⟨(hψ.2.2.2 x).2 hx, (hψ.2.2.2 y).2 hy⟩

/-- The empty tangle is ordered along every orientation of the boundary. -/
theorem isOrderedAlong_empty (d : ConnectedComponents (I.boundary S) → ℤˣ) :
    (StatedTangle.empty I (I.boundary S) ℤˣ).IsOrderedAlong o d :=
  ⟨isInDiagramPosition_empty, fun _ hp => absurd hp (notMem_empty _)⟩

/-- **An ordered tangle has a diagram.**  Its projection has finitely many double points and
none of them lies on the boundary. -/
theorem doublePoints_of_isOrderedAlong {T : StatedSurfaceTangle I S}
    {d : ConnectedComponents (I.boundary S) → ℤˣ} (h : T.IsOrderedAlong o d) :
    T.doublePoints.Finite ∧ ∀ z ∈ T.doublePoints, z ∉ I.boundary S :=
  ⟨h.1.finite_doublePoints, fun _ hz => h.1.notMem_boundary_of_mem_doublePoints hz⟩

/-- **The induced orientation gives the positive order.** -/
theorem isOrderedAlong_one_iff {T : StatedSurfaceTangle I S} :
    T.IsOrderedAlong o (fun _ => 1) ↔ T.IsInDiagramPosition ∧ T.IsPositivelyOrdered o := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p hp q hq hpq
    exact (h p hp q hq (mem_boundary_of_boundaryPrecedes hpq).1).1 rfl hpq
  · intro h p hp q hq _
    exact ⟨fun _ hpq => h p hp q hq hpq, fun e => absurd e (show ¬((1 : ℤˣ) = -1) by decide)⟩

/-- **The opposite orientation gives the opposite order**: the heights decrease along the
direction induced by the surface. -/
theorem isOrderedAlong_neg_one_iff {T : StatedSurfaceTangle I S} :
    T.IsOrderedAlong o (fun _ => -1) ↔ T.IsInDiagramPosition ∧
      ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, BoundaryPrecedes o p.1 q.1 → q.2 < p.2 := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p hp q hq hpq
    exact (h q hq p hp (mem_boundary_of_boundaryPrecedes hpq).2).2 rfl hpq
  · intro h p hp q hq _
    exact ⟨fun e => absurd e (show ¬((-1 : ℤˣ) = 1) by decide), fun _ hqp => h q hq p hp hqp⟩

/-- **Only the edges reached matter.**  Signs that agree on the edges under the ends give the
same condition. -/
theorem isOrderedAlong_congr {T : StatedSurfaceTangle I S}
    {d d' : ConnectedComponents (I.boundary S) → ℤˣ}
    (h : ∀ z : I.boundary S, (z : S) ∈ Prod.fst '' T.1.1 →
      d (ConnectedComponents.mk z) = d' (ConnectedComponents.mk z)) :
    T.IsOrderedAlong o d ↔ T.IsOrderedAlong o d' := by
  refine and_congr_right fun _ => ?_
  constructor <;> intro hT p hp q hq hb <;> have e := h ⟨p.1, hb⟩ (mem_image_of_mem _ hp)
  · rw [← e]
    exact hT p hp q hq hb
  · rw [e]
    exact hT p hp q hq hb

/-- **Two points before each other.**  A tangle with points over two boundary points each of
which comes before the other follows no orientation of the boundary. -/
theorem not_isOrderedAlong_of_boundaryPrecedes {T : StatedSurfaceTangle I S} {p q : S × ℝ}
    (hp : p ∈ T.1.1) (hq : q ∈ T.1.1) (hpq : BoundaryPrecedes o p.1 q.1)
    (hqp : BoundaryPrecedes o q.1 p.1) (hle : p.2 ≤ q.2)
    (d : ConnectedComponents (I.boundary S) → ℤˣ) : ¬ T.IsOrderedAlong o d := by
  rintro ⟨-, h⟩
  have hb := (mem_boundary_of_boundaryPrecedes hqp).1
  rcases Int.units_eq_one_or (d (ConnectedComponents.mk ⟨q.1, hb⟩)) with e | e
  · exact absurd ((h q hq p hp hb).1 e hqp) hle.not_gt
  · exact absurd ((h q hq p hp hb).2 e hpq) hle.not_gt

end General

/-! ### Examples -/

/-- **The U-turn follows exactly one direction.**  The point `(0, 1)` comes first in the induced
direction. -/
theorem isOrderedAlong_uTurn_iff (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    ((uTurnTangle h₀ h₁ hh ε₀ ε₁).IsOrderedAlong halfPlaneOrientation (fun _ => 1) ↔ h₁ < h₀) ∧
      ((uTurnTangle h₀ h₁ hh ε₀ ε₁).IsOrderedAlong halfPlaneOrientation (fun _ => -1) ↔
        h₀ < h₁) := by
  have hd := isInDiagramPosition_uTurn hh ε₀ ε₁
  refine ⟨(isOrderedAlong_one_iff.trans (and_iff_right hd)).trans
      (isPositivelyOrdered_uTurn_iff h₀ h₁ hh ε₀ ε₁),
    (isOrderedAlong_neg_one_iff.trans (and_iff_right hd)).trans ⟨fun h => h (bpt 1, h₁)
      (bpt_one_mem_uTurnTangle hh ε₀ ε₁) (bpt 0, h₀) (bpt_zero_mem_uTurnTangle hh ε₀ ε₁)
      boundaryPrecedes_one_zero.1, fun hlt p hp q hq hpq => ?_⟩⟩
  obtain ⟨hp0, hq0, hqp⟩ := (boundaryPrecedes_halfPlane_iff _ _).1 hpq
  have hh' := lt_abs.1 hh
  obtain ⟨l, hl⟩ : ∃ l, p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l := by
    rw [← mem_ofPred (p := fun p => ∃ l, p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l) (a := p),
      StatedTangle.iUnion_ends_eq_inter_boundary]
    refine ⟨hp, ?_⟩
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨(Surface.HalfSpace.mem_boundary_iff _).2 hp0, mem_univ _⟩
  obtain ⟨l', hl'⟩ : ∃ l, q ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l := by
    rw [← mem_ofPred (p := fun p => ∃ l, p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l) (a := q),
      StatedTangle.iUnion_ends_eq_inter_boundary]
    refine ⟨hq, ?_⟩
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨(Surface.HalfSpace.mem_boundary_iff _).2 hq0, mem_univ _⟩
  rw [uTurnTangle_ends] at hl hl'
  rcases hl.2 with ⟨-, e, a⟩ | ⟨-, e, a⟩ <;> rcases hl'.2 with ⟨-, e', a'⟩ | ⟨-, e', a'⟩ <;>
    rw [e, e'] at hqp <;>
    rcases hh' with b | b <;> linarith [abs_le.1 a, abs_le.1 a']

/-- **Every orientation.**  The arc across the strip has one end on each edge, so it is ordered
along every orientation of the boundary. -/
theorem isOrderedAlong_strip (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ)
    (d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).IsOrderedAlong o d := by
  have hnot : ∀ p ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1,
      ∀ q ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1, ¬ BoundaryPrecedes o p.1 q.1 := by
    rintro p hp q hq ⟨ψ, hψ, x, hxD, y, hyD, hx, hy, hyx, hpx, hqy⟩
    have h1 := fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx hy
    rw [hpx, hqy] at h1
    have h2 := fst_eq_of_mem_stripTangle hr ε₀ ε₁ hp hq h1
    rw [← hpx, ← hqy] at h2
    rw [hψ.2.2.1 hxD hyD h2] at hyx
    exact absurd hyx (lt_irrefl _)
  exact ⟨isInDiagramPosition_stripTangle hr ε₀ ε₁, fun p hp q hq _ =>
    ⟨fun _ h => absurd h (hnot p hp q hq), fun _ h => absurd h (hnot q hq p hp)⟩⟩

/-- **A sign for each edge.**  The two crossed arcs of the bigon are ordered along exactly those
signs that are `1` on the left edge and `1` on the right edge. -/
theorem isOrderedAlong_crossDiagram_iff (σ : Fin 2 → Bool → ℤˣ)
    (d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ) :
    (Bigon.crossDiagram σ).1.IsOrderedAlong Bigon.orientation d ↔
      d (ConnectedComponents.mk
          ⟨StripCorner.leftPt 8, (mem_boundary_strip_iff _).2 (Or.inl rfl)⟩) = 1 ∧
      d (ConnectedComponents.mk
          ⟨StripCorner.rightPt (-8), (mem_boundary_strip_iff _).2 (Or.inr rfl)⟩) = 1 := by
  have hband : ∀ {l q}, q ∈ (Bigon.crossDiagram σ).1.1.2 l → q ∈ (Bigon.crossDiagram σ).1.1.1 :=
    fun hq => ((Bigon.crossDiagram σ).1.ends_subset_inter_boundary _ hq).1
  constructor
  · rintro ⟨-, h⟩
    have hl : ((StripCorner.leftPt 8, (-1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
        (Bigon.crossDiagram σ).1.1.1 := hband ((Bigon.mem_crossDiagram_ends σ (σ 0 false) _).2
      (Or.inl ⟨rfl, rfl, rfl, by norm_num⟩))
    have hl' : ((StripCorner.leftPt (-8), (1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
        (Bigon.crossDiagram σ).1.1.1 := hband ((Bigon.mem_crossDiagram_ends σ (σ 1 false) _).2
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by norm_num⟩))))
    have hr : ((StripCorner.rightPt (-8), (-1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
        (Bigon.crossDiagram σ).1.1.1 := hband ((Bigon.mem_crossDiagram_ends σ (σ 0 true) _).2
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, by norm_num⟩)))
    have hr' : ((StripCorner.rightPt 8, (1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
        (Bigon.crossDiagram σ).1.1.1 := hband ((Bigon.mem_crossDiagram_ends σ (σ 1 true) _).2
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by norm_num⟩))))
    have hline : ∀ (x : Icc (0 : ℝ) 1) (hx : (x : ℝ) = 0 ∨ (x : ℝ) = 1) (y y' : ℝ),
        (ConnectedComponents.mk
          (⟨(x, y), (mem_boundary_strip_iff _).2 hx⟩ :
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))) =
        ConnectedComponents.mk ⟨(x, y'), (mem_boundary_strip_iff _).2 hx⟩ := by
      intro x hx y y'
      refine ConnectedComponents.coe_eq_coe'.2 ?_
      have hpre : IsPreconnected (range fun t : ℝ =>
          (⟨(x, t), (mem_boundary_strip_iff _).2 hx⟩ :
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))) :=
        isPreconnected_range ((Continuous.prodMk continuous_const continuous_id).subtype_mk _)
      exact hpre.subset_connectedComponent ⟨y', rfl⟩ ⟨y, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases Int.units_eq_one_or (d (ConnectedComponents.mk
        ⟨StripCorner.leftPt 8, (mem_boundary_strip_iff _).2 (Or.inl rfl)⟩)) with e | e
      · exact e
      · have hb := (mem_boundary_strip_iff (StripCorner.leftPt (-8))).2 (Or.inl rfl)
        have h2 := (h _ hl' _ hl hb).2
          ((congrArg d (hline _ (Or.inl rfl) (-8) 8)).trans e)
          (StripCorner.boundaryPrecedes_left (by norm_num))
        norm_num at h2
    · rcases Int.units_eq_one_or (d (ConnectedComponents.mk
        ⟨StripCorner.rightPt (-8), (mem_boundary_strip_iff _).2 (Or.inr rfl)⟩)) with e | e
      · exact e
      · have hb := (mem_boundary_strip_iff (StripCorner.rightPt 8)).2 (Or.inr rfl)
        have h2 := (h _ hr' _ hr hb).2
          ((congrArg d (hline _ (Or.inr rfl) 8 (-8))).trans e)
          (StripCorner.boundaryPrecedes_right (by norm_num))
        norm_num at h2
  · rintro ⟨e0, e1⟩
    refine (isOrderedAlong_congr ?_).1 (isOrderedAlong_one_iff.2
      (Bigon.crossDiagram σ).2)
    rintro ⟨⟨x, y⟩, hz⟩ -
    have hpre : ∀ hx : (x : ℝ) = 0 ∨ (x : ℝ) = 1, IsPreconnected (range fun t : ℝ =>
        (⟨(x, t), (mem_boundary_strip_iff _).2 hx⟩ :
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))) := fun hx =>
      isPreconnected_range ((Continuous.prodMk continuous_const continuous_id).subtype_mk _)
    rcases (mem_boundary_strip_iff (x, y)).1 hz with hx | hx
    · obtain rfl : x = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext hx
      rw [← e0]
      exact congrArg d (ConnectedComponents.coe_eq_coe'.2
        ((hpre (Or.inl rfl)).subset_connectedComponent ⟨y, rfl⟩ ⟨8, rfl⟩))
    · obtain rfl : x = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext hx
      rw [← e1]
      exact congrArg d (ConnectedComponents.coe_eq_coe'.2
        ((hpre (Or.inr rfl)).subset_connectedComponent ⟨y, rfl⟩ ⟨-8, rfl⟩))

/-- **No orientation.**  The arc of the annulus with both ends on one boundary circle is ordered
along no orientation of the boundary. -/
theorem not_isOrderedAlong_turnTangle (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ)
    (d : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) → ℤˣ) :
    ¬ (turnTangle h₀ h₁ hh ε₀ ε₁).IsOrderedAlong
      ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) d := by
  have hmem := mem_arcTangle_ends (isTangleParam_turnPath hh _) ε₀ ε₁
  have h0 : (turnPath 0, h₀ + (h₁ - h₀) * 0 + 1 / 2 * 0) ∈ (turnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₀ :=
    (hmem ε₀ _).2 ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩
  have h1 : (turnPath 1, h₀ + (h₁ - h₀) * 1 + 1 / 2 * 0) ∈ (turnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₁ :=
    (hmem ε₁ _).2 ⟨0, ⟨by norm_num, by norm_num⟩, Or.inr ⟨rfl, rfl⟩⟩
  have p01 : BoundaryPrecedes ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
      (turnPath 0) (turnPath 1) := by
    rw [turnPath_zero, turnPath_one]
    exact boundaryPrecedes_annulus_of_ne one_ne_exp_one
  have p10 : BoundaryPrecedes ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
      (turnPath 1) (turnPath 0) := by
    rw [turnPath_zero, turnPath_one]
    exact boundaryPrecedes_annulus_of_ne one_ne_exp_one.symm
  have b0 := ((turnTangle h₀ h₁ hh ε₀ ε₁).ends_subset_inter_boundary _ h0).1
  have b1 := ((turnTangle h₀ h₁ hh ε₀ ε₁).ends_subset_inter_boundary _ h1).1
  rcases le_total h₀ h₁ with h | h
  · exact not_isOrderedAlong_of_boundaryPrecedes b0 b1 p01 p10 (by norm_num; linarith) d
  · exact not_isOrderedAlong_of_boundaryPrecedes b1 b0 p10 p01 (by norm_num; linarith) d

/-- **No diagram.**  The teardrop leaves a boundary point of the half-plane and comes back to it
at another height.  It has no diagram, so it is ordered along no orientation. -/
theorem not_isOrderedAlong_teardrop (ε₀ ε₁ : ℤˣ) (o : Manifold.Orientation (𝓡∂ 2)
      (EuclideanHalfSpace 2))
    (d : ConnectedComponents ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) → ℤˣ) :
    ¬ (teardropTangle ε₀ ε₁).IsOrderedAlong o d :=
  fun h => not_isInDiagramPosition_teardrop ε₀ ε₁ h.1

end Skein.OrderedAlongSanity
