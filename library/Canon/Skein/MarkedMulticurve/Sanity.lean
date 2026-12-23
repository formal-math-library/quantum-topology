/-
Tests for the multicurves of a marked surface.
-/
import Canon.Skein.MarkedMulticurve
import Canon.Skein.DiagramSkein.Witnesses.Circle
import Canon.Skein.DiagramSkein.Witnesses.TwoArcs
import Canon.Skein.DiagramSkein.Witnesses.PuncturedPlane
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.SurfaceDiagram.ParabolasCross

/-!
# Tests for the multicurves of a marked surface

* Link with `Skein.SurfaceDiagram.IsMulticurve`: the multicurves are the link diagrams that are
  multicurves.
* The clauses of the definition: a multicurve has no crossing; none of its components is a
  contractible closed curve; near each of its points it is an arc, or the end of an arc on the
  boundary; its points on the boundary are not marked points and lie on boundary components with
  a marked point; it is compact and has finitely many components; it is determined by the union
  of its curves.  Without marked points it has no ends.
* Examples: the empty multicurve on any marked surface; an arc of the half-plane marked at one
  point of its boundary; the circle about the puncture of the punctured half-plane.
* What fails: two arcs that cross, although no component of their union is a contractible closed
  curve; a round circle of the half-plane, which is contractible; an arc that ends on a boundary
  component without marked point.
* Isotopy: a diagram isotopic to a multicurve is a multicurve; isotopy is an equivalence relation
  on the multicurves, and its classes are the terms of `Skein.MulticurveClass`; the sheared arc
  is isotopic to the parabola arc, the arc beyond the marked point is not.
* Marked points in the interior of the surface: the multicurves in `(F, B)` are the multicurves
  in `(F, B ∩ ∂F)`.
-/

namespace Skein.MulticurveSanity

open scoped Manifold ContDiff Topology

open SurfaceDiagram

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-! ### The link with the multicurve diagrams -/

/-- **Link with `Skein.SurfaceDiagram.IsMulticurve`.**  A link diagram is the diagram of a
multicurve exactly when it is a multicurve. -/
theorem exists_toSurfaceDiagram_eq_iff (D : SurfaceDiagram B) :
    (∃ C : Multicurve B, C.toSurfaceDiagram = D) ↔ D.IsMulticurve :=
  ⟨fun ⟨C, h⟩ => h ▸ C.isMulticurve, fun h => ⟨⟨D, h⟩, rfl⟩⟩

/-! ### The clauses of the definition -/

/-- A multicurve has no crossing: no curve meets itself or another curve. -/
theorem crossings_eq_empty (C : Multicurve B) : C.toSurfaceDiagram.crossings = ∅ :=
  C.isMulticurve.1

/-- No component of a multicurve is a contractible closed curve. -/
theorem not_isContractibleCurve_connectedComponentIn (C : Multicurve B) {p : F}
    (hp : p ∈ C.carrier) :
    ¬ Surface.IsContractibleCurve (connectedComponentIn C.carrier p) :=
  C.isMulticurve.2 p hp

/-- Conversely a link diagram without crossings none of whose components is a contractible
closed curve is the diagram of a multicurve. -/
theorem exists_toSurfaceDiagram_eq_of_crossings_eq_empty (D : SurfaceDiagram B)
    (hc : D.crossings = ∅)
    (hl : ∀ p ∈ D.carrier, ¬ Surface.IsContractibleCurve (connectedComponentIn D.carrier p)) :
    ∃ C : Multicurve B, C.toSurfaceDiagram = D :=
  ⟨⟨D, hc, hl⟩, rfl⟩

/-- Near each of its points a multicurve is an arc or the end of an arc: its curves are
embedded. -/
theorem isArcAt_or_isEndAt (C : Multicurve B) {p : F} (hp : p ∈ C.carrier) :
    IsArcAt C.carrier p ∨ IsEndAt C.carrier p := by
  rcases C.local_model p hp with h | h | h
  · exact Or.inl h
  · exact absurd (show p ∈ C.toSurfaceDiagram.crossings from h)
      (by rw [C.isMulticurve.1]; exact Set.notMem_empty p)
  · exact Or.inr h

/-- The curves of a multicurve are properly embedded: the points of a multicurve on the boundary
of the surface are the ends of its arcs. -/
theorem isEndAt_iff_isBoundaryPoint (C : Multicurve B) {p : F} (hp : p ∈ C.carrier) :
    IsEndAt C.carrier p ↔ (𝓡∂ 2).IsBoundaryPoint p := by
  refine ⟨isBoundaryPoint_of_isEndAt,
    fun hb => (isArcAt_or_isEndAt C hp).resolve_left fun h => ?_⟩
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt h) hb

/-- The ends of the arcs of a multicurve are not marked points, and they lie on boundary
components that contain a marked point. -/
theorem notMem_and_exists_mem_of_isBoundaryPoint (C : Multicurve B) {p : F}
    (hp : p ∈ C.carrier) (hb : (𝓡∂ 2).IsBoundaryPoint p) :
    p ∉ B ∧ ∃ b ∈ B, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) p :=
  C.end_mem p hp hb

/-- On a surface without marked points a multicurve has no arcs: near each of its points it is
an arc without end, so that its curves are closed. -/
theorem isArcAt_of_marked_eq_empty (C : Multicurve (∅ : Set F)) {p : F} (hp : p ∈ C.carrier) :
    IsArcAt C.carrier p := by
  refine (isArcAt_or_isEndAt C hp).resolve_right fun h => ?_
  obtain ⟨-, b, hb, -⟩ := C.end_mem p hp (isBoundaryPoint_of_isEndAt h)
  exact Set.notMem_empty b hb

/-- A multicurve is a finite collection of curves: it is compact, and it has finitely many
connected components. -/
theorem finite_components (C : Multicurve B) :
    IsCompact C.carrier ∧
      {K | ∃ p ∈ C.carrier, K = connectedComponentIn C.carrier p}.Finite :=
  ⟨C.isCompact_carrier, SurfaceDiagram.finite_components C.isCompact_carrier fun p hp =>
    (C.local_model p hp).imp id (Or.imp (fun h => ⟨_, h⟩) id)⟩

/-- A multicurve is determined by the union of its curves: it carries no other datum. -/
theorem eq_of_carrier_eq {C C' : Multicurve B} (h : C.carrier = C'.carrier) : C = C' := by
  have hm : ∀ C : Multicurve B, C.mark =
      fun p => ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) := fun C =>
    funext fun p => C.mark_eq p fun hc =>
      absurd (show p ∈ C.toSurfaceDiagram.crossings from hc)
        (by rw [C.isMulticurve.1]; exact Set.notMem_empty p)
  have hD : C.toSurfaceDiagram = C'.toSurfaceDiagram := ext' h ((hm C).trans (hm C').symm)
  obtain ⟨D, hC⟩ := C
  obtain ⟨D', hC'⟩ := C'
  subst hD
  rfl

/-! ### The empty multicurve -/

/-- The empty collection of curves is a multicurve of every marked surface. -/
theorem exists_carrier_eq_empty (B : Set F) : ∃ C : Multicurve B, C.carrier = ∅ :=
  ⟨⟨ofArcs B ∅ isCompact_empty fun _ hp => absurd hp (Set.notMem_empty _),
    SurfaceDiagram.isMulticurve_of_carrier_eq_empty rfl⟩, rfl⟩

/-! ### Isotopy -/

/-- A link diagram isotopic to a multicurve is a multicurve. -/
theorem exists_toSurfaceDiagram_eq_of_isotopic (C : Multicurve B) {D : SurfaceDiagram B}
    (h : C.toSurfaceDiagram.IsotopicB D) : ∃ C' : Multicurve B, C'.toSurfaceDiagram = D :=
  ⟨⟨D, C.isMulticurve.of_isotopic h⟩, rfl⟩

/-- Isotopy is an equivalence relation on the multicurves of a marked surface. -/
theorem isotopic_equivalence :
    Equivalence fun C C' : Multicurve B =>
      C.toSurfaceDiagram.IsotopicB C'.toSurfaceDiagram :=
  ⟨fun C => IsotopicB.refl C.toSurfaceDiagram, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **Link with `Skein.MulticurveClass`.**  The isotopy classes of multicurves, the terms of
`Skein.MulticurveClass B`, are the classes of the multicurves under isotopy: there is a map from
the multicurves onto `Skein.MulticurveClass B` that sends a multicurve to a class containing it
and has the same value on two multicurves exactly when they are isotopic. -/
theorem exists_surjective_multicurveClass :
    ∃ f : Multicurve B → MulticurveClass B, Function.Surjective f ∧
      (∀ C, C.toSurfaceDiagram ∈ f C) ∧
      ∀ C C', f C = f C' ↔ C.toSurfaceDiagram.IsotopicB C'.toSurfaceDiagram := by
  refine ⟨fun C => MulticurveClass.of C.toSurfaceDiagram C.isMulticurve, fun c => ?_,
    fun C => ?_, fun C C' => ?_⟩
  · obtain ⟨D, hD, rfl⟩ := MulticurveClass.exists_of_eq c
    exact ⟨⟨D, hD⟩, rfl⟩
  · exact (MulticurveClass.mem_of_iff C.isMulticurve).2
      ⟨C.isMulticurve, IsotopicB.refl C.toSurfaceDiagram⟩
  · exact MulticurveClass.of_eq_of_iff C.isMulticurve C'.isMulticurve

/-! ### Marked points in the interior of the surface -/

/-- **The marked points that matter lie on the boundary.**  The multicurves in `(F, B)` are the
multicurves in `(F, B ∩ ∂F)`: there is a bijection between the two types that does not change
the union of the curves. -/
theorem exists_equiv_inter_boundary :
    ∃ e : Multicurve B ≃ Multicurve (B ∩ (𝓡∂ 2).boundary F),
      ∀ C, (e C).carrier = C.carrier := by
  refine ⟨⟨fun C => ⟨⟨C.carrier, C.mark, C.isCompact_carrier, C.local_model, C.mark_eq,
      fun p hp hb => ?_⟩, C.isMulticurve⟩,
    fun C => ⟨⟨C.carrier, C.mark, C.isCompact_carrier, C.local_model, C.mark_eq,
      fun p hp hb => ?_⟩, C.isMulticurve⟩, fun C => rfl, fun C => rfl⟩, fun C => rfl⟩
  · obtain ⟨h1, b, hb1, hb2⟩ := C.end_mem p hp hb
    exact ⟨fun h => h1 h.1, b, ⟨hb1, connectedComponentIn_subset _ _ hb2⟩, hb2⟩
  · obtain ⟨h1, b, hb1, hb2⟩ := C.end_mem p hp hb
    exact ⟨fun h => h1 ⟨h, hb⟩, b, hb1.1, hb2⟩

end General

/-! ### Examples -/

section Examples

/-- **Example: an arc.**  On the half-plane marked at the point `(0, 5)` of its boundary the
parabola arc `x₀ = 1 - x₁²` is a multicurve; its two ends `(0, 1)` and `(0, -1)` lie on the
boundary line, which contains the marked point. -/
theorem exists_carrier_eq_arc :
    ∃ C : Multicurve Parabolas.B₀, C.carrier = Parabolas.arc 0 ∧
      IsEndAt C.carrier (Parabolas.pt 0 (0 + 1) le_rfl) ∧
      IsEndAt C.carrier (Parabolas.pt 0 (0 + -1) le_rfl) :=
  ⟨⟨Parabolas.oneArc, Parabolas.isMulticurve_oneArc⟩, rfl,
    Parabolas.isEndAt_arc 0 1 (by norm_num), Parabolas.isEndAt_arc 0 (-1) (by norm_num)⟩

/-- **Example: an essential closed curve.**  On the punctured half-plane, without marked points,
the circle about the puncture is a multicurve. -/
theorem exists_carrier_eq_preimage_circle :
    ∃ C : Multicurve (∅ : Set PuncturedPlane.surface),
      C.carrier = Subtype.val ⁻¹' Circle.circle 0 :=
  ⟨⟨PuncturedPlane.core, PuncturedPlane.isMulticurve_core⟩, PuncturedPlane.core_carrier⟩

/-! ### What fails -/

/-- Two arcs that cross are not a multicurve. -/
theorem toSurfaceDiagram_ne_twoArcs (C : Multicurve Parabolas.B₀) :
    C.toSurfaceDiagram ≠ Parabolas.twoArcs := fun h =>
  Parabolas.not_isMulticurve_twoArcs (h ▸ C.isMulticurve)

/-- It is the crossing that excludes the two arcs: none of the components of their union is a
contractible closed curve. -/
theorem not_isContractibleCurve_connectedComponentIn_twoArcs (p : EuclideanHalfSpace 2) :
    ¬ Surface.IsContractibleCurve (connectedComponentIn Parabolas.twoArcs.carrier p) :=
  Parabolas.not_isContractibleCurve_of_subset_union (connectedComponentIn_subset _ p)

/-- A contractible closed curve is not a multicurve: whatever the marked points, no multicurve
of the half-plane consists of a round circle. -/
theorem carrier_ne_circle (B : Set (EuclideanHalfSpace 2)) (C : Multicurve B) (a : ℝ) :
    C.carrier ≠ Circle.circle a := by
  intro h
  have hp := Circle.loop_one_mem_circle a
  refine C.isMulticurve.2 (Circle.loop a 1) (h ▸ hp) ?_
  rw [h, Circle.connectedComponentIn_circle hp]
  exact Circle.isContractibleCurve_circle a

/-- An arc cannot end on a boundary component without marked point: a multicurve does not meet
the marked points on the boundary, and without marked points it does not meet the boundary. -/
theorem disjoint_carrier_boundary {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} :
    (∀ C : Multicurve B, Disjoint C.carrier (B ∩ (𝓡∂ 2).boundary F)) ∧
      ∀ C : Multicurve (∅ : Set F), Disjoint C.carrier ((𝓡∂ 2).boundary F) := by
  refine ⟨fun C => Set.disjoint_left.2 fun p hp hb => (C.end_mem p hp hb.2).1 hb.1,
    fun C => Set.disjoint_left.2 fun p hp hb => ?_⟩
  obtain ⟨-, b, hb', -⟩ := C.end_mem p hp hb
  exact Set.notMem_empty b hb'

/-- The parabola arc, which is a multicurve of the half-plane marked at a point of its boundary,
is not a multicurve of the half-plane without marked points. -/
theorem carrier_ne_arc (C : Multicurve (∅ : Set (EuclideanHalfSpace 2))) :
    C.carrier ≠ Parabolas.arc 0 := by
  intro h
  have hend : IsEndAt C.carrier (Parabolas.pt 0 (0 + 1) le_rfl) :=
    h ▸ Parabolas.isEndAt_arc 0 1 (by norm_num)
  have hmem : Parabolas.pt 0 (0 + 1) le_rfl ∈ C.carrier := by
    rw [h]
    change (0 : ℝ) = 1 - ((0 + 1 : ℝ) - 0) ^ 2
    norm_num
  exact Set.disjoint_left.1 ((disjoint_carrier_boundary (B := ∅)).2 C) hmem
    (isBoundaryPoint_of_isEndAt hend)

/-! ### Isotopic and non-isotopic multicurves -/

/-- Isotopy is not equality, and it respects the marked points: on the half-plane marked at
`(0, 5)` the sheared arc is another multicurve than the parabola arc and is isotopic to it, and
the arc with its ends beyond the marked point is a multicurve that is not isotopic to it. -/
theorem exists_isotopic_and_not_isotopic :
    ∃ C C' C'' : Multicurve Parabolas.B₀, C.toSurfaceDiagram = Parabolas.oneArc ∧
      C'.toSurfaceDiagram = Parabolas.shearedArc ∧
      C''.toSurfaceDiagram = Parabolas.highArc ∧ C ≠ C' ∧
      C.toSurfaceDiagram.IsotopicB C'.toSurfaceDiagram ∧
      ¬ C.toSurfaceDiagram.IsotopicB C''.toSurfaceDiagram :=
  ⟨⟨Parabolas.oneArc, Parabolas.isMulticurve_oneArc⟩,
    ⟨Parabolas.shearedArc, Parabolas.isMulticurve_oneArc.of_isotopic
      Parabolas.isotopic_oneArc_shearedArc⟩,
    ⟨Parabolas.highArc, Parabolas.isMulticurve_highArc⟩, rfl, rfl, rfl,
    fun h => Parabolas.shearedArc_ne_oneArc (congrArg Multicurve.toSurfaceDiagram h).symm,
    Parabolas.isotopic_oneArc_shearedArc, Parabolas.not_isotopic_oneArc_highArc⟩

/-- A multicurve with a curve is not isotopic to the empty multicurve. -/
theorem not_isotopic_of_carrier_eq_empty (C C' : Multicurve Parabolas.B₀)
    (hC : C.toSurfaceDiagram = Parabolas.oneArc) (hC' : C'.carrier = ∅) :
    ¬ C.toSurfaceDiagram.IsotopicB C'.toSurfaceDiagram := by
  rintro ⟨Φ, -, -, -, him, -⟩
  rw [hC', Set.image_eq_empty, hC] at him
  exact Parabolas.oneArc_carrier_nonempty.ne_empty him

end Examples

end Skein.MulticurveSanity
