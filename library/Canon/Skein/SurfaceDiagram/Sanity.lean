/-
Tests for link diagrams on a marked surface: examples, sets that are no diagrams, properties.
-/
import Canon.Skein.SurfaceDiagram
import Canon.Skein.SurfaceDiagram.Witnesses.Circle
import Canon.Skein.SurfaceDiagram.Witnesses.SplitBoundary
import Canon.Skein.DiagramSkein.Witnesses.TwoArcs
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.SurfaceDiagram.Marks
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for link diagrams on a marked surface

The examples live on the closed half-plane `EuclideanHalfSpace 2`, with coordinates `x₀ ≥ 0` and
`x₁`: a round circle (a closed curve without vertices), the empty diagram, one parabola arc from
the boundary to the boundary, and two parabola arcs that cross once, with a marked pair of
opposite corners.  A line, a single point, an arc ending on an unmarked boundary or at a marked
point are shown not to be diagrams.  The general properties are: finitely many crossings, ends
and components; every double point carries a marked pair of opposite corners, which is a region
of the complement; a diagram is determined by its curves and its marked corners; ends are
exactly the boundary points, and an arc that ends there enters the interior; isotopy is an
equivalence relation which keeps the number of crossings and carries no arc across a marked point.

The crossing information is two-valued: a crossing has exactly two possible marks, the two pairs
of opposite corners (`mark_eq_or_of_isCrossingAt`, `ncard_setOf_isCrossingAt`), and a single
corner is not one (`not_isCrossingAt_quadrant`).  So two diagrams with the same curves differ
only by the choice between the two at each crossing (`mark_eq_or_of_carrier_eq`), and both
choices occur: every crossing can be switched (`exists_switch`).  For the two parabola arcs the
two marks are the corners on the same side of both parabolas, which the example marks, and the
corners inside exactly one of them (`isCrossingAt_twoArcs_iff`, `exists_switch_twoArcs`).

A diagram is a graph whose vertices have valence four: when `m` disjoint strands leave a point
of a diagram and cover it nearby, then `m = 2` at a point of an arc, `m = 4` at a crossing and
`m = 1` at an end on the boundary (`strands_eq`).  So no diagram looks, near a point, like three
lines through the point, like an arc that stops inside the surface, like a curve that touches
the boundary and goes on, or like two curves that touch without crossing: the double points are
transverse.  A curve that touches a line and passes through it is no crossing either, whatever
the mark (`not_isCrossingAt_tangent`): smooth coordinates have a smooth inverse.  A curve that is
only finitely often differentiable is no arc (`not_isArcAt_finite_class`).

The half-plane without the boundary point `(0, 3)` has two boundary components.  With the marked
point `(0, 5)`, an arc that ends above the removed point is a diagram, and no diagram reaches the
boundary below it, the component without marked point.

The library has a second form of a link diagram on a surface, `Diagram.MarkedDiagram`: closed
curves given by parametrisations, in general position, with a mark at the parameters of each
vertex.  The last test links the two: the union of the curves of such a diagram is a link diagram
in the present sense, with the same crossings and the same marked corners.
-/

namespace Skein.SurfaceDiagramSanity

open scoped Manifold ContDiff Topology
open Set SurfaceDiagram

/-! ### Examples on the closed half-plane -/

section HalfPlane

/-- The curve of the one-circle diagram is the round circle of radius `1` about `(2, a)`: a
closed curve without vertices is a link diagram, whatever the marked points. -/
theorem circleDiagram_carrier (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    (Circle.circleDiagram B a).carrier = {z | (z.1 0 - 2) ^ 2 + (z.1 1 - a) ^ 2 = 1} :=
  rfl

/-- The one-circle diagram has no crossing. -/
theorem circleDiagram_crossings (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    (Circle.circleDiagram B a).crossings = ∅ :=
  Circle.crossings_circleDiagram B a

/-- Near each of its points the one-circle diagram is an arc. -/
theorem circleDiagram_isArcAt (B : Set (EuclideanHalfSpace 2)) (a : ℝ) {p : EuclideanHalfSpace 2}
    (hp : p ∈ (Circle.circleDiagram B a).carrier) :
    IsArcAt (Circle.circleDiagram B a).carrier p :=
  Circle.isArcAt_circle hp

/-- The empty set is a link diagram. -/
theorem emptyDiagram_carrier (B : Set (EuclideanHalfSpace 2)) :
    (Circle.emptyDiagram B).carrier = ∅ :=
  rfl

/-- The curve of the one-arc diagram is the parabola arc `x₀ = 1 - x₁²`. -/
theorem oneArc_carrier : Parabolas.oneArc.carrier = {z | z.1 0 = 1 - (z.1 1 - 0) ^ 2} :=
  rfl

/-- The one-arc diagram has no crossing. -/
theorem oneArc_crossings : Parabolas.oneArc.crossings = ∅ :=
  Parabolas.crossings_oneArc

/-- The one-arc diagram ends exactly at the two boundary points `(0, 1)` and `(0, -1)`. -/
theorem oneArc_isEndAt_iff {p : EuclideanHalfSpace 2} :
    IsEndAt Parabolas.oneArc.carrier p ↔ p.1 0 = 0 ∧ (p.1 1 = 1 ∨ p.1 1 = -1) := by
  rw [Parabolas.oneArc_carrier, Parabolas.isEndAt_arc_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl (by simp)⟩
    · exact ⟨rfl, Or.inr (by simp)⟩
  · rintro ⟨h0, h1 | h1⟩
    · exact Or.inl (Parabolas.eq_pt p le_rfl h0 (by rw [h1]; norm_num))
    · exact Or.inr (Parabolas.eq_pt p le_rfl h0 (by rw [h1]; norm_num))

/-- The curves of the two-arc diagram are the parabola arcs `x₀ = 1 - x₁²` and
`x₀ = 1 - (x₁ - 1)²`. -/
theorem twoArcs_carrier : Parabolas.twoArcs.carrier =
    {z | z.1 0 = 1 - (z.1 1 - 0) ^ 2} ∪ {z | z.1 0 = 1 - (z.1 1 - 1) ^ 2} :=
  rfl

/-- The two-arc diagram has exactly one crossing, the point `(3/4, 1/2)`. -/
theorem twoArcs_crossings : Parabolas.twoArcs.crossings = {Parabolas.c₀} :=
  Parabolas.crossings_twoArcs

/-- The marked pair of corners of the two-arc diagram at its crossing consists of the corner
outside both parabolas and of the corner inside both: the points at which `x₀ + x₁² - 1` and
`x₀ + (x₁ - 1)² - 1` have the same sign. -/
theorem twoArcs_mark : Parabolas.twoArcs.mark Parabolas.c₀ =
    ((fun q : EuclideanHalfSpace 2 =>
      0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) :=
  Parabolas.twoArcs_mark_c₀

/-- At its crossing the two-arc diagram is not an arc. -/
theorem twoArcs_not_isArcAt : ¬ IsArcAt Parabolas.twoArcs.carrier Parabolas.c₀ := fun h =>
  not_isCrossingAt_of_isArcAt h _ Parabolas.isCrossingAt_c₀

/-- The two-arc diagram ends exactly at the four boundary points `(0, -1)`, `(0, 0)`, `(0, 1)`
and `(0, 2)`. -/
theorem twoArcs_isEndAt_iff {p : EuclideanHalfSpace 2} :
    IsEndAt Parabolas.twoArcs.carrier p ↔
      p.1 0 = 0 ∧ (p.1 1 = -1 ∨ p.1 1 = 0 ∨ p.1 1 = 1 ∨ p.1 1 = 2) := by
  constructor
  · intro h
    have h0 : p.1 0 = 0 := (isBoundaryPoint_halfSpace_iff p).1 (isBoundaryPoint_of_isEndAt h)
    refine ⟨h0, ?_⟩
    rcases h.mem with hp | hp
    · have hp' : p.1 0 = 1 - (p.1 1 - 0) ^ 2 := hp
      have h1 : (p.1 1 - 1) * (p.1 1 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inl (by linarith)
    · have hp' : p.1 0 = 1 - (p.1 1 - 1) ^ 2 := hp
      have h1 : (p.1 1 - 2) * p.1 1 = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · exact Or.inr (Or.inl h2)
  · rintro ⟨h0, h1⟩
    have hne : p ≠ Parabolas.c₀ := by
      rintro rfl
      have h0' : (3 / 4 : ℝ) = 0 := h0
      norm_num at h0'
    have hp : p ∈ Parabolas.arc 0 ∪ Parabolas.arc 1 := by
      rcases h1 with h1 | h1 | h1 | h1
      · exact Or.inl (by show p.1 0 = 1 - (p.1 1 - 0) ^ 2; rw [h0, h1]; norm_num)
      · exact Or.inr (by show p.1 0 = 1 - (p.1 1 - 1) ^ 2; rw [h0, h1]; norm_num)
      · exact Or.inl (by show p.1 0 = 1 - (p.1 1 - 0) ^ 2; rw [h0, h1]; norm_num)
      · exact Or.inr (by show p.1 0 = 1 - (p.1 1 - 1) ^ 2; rw [h0, h1]; norm_num)
    rcases Parabolas.isArcAt_or_isEndAt_of_ne_c₀ hp hne with h | h
    · exact absurd ((isBoundaryPoint_halfSpace_iff p).2 h0)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt h))
    · exact h

/-! ### Sets that are not diagrams -/

/-- A whole line in the half-plane is not a link diagram: a diagram is compact. -/
theorem carrier_ne_line {B : Set (EuclideanHalfSpace 2)} (D : SurfaceDiagram B) :
    D.carrier ≠ {z | z.1 0 = 1} := by
  intro h
  have hf : Continuous fun z : EuclideanHalfSpace 2 => z.1 1 := by fun_prop
  obtain ⟨c, hc⟩ := (D.isCompact_carrier.image hf).bddAbove
  have hz : Parabolas.pt 1 (c + 1) zero_le_one ∈ D.carrier := by
    rw [h]
    rfl
  have h1 : c + 1 ≤ c := hc ⟨_, hz, rfl⟩
  linarith

/-- On the half-plane without marked points, the parabola arc `x₀ = 1 - x₁²` is not a link
diagram: its ends lie on a boundary component without marked point. -/
theorem carrier_ne_arc_of_empty (D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))) :
    D.carrier ≠ {z | z.1 0 = 1 - z.1 1 ^ 2} := by
  intro h
  have hz : Parabolas.pt 0 1 le_rfl ∈ D.carrier := by
    rw [h]
    show (0 : ℝ) = 1 - 1 ^ 2
    norm_num
  obtain ⟨-, b, hb, -⟩ := D.end_mem _ hz ((isBoundaryPoint_halfSpace_iff _).2 rfl)
  exact hb

/-- The parabola arc `x₀ = 1 - x₁²` is not a link diagram when its end `(0, 1)` is a marked
point. -/
theorem carrier_ne_arc_of_mem {B : Set (EuclideanHalfSpace 2)}
    (hB : ∃ b ∈ B, b.1 0 = 0 ∧ b.1 1 = 1) (D : SurfaceDiagram B) :
    D.carrier ≠ {z | z.1 0 = 1 - z.1 1 ^ 2} := by
  intro h
  obtain ⟨b, hb, hb0, hb1⟩ := hB
  have hz : b ∈ D.carrier := by
    rw [h]
    show b.1 0 = 1 - b.1 1 ^ 2
    rw [hb0, hb1]
    norm_num
  exact (D.end_mem _ hz ((isBoundaryPoint_halfSpace_iff _).2 hb0)).1 hb

end HalfPlane

/-! ### Properties of diagrams on any surface -/

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- A path of the real line that starts in an open set stays in it for some positive time. -/
theorem exists_pos_mem {X : Type*} [TopologicalSpace X] {g : ℝ → X} (hg : Continuous g)
    {T : Set X} (hT : IsOpen T) (h0 : g 0 ∈ T) : ∃ t : ℝ, 0 < t ∧ g t ∈ T := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ T :=
    (hg.continuousAt.eventually (hT.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, htT⟩ := (eventually_mem_nhdsWithin.and h1).exists
  exact ⟨t, ht, htT⟩

/-- Near a point at which a set is an arc, a crossing or the end of an arc, the set has other
points. -/
theorem exists_ne_of_local_model {K : Set F} {p : F}
    (h : IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) : ∃ q ∈ K, q ≠ p := by
  have hcont : Continuous fun t : ℝ => (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hzero : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> rfl
  rcases h with h | ⟨m, h⟩ | h
  · obtain ⟨e, -, hp, hp0, hK⟩ := isArcAt_iff.1 h
    obtain ⟨t, ht, htT⟩ := exists_pos_mem hcont e.open_target
      (by rw [hzero, ← hp0]; exact e.map_source hp)
    refine ⟨e.symm !₂[t, 0], (hK _ (e.map_target htT)).2 (by rw [e.right_inv htT]; rfl),
      fun heq => ?_⟩
    have h1 : (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [← e.right_inv htT, heq, hp0]
    have h2 : t = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
    exact ht.ne' h2
  · obtain ⟨e, -, hp, hp0, hK, -⟩ := isCrossingAt_iff.1 h
    obtain ⟨t, ht, htT⟩ := exists_pos_mem hcont e.open_target
      (by rw [hzero, ← hp0]; exact e.map_source hp)
    refine ⟨e.symm !₂[t, 0],
      (hK _ (e.map_target htT)).2 (Or.inr (by rw [e.right_inv htT]; rfl)), fun heq => ?_⟩
    have h1 : (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [← e.right_inv htT, heq, hp0]
    have h2 : t = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
    exact ht.ne' h2
  · obtain ⟨e, -, hp, hp0, hK⟩ := isEndAt_iff.1 h
    have hcont' : Continuous fun t : ℝ =>
        (⟨!₂[|t|, 0], abs_nonneg t⟩ : EuclideanHalfSpace 2) :=
      Continuous.subtype_mk (by fun_prop) _
    have hzero' : (⟨!₂[|(0 : ℝ)|, 0], abs_nonneg 0⟩ : EuclideanHalfSpace 2) =
        (0 : EuclideanHalfSpace 2) := by
      apply Subtype.ext
      ext i
      fin_cases i
      · exact abs_zero
      · rfl
    obtain ⟨t, ht, htT⟩ := exists_pos_mem hcont' e.open_target
      (by rw [hzero', ← hp0]; exact e.map_source hp)
    refine ⟨e.symm ⟨!₂[|t|, 0], abs_nonneg t⟩,
      (hK _ (e.map_target htT)).2 (by rw [e.right_inv htT]; rfl), fun heq => ?_⟩
    have h1 : (⟨!₂[|t|, 0], abs_nonneg t⟩ : EuclideanHalfSpace 2) =
        (0 : EuclideanHalfSpace 2) := by
      rw [← e.right_inv htT, heq, hp0]
    have h2 : |t| = 0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h1
    exact ht.ne' (abs_eq_zero.1 h2)

/-- A single point is not a link diagram. -/
theorem carrier_ne_singleton [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) (p : F) : D.carrier ≠ {p} := by
  intro h
  have hp : p ∈ D.carrier := by
    rw [h]
    exact mem_singleton p
  obtain ⟨q, hq, hne⟩ := exists_ne_of_local_model (exists_isCrossingAt_of_local_model D p hp)
  rw [h] at hq
  exact hne hq

/-- A link diagram has finitely many crossings. -/
theorem crossings_finite [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : D.crossings.Finite :=
  (finite_setOf_isCrossingAt D.isCompact_carrier (exists_isCrossingAt_of_local_model D)).subset
    fun p hp => ⟨D.mark p, hp⟩

/-- The arcs of a link diagram have finitely many ends. -/
theorem ends_finite [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) : {p | IsEndAt D.carrier p}.Finite :=
  finite_setOf_isEndAt D.isCompact_carrier (exists_isCrossingAt_of_local_model D)

/-- A link diagram has finitely many connected components. -/
theorem components_finite [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) :
    {C | ∃ p ∈ D.carrier, C = connectedComponentIn D.carrier p}.Finite :=
  finite_components D.isCompact_carrier (exists_isCrossingAt_of_local_model D)

/-- The crossings of a link diagram lie on its curves. -/
theorem crossings_subset_carrier [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) : D.crossings ⊆ D.carrier :=
  crossings_subset D

/-- In a Hausdorff surface the curves of a link diagram form a closed set. -/
theorem isClosed_carrier [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (D : SurfaceDiagram B) : IsClosed D.carrier :=
  D.isCompact_carrier.isClosed

/-- Every double point of a link diagram carries a marked pair of corners: a point at which the
curves cross, whatever pair of opposite corners is chosen there, is one of the crossings of the
diagram. -/
theorem mem_crossings_of_isCrossingAt [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} {m : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt D.carrier p m) : p ∈ D.crossings := by
  rcases D.local_model p h.mem with h' | h' | h'
  · exact absurd h (not_isCrossingAt_of_isArcAt h' m)
  · exact h'
  · exact absurd h (not_isCrossingAt_of_isEndAt h' m)

/-- The marked pair of corners of a crossing does not meet the set near the crossing: it is a
region of the complement. -/
theorem eventually_notMem_of_isCrossingAt {K : Set F} {p : F} {m : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt K p m) {N : Set F}
    (hN : m = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)) :
    ∀ᶠ q in 𝓝 p, q ∈ N → q ∉ K := by
  obtain ⟨e, -, hp, -, hK, rfl⟩ := isCrossingAt_iff.1 h
  filter_upwards [germ_eq_iff.1 hN, e.open_source.mem_nhds hp] with q hq hqs hqN hqK
  have hpos : 0 < e q 0 * e q 1 := hq.2 hqN
  rcases (hK q hqs).1 hqK with h' | h'
  · rw [h', zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rw [h', mul_zero] at hpos
    exact lt_irrefl _ hpos

/-- The marked pair of corners of a link diagram at a crossing is, near the crossing, a region
of the complement of the diagram. -/
theorem eventually_notMem_carrier [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.crossings)
    {N : Set F} (hN : D.mark p = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)) :
    ∀ᶠ q in 𝓝 p, q ∈ N → q ∉ D.carrier :=
  eventually_notMem_of_isCrossingAt hp hN

/-- An arc that ends on the boundary enters the interior of the surface. -/
theorem exists_isInteriorPoint_of_isEndAt {K : Set F} {p : F} (h : IsEndAt K p) :
    ∃ q ∈ K, (𝓡∂ 2).IsInteriorPoint q := by
  obtain ⟨e, he, hp, hp0, him⟩ := h
  have hK := (image_inter_source_eq_iff e K _).1 him
  have hcont : Continuous fun t : ℝ =>
      (⟨!₂[|t|, 0], abs_nonneg t⟩ : EuclideanHalfSpace 2) :=
    Continuous.subtype_mk (by fun_prop) _
  have hzero : (⟨!₂[|(0 : ℝ)|, 0], abs_nonneg 0⟩ : EuclideanHalfSpace 2) =
      (0 : EuclideanHalfSpace 2) := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact abs_zero
    · rfl
  obtain ⟨t, ht, htT⟩ := exists_pos_mem hcont e.open_target
    (by rw [hzero, ← hp0]; exact e.map_source hp)
  refine ⟨e.symm ⟨!₂[|t|, 0], abs_nonneg t⟩,
    (hK _ (e.map_target htT)).2 (by rw [e.right_inv htT]; rfl), ?_⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    (he.isLocalDiffeomorphAt (e.map_target htT)).isBoundaryPoint_iff (by simp),
    e.right_inv htT, isBoundaryPoint_halfSpace_iff]
  exact (abs_pos.2 ht.ne').ne'

/-- A link diagram that is not empty has points in the interior of the surface: no diagram lies
in the boundary. -/
theorem exists_isInteriorPoint_of_nonempty [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) (hD : D.carrier.Nonempty) :
    ∃ q ∈ D.carrier, (𝓡∂ 2).IsInteriorPoint q := by
  obtain ⟨p, hp⟩ := hD
  rcases D.local_model p hp with h | h | h
  · exact ⟨p, hp, isInteriorPoint_of_isArcAt h⟩
  · exact ⟨p, hp, isInteriorPoint_of_isCrossingAt h⟩
  · exact exists_isInteriorPoint_of_isEndAt h

/-- The marked pair of corners at a crossing is not empty. -/
theorem mark_ne_of_mem_crossings [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.crossings) :
    D.mark p ≠ ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
  IsCrossingAt.ne_false hp

/-- A link diagram is determined by its curves and by its marked corners at the crossings. -/
theorem ext_carrier_mark [IsManifold (𝓡∂ 2) ∞ F]
    (D D' : SurfaceDiagram B) (hc : D.carrier = D'.carrier)
    (hm : ∀ p ∈ D.crossings, D.mark p = D'.mark p) : D = D' := by
  refine ext' hc (funext fun p => ?_)
  by_cases hp : p ∈ D.crossings
  · exact hm p hp
  · have hp' : p ∉ D'.crossings := fun h' => hp (by
      have h'' : IsCrossingAt D.carrier p (D'.mark p) := by
        rw [hc]
        exact h'
      exact mem_crossings_of_isCrossingAt D h'')
    rw [D.mark_eq p hp, D'.mark_eq p hp']

/-- A crossing has exactly two possible marks, the two pairs of opposite corners.  If the set `K`
is a crossing near `p` with the mark `m` and also with the mark `m'`, and the sets `N` and `N'`
represent `m` and `m'`, then near `p` either `N'` is `N`, or `N'` is the part of the complement
of `K` that is not in `N`: the description of a mark does not depend on the coordinates beyond
this choice between two. -/
theorem mark_eq_or_of_isCrossingAt {K : Set F} {p : F} {m m' : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt K p m) (h' : IsCrossingAt K p m') {N N' : Set F}
    (hN : m = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop))
    (hN' : m' = ((fun q => q ∈ N' : F → Prop) : Filter.Germ (𝓝 p) Prop)) :
    (∀ᶠ q in 𝓝 p, q ∈ N' ↔ q ∈ N) ∨ ∀ᶠ q in 𝓝 p, q ∈ N' ↔ q ∉ N ∧ q ∉ K := by
  obtain ⟨e, he, hpe, hp0, hK, hm⟩ := isCrossingAt_iff.1 h
  have hsrc := e.open_source.mem_nhds hpe
  rcases (isCrossingAt_iff_of_isSmoothChart he hpe hp0 hK).1 h' with h1 | h1
  · left
    filter_upwards [germ_eq_iff.1 (hN'.symm.trans (h1.trans (hm.symm.trans hN)))] with q hq
    exact hq
  · right
    filter_upwards [germ_eq_iff.1 (hN'.symm.trans h1), germ_eq_iff.1 (hm.symm.trans hN), hsrc]
      with q hq' hq hqs
    rw [hq', ← hq, hK q hqs, ← mul_eq_zero]
    constructor
    · exact fun h => ⟨not_lt.2 h.le, h.ne⟩
    · exact fun h => lt_of_le_of_ne (not_lt.1 h.1) h.2

/-- The crossing information of a link diagram is two-valued.  Two link diagrams with the same
curves have the same crossings, and at each crossing their marks are the same pair of opposite
corners or the two different pairs: if the sets `N` and `N'` represent the marks of the two
diagrams at the crossing `p`, then near `p` either `N'` is `N`, or `N'` is the part of the
complement of the curves that is not in `N`. -/
theorem mark_eq_or_of_carrier_eq [IsManifold (𝓡∂ 2) ∞ F]
    (D D' : SurfaceDiagram B) (hc : D.carrier = D'.carrier) {p : F}
    (hp : p ∈ D.crossings) {N N' : Set F}
    (hN : D.mark p = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop))
    (hN' : D'.mark p = ((fun q => q ∈ N' : F → Prop) : Filter.Germ (𝓝 p) Prop)) :
    p ∈ D'.crossings ∧ ((∀ᶠ q in 𝓝 p, q ∈ N' ↔ q ∈ N) ∨
      ∀ᶠ q in 𝓝 p, q ∈ N' ↔ q ∉ N ∧ q ∉ D.carrier) := by
  have hp' : p ∈ D'.crossings := by
    have h : IsCrossingAt D'.carrier p (D.mark p) := hc ▸ hp
    exact mem_crossings_of_isCrossingAt D' h
  have hp'' : IsCrossingAt D.carrier p (D'.mark p) := hc ▸ hp'
  exact ⟨hp', mark_eq_or_of_isCrossingAt hp hp'' hN hN'⟩

/-- Both values occur: every crossing of a link diagram can be switched.  There is a link diagram
with the same curves and the same marks at all other points whose mark at the crossing `p` is
the other pair of opposite corners, the part of the complement of the curves near `p` that the
given diagram does not mark; it is a different diagram. -/
theorem exists_switch [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.crossings) {N : Set F}
    (hN : D.mark p = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)) :
    ∃ D' : SurfaceDiagram B, D'.carrier = D.carrier ∧ (∀ q, q ≠ p → D'.mark q = D.mark q) ∧
      D'.mark p = ((fun q => q ∉ N ∧ q ∉ D.carrier : F → Prop) : Filter.Germ (𝓝 p) Prop) ∧
      D' ≠ D := by
  obtain ⟨e, he, hpe, hp0, hK, hm⟩ := isCrossingAt_iff.1 hp
  obtain ⟨D', hcar, hmark, hmp⟩ := D.exists_switch_of_isSmoothChart he hpe hp0 hK
  have hsrc := e.open_source.mem_nhds hpe
  refine ⟨D', hcar, hmark, ?_, fun heq => ?_⟩
  · rw [hmp, germ_eq_iff]
    filter_upwards [germ_eq_iff.1 (hm.symm.trans hN), hsrc] with q hq hqs
    rw [← hq, hK q hqs, ← mul_eq_zero]
    constructor
    · exact fun h => ⟨not_lt.2 h.le, h.ne⟩
    · exact fun h => lt_of_le_of_ne (not_lt.1 h.1) h.2
  · refine germ_mul_pos_ne_germ_mul_neg hpe hp0 ?_
    rw [← hm, ← hmp, heq]

/-- The two marks of a crossing.  If the pair of corners `N` can be marked at a crossing of the
set `K`, the marks that the crossing can carry are `N` and the rest of the complement of `K`,
which is the other pair of opposite corners. -/
theorem isCrossingAt_iff_of_isCrossingAt {K : Set F} {p : F} {N : Set F}
    (h : IsCrossingAt K p ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop))
    {m : Filter.Germ (𝓝 p) Prop} :
    IsCrossingAt K p m ↔
      m = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop) ∨
        m = ((fun q => q ∉ N ∧ q ∉ K : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  obtain ⟨e, he, hp, hp0, hK, hm⟩ := isCrossingAt_iff.1 h
  have h2 : ((fun q => q ∉ N ∧ q ∉ K : F → Prop) : Filter.Germ (𝓝 p) Prop) =
      ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
    rw [germ_eq_iff]
    filter_upwards [germ_eq_iff.1 hm, e.open_source.mem_nhds hp] with q hq hqs
    rw [hq, hK q hqs, ← mul_eq_zero]
    exact ⟨fun h' => lt_of_le_of_ne (not_lt.1 h'.1) h'.2, fun h' => ⟨not_lt.2 h'.le, h'.ne⟩⟩
  rw [SurfaceDiagram.isCrossingAt_iff_of_isSmoothChart he hp hp0 hK, hm, h2]

/-- The two marks of a crossing are different. -/
theorem germ_ne_of_isCrossingAt {K : Set F} {p : F} {N : Set F}
    (h : IsCrossingAt K p ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)) :
    ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop) ≠
      ((fun q => q ∉ N ∧ q ∉ K : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  intro heq
  refine h.ne_false (germ_eq_iff.2 ?_)
  filter_upwards [germ_eq_iff.1 heq] with q hq
  exact ⟨fun hqN => (hq.1 hqN).1 hqN, False.elim⟩

/-- A double point has exactly two marks: the crossing information at a double point is one
choice out of two. -/
theorem ncard_setOf_isCrossingAt {K : Set F} {p : F} {m₀ : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt K p m₀) : {m | IsCrossingAt K p m}.ncard = 2 := by
  obtain ⟨N, rfl⟩ := exists_germ_eq m₀
  have h1 : {m | IsCrossingAt K p m} =
      {((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop),
        ((fun q => q ∉ N ∧ q ∉ K : F → Prop) : Filter.Germ (𝓝 p) Prop)} :=
    Set.ext fun m => isCrossingAt_iff_of_isCrossingAt h
  rw [h1, Set.ncard_pair (germ_ne_of_isCrossingAt h)]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Near the centre of a plane chart there are points on every ray from the centre. -/
theorem exists_chart_eq_smul {p : F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ e.source) (hp0 : e p = 0) (v : EuclideanSpace ℝ (Fin 2)) {U : Set F}
    (hU : U ∈ 𝓝 p) : ∃ t : ℝ, 0 < t ∧ ∃ q ∈ U, e q = t • v := by
  have hcont : Continuous fun t : ℝ => t • v := by fun_prop
  have h0 : (0 : ℝ) • v ∈ e.target ∩ e.symm ⁻¹' interior U := by
    rw [zero_smul, ← hp0]
    exact ⟨e.map_source hp, by
      rw [mem_preimage, e.left_inv hp]
      exact mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨t, ht, htT⟩ := exists_pos_mem hcont (e.isOpen_inter_preimage_symm isOpen_interior) h0
  exact ⟨t, ht, e.symm (t • v), interior_subset htT.2, e.right_inv htT.1⟩

/-- A single corner is not a mark.  In smooth plane coordinates centred at a crossing in which
the curves are the two coordinate axes, the first quadrant alone cannot be marked: a mark is a
pair of opposite corners. -/
theorem not_isCrossingAt_quadrant {K : Set F} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hp : p ∈ e.source) (hp0 : e p = 0)
    (hK : ∀ q ∈ e.source, (q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0)) :
    ¬ IsCrossingAt K p
      ((fun q => 0 < e q 0 ∧ 0 < e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  intro h
  rcases (SurfaceDiagram.isCrossingAt_iff_of_isSmoothChart he hp hp0 hK).1 h with h1 | h1
  · -- a point of the third quadrant
    obtain ⟨t, ht, q, hq, hqe⟩ := exists_chart_eq_smul hp hp0 !₂[-1, -1] (germ_eq_iff.1 h1)
    have h2 : 0 < e q 0 * e q 1 := by
      rw [hqe]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    have h3 := (hq.2 h2).1
    rw [hqe] at h3
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h3
    linarith
  · -- a point of the first quadrant
    obtain ⟨t, ht, q, hq, hqe⟩ := exists_chart_eq_smul hp hp0 !₂[1, 1] (germ_eq_iff.1 h1)
    have h2 : 0 < e q 0 ∧ 0 < e q 1 := by
      rw [hqe]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one]
      exact ⟨ht, ht⟩
    have h3 := hq.1 h2
    nlinarith [h2.1, h2.2]

/-- There is only one empty link diagram. -/
theorem eq_of_carrier_eq_empty [IsManifold (𝓡∂ 2) ∞ F] (D D' : SurfaceDiagram B) (h : D.carrier = ∅)
    (h' : D'.carrier = ∅) : D = D' :=
  ext_carrier_mark D D' (h.trans h'.symm) fun p hp =>
    absurd (crossings_subset D hp) (by rw [h]; exact notMem_empty p)

/-- The points of a link diagram on the boundary of the surface are exactly the ends of its
arcs. -/
theorem isEndAt_iff_isBoundaryPoint [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.carrier) :
    IsEndAt D.carrier p ↔ (𝓡∂ 2).IsBoundaryPoint p := by
  refine ⟨isBoundaryPoint_of_isEndAt, fun hb => ?_⟩
  rcases D.local_model p hp with h | h | h
  · exact absurd hb
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt h))
  · exact absurd hb
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isCrossingAt h))
  · exact h

/-- At an interior point of the surface a link diagram is an arc unless the point is one of its
crossings. -/
theorem isArcAt_iff_notMem_crossings [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.carrier)
    (hi : (𝓡∂ 2).IsInteriorPoint p) : IsArcAt D.carrier p ↔ p ∉ D.crossings := by
  constructor
  · intro h hc
    exact not_isCrossingAt_of_isArcAt h _ hc
  · intro hc
    rcases D.local_model p hp with h | h | h
    · exact h
    · exact absurd h hc
    · exact absurd (isBoundaryPoint_of_isEndAt h)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hi)

/-- When the marked points lie on the boundary, a link diagram avoids them. -/
theorem disjoint_carrier [IsManifold (𝓡∂ 2) ∞ F]
    (hB : ∀ b ∈ B, (𝓡∂ 2).IsBoundaryPoint b) (D : SurfaceDiagram B) :
    Disjoint D.carrier B :=
  Set.disjoint_left.2 fun p hp hpB => (D.end_mem p hp (hB p hpB)).1 hpB

/-- Without marked points a link diagram stays in the interior of the surface: it consists of
closed curves only. -/
theorem isInteriorPoint_of_mem_carrier [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram (∅ : Set F)) {p : F}
    (hp : p ∈ D.carrier) : (𝓡∂ 2).IsInteriorPoint p := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  obtain ⟨-, b, hb', -⟩ := D.end_mem p hp hb
  exact hb'

end General

/-! ### The two marks of the crossing of two parabola arcs -/

section TwoArcs

/-- Off the two parabola arcs, the points outside the pair of corners marked by the two-arc
diagram are the points inside exactly one of the two parabolas. -/
theorem twoArcs_notMem_iff (q : EuclideanHalfSpace 2) :
    (q ∉ {q : EuclideanHalfSpace 2 |
          0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1)} ∧
        q ∉ Parabolas.twoArcs.carrier) ↔
      (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) < 0 := by
  have hK : q ∈ Parabolas.twoArcs.carrier ↔
      (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) = 0 := by
    rw [mul_eq_zero]
    refine or_congr ⟨fun h' => ?_, fun h' => ?_⟩ ⟨fun h' => ?_, fun h' => ?_⟩
    · have h'' : q.1 0 = 1 - (q.1 1 - 0) ^ 2 := h'
      rw [h'']
      ring
    · show q.1 0 = 1 - (q.1 1 - 0) ^ 2
      linarith
    · have h'' : q.1 0 = 1 - (q.1 1 - 1) ^ 2 := h'
      rw [h'']
      ring
    · show q.1 0 = 1 - (q.1 1 - 1) ^ 2
      linarith
  rw [hK]
  exact ⟨fun h' => lt_of_le_of_ne (not_lt.1 h'.1) h'.2, fun h' => ⟨not_lt.2 h'.le, h'.ne⟩⟩

/-- The crossing of the two parabola arcs has exactly two marks: the pair of corners on the same
side of both parabolas, where `x₀ + x₁² - 1` and `x₀ + (x₁ - 1)² - 1` have the same sign, which
the two-arc diagram marks, and the pair of corners inside exactly one of the two parabolas, where
they have opposite signs. -/
theorem isCrossingAt_twoArcs_iff {m : Filter.Germ (𝓝 Parabolas.c₀) Prop} :
    IsCrossingAt Parabolas.twoArcs.carrier Parabolas.c₀ m ↔
      m = ((fun q : EuclideanHalfSpace 2 =>
          0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) :
          EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) ∨
        m = ((fun q : EuclideanHalfSpace 2 =>
          (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) < 0 :
          EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) := by
  have h : IsCrossingAt Parabolas.twoArcs.carrier Parabolas.c₀
      ((fun q => q ∈ {q : EuclideanHalfSpace 2 |
        0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1)} :
        EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) :=
    Parabolas.isCrossingAt_c₀
  rw [isCrossingAt_iff_of_isCrossingAt h,
    show ((fun q => q ∉ {q : EuclideanHalfSpace 2 |
        0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1)} ∧
        q ∉ Parabolas.twoArcs.carrier :
        EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) =
      ((fun q : EuclideanHalfSpace 2 =>
          (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) < 0 :
          EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) from
      congrArg _ (funext fun q => propext (twoArcs_notMem_iff q))]
  rfl

/-- A single corner is not a mark: the corner of the crossing of the two parabola arcs that lies
outside both parabolas cannot be marked without the opposite corner, inside both. -/
theorem not_isCrossingAt_twoArcs_outer :
    ¬ IsCrossingAt Parabolas.twoArcs.carrier Parabolas.c₀
      ((fun q : EuclideanHalfSpace 2 =>
          0 < q.1 0 + q.1 1 ^ 2 - 1 ∧ 0 < q.1 0 + (q.1 1 - 1) ^ 2 - 1 :
          EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) := by
  intro h
  rcases isCrossingAt_twoArcs_iff.1 h with h1 | h1
  · -- a point inside both parabolas
    have hcont : Continuous fun t : ℝ =>
        (⟨!₂[max (3 / 4 - t) 0, 1 / 2], le_max_right _ _⟩ : EuclideanHalfSpace 2) :=
      Continuous.subtype_mk (by fun_prop) _
    have h0 : (⟨!₂[max (3 / 4 - (0 : ℝ)) 0, 1 / 2], le_max_right _ _⟩ : EuclideanHalfSpace 2) ∈
        interior {q : EuclideanHalfSpace 2 |
          (0 < q.1 0 + q.1 1 ^ 2 - 1 ∧ 0 < q.1 0 + (q.1 1 - 1) ^ 2 - 1) ↔
            0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1)} := by
      have h3 : (⟨!₂[max (3 / 4 - (0 : ℝ)) 0, 1 / 2], le_max_right _ _⟩ :
          EuclideanHalfSpace 2) = Parabolas.c₀ := by
        apply Subtype.ext
        ext i
        fin_cases i
        · show max (3 / 4 - (0 : ℝ)) 0 = 3 / 4
          norm_num
        · rfl
      rw [h3]
      exact mem_interior_iff_mem_nhds.2 (germ_eq_iff.1 h1)
    obtain ⟨t, ht, htT⟩ := exists_pos_mem hcont isOpen_interior h0
    have h4 := interior_subset htT
    have h5 : max (3 / 4 - t) 0 < 3 / 4 := max_lt (by linarith) (by norm_num)
    have h6 : 0 < (max (3 / 4 - t) 0 + (1 / 2 : ℝ) ^ 2 - 1) *
        (max (3 / 4 - t) 0 + ((1 / 2 : ℝ) - 1) ^ 2 - 1) := by nlinarith
    have h7 : 0 < max (3 / 4 - t) 0 + (1 / 2 : ℝ) ^ 2 - 1 := (h4.2 h6).1
    linarith
  · -- a point outside both parabolas
    have hcont : Continuous fun t : ℝ =>
        (⟨!₂[3 / 4 + t ^ 2, 1 / 2], add_nonneg (by norm_num) (sq_nonneg t)⟩ :
          EuclideanHalfSpace 2) :=
      Continuous.subtype_mk (by fun_prop) _
    have h0 : (⟨!₂[3 / 4 + (0 : ℝ) ^ 2, 1 / 2], add_nonneg (by norm_num) (sq_nonneg 0)⟩ :
        EuclideanHalfSpace 2) ∈
        interior {q : EuclideanHalfSpace 2 |
          (0 < q.1 0 + q.1 1 ^ 2 - 1 ∧ 0 < q.1 0 + (q.1 1 - 1) ^ 2 - 1) ↔
            (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) < 0} := by
      have h3 : (⟨!₂[3 / 4 + (0 : ℝ) ^ 2, 1 / 2], add_nonneg (by norm_num) (sq_nonneg 0)⟩ :
        EuclideanHalfSpace 2) =
          Parabolas.c₀ := by
        apply Subtype.ext
        ext i
        fin_cases i
        · show 3 / 4 + (0 : ℝ) ^ 2 = 3 / 4
          norm_num
        · rfl
      rw [h3]
      exact mem_interior_iff_mem_nhds.2 (germ_eq_iff.1 h1)
    obtain ⟨t, ht, htT⟩ := exists_pos_mem hcont isOpen_interior h0
    have h4 := interior_subset htT
    have ht2 : 0 < t ^ 2 := by positivity
    have h6 : 0 < 3 / 4 + t ^ 2 + (1 / 2 : ℝ) ^ 2 - 1 ∧
        0 < 3 / 4 + t ^ 2 + ((1 / 2 : ℝ) - 1) ^ 2 - 1 := ⟨by linarith, by linarith⟩
    have h7 : (3 / 4 + t ^ 2 + (1 / 2 : ℝ) ^ 2 - 1) *
        (3 / 4 + t ^ 2 + ((1 / 2 : ℝ) - 1) ^ 2 - 1) < 0 := h4.1 h6
    nlinarith [h6.1, h6.2]

/-- The two parabola arcs carry a second link diagram, which marks the other pair of corners at
the crossing, those inside exactly one of the two parabolas. -/
theorem exists_switch_twoArcs :
    ∃ D : SurfaceDiagram Parabolas.B₀, D.carrier = Parabolas.twoArcs.carrier ∧
      D ≠ Parabolas.twoArcs ∧
      D.mark Parabolas.c₀ = ((fun q : EuclideanHalfSpace 2 =>
          (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) < 0 :
          EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 Parabolas.c₀) Prop) := by
  obtain ⟨D, hc, -, hm, hne⟩ := exists_switch Parabolas.twoArcs
    Parabolas.c₀_mem_crossings_twoArcs (N := {q : EuclideanHalfSpace 2 |
        0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1)}) Parabolas.twoArcs_mark_c₀
  refine ⟨D, hc, hne, ?_⟩
  rw [hm]
  exact congrArg _ (funext fun q => propext (twoArcs_notMem_iff q))

end TwoArcs

/-! ### Strands of a set at a point -/

section Strands

variable {X : Type*} [TopologicalSpace X]

/-- A path that starts in the interior of a set stays in the set for some positive time. -/
theorem exists_pos_forall_mem {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1)) {U : Set X}
    (hU : U ∈ 𝓝 (γ 0)) : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 δ, γ t ∈ U := by
  have h1 : γ ⁻¹' U ∈ 𝓝[Icc 0 1] (0 : ℝ) := hγ 0 ⟨le_rfl, zero_le_one⟩ hU
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min (ε / 2) 1, ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩, fun t ht => ?_⟩
  refine h2 ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)

/-- Along a path in `K` that avoids the point `p`, a function on `K` that is locally constant away
from `p` is constant. -/
theorem strand_const {K U : Set X} {p : X} {n : ℕ} (σ : X → Fin n)
    (hσ : ∀ x ∈ K ∩ U, x ≠ p → ∀ᶠ y in 𝓝[K] x, σ y = σ x) {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc 0 1)) (hK : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ K ∧ γ t ≠ p) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hU : ∀ t ∈ Icc 0 δ, γ t ∈ U) {t : ℝ} (ht : t ∈ Ioc 0 δ) :
    σ (γ t) = σ (γ δ) := by
  have hsub : Ioc 0 δ ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2.trans hδ.2⟩
  have hsub' : Ioc 0 δ ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hδ.2⟩
  have hcont : ContinuousOn (fun s => σ (γ s)) (Ioc 0 δ) := by
    intro s hs
    have h1 : Filter.Tendsto γ (𝓝[Ioc 0 δ] s) (𝓝[K] (γ s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((hγ s (hsub hs)).mono hsub)
        (eventually_mem_nhdsWithin.mono fun u hu => (hK u (hsub' hu)).1)
    have h2 := h1.eventually
      (hσ (γ s) ⟨(hK s (hsub' hs)).1, hU s ⟨hs.1.le, hs.2⟩⟩ (hK s (hsub' hs)).2)
    show Filter.Tendsto (fun s => σ (γ s)) (𝓝[Ioc 0 δ] s) (𝓝 (σ (γ s)))
    rw [nhds_discrete, Filter.tendsto_pure]
    exact h2
  exact isPreconnected_Ioc.constant hcont ht ⟨hδ.1, le_rfl⟩

/-- **Counting strands from above.**  Let the set `K` have, near its point `p`, at most `n`
branches: a function `σ` with `n` values, locally constant on `K` away from `p`, and a continuous
function `r` that vanishes at `p`, is positive on the rest of `K` and separates the points of
each branch.  Then among `n + 1` paths in `K` that start at `p` and do not return to `p`, two
meet again. -/
theorem exists_eq_of_strands {K U : Set X} {p : X} {n : ℕ} (hUo : IsOpen U) (hpU : p ∈ U)
    (σ : X → Fin n) (r : X → ℝ)
    (hσ : ∀ x ∈ K ∩ U, x ≠ p → ∀ᶠ y in 𝓝[K] x, σ y = σ x)
    (hr : ContinuousOn r U) (hr0 : r p = 0) (hrpos : ∀ x ∈ K ∩ U, x ≠ p → 0 < r x)
    (hinj : ∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, x ≠ p → y ≠ p → σ x = σ y → r x = r y → x = y)
    (γ : Fin (n + 1) → ℝ → X) (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = p)
    (hK : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ K ∧ γ i t ≠ p) :
    ∃ i j, i ≠ j ∧ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1, γ i s = γ j t := by
  have hδ : ∀ i, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 δ, γ i t ∈ U := fun i =>
    exists_pos_forall_mem (hγ i) (by rw [h0 i]; exact hUo.mem_nhds hpU)
  choose δ hδ hδU using hδ
  obtain ⟨i, j, hij, hσij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => σ (γ i (δ i))) (by simp)
  have hend : ∀ i, γ i (δ i) ∈ K ∩ U ∧ γ i (δ i) ≠ p := fun i =>
    ⟨⟨(hK i _ (hδ i)).1, hδU i _ ⟨(hδ i).1.le, le_rfl⟩⟩, (hK i _ (hδ i)).2⟩
  set c := min (r (γ i (δ i))) (r (γ j (δ j))) with hc
  have hcpos : 0 < c := lt_min (hrpos _ (hend i).1 (hend i).2) (hrpos _ (hend j).1 (hend j).2)
  have key : ∀ k, c ≤ r (γ k (δ k)) → ∃ s ∈ Ioc 0 (δ k), r (γ k s) = c := by
    intro k hk
    have hcont : ContinuousOn (fun s => r (γ k s)) (Icc 0 (δ k)) :=
      hr.comp ((hγ k).mono fun s hs => ⟨hs.1, hs.2.trans (hδ k).2⟩) (hδU k)
    obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc (hδ k).1.le hcont
      (show c ∈ Icc (r (γ k 0)) (r (γ k (δ k))) by rw [h0 k, hr0]; exact ⟨hcpos.le, hk⟩)
    have hsc' : r (γ k s) = c := hsc
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => ?_, hs.2⟩, hsc'⟩
    rw [← h, h0 k, hr0] at hsc'
    exact hcpos.ne hsc'
  obtain ⟨s, hs, hsc⟩ := key i (min_le_left _ _)
  obtain ⟨t, ht, htc⟩ := key j (min_le_right _ _)
  have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hδ i).2⟩
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hδ j).2⟩
  refine ⟨i, j, hij, s, hs1, t, ht1, ?_⟩
  refine hinj _ ⟨(hK i s hs1).1, hδU i s ⟨hs.1.le, hs.2⟩⟩ _
    ⟨(hK j t ht1).1, hδU j t ⟨ht.1.le, ht.2⟩⟩ (hK i s hs1).2 (hK j t ht1).2 ?_ (hsc.trans htc.symm)
  rw [strand_const σ hσ (hγ i) (hK i) (hδ i) (hδU i) hs,
    strand_const σ hσ (hγ j) (hK j) (hδ j) (hδU j) ht]
  exact hσij

/-- **Counting strands from below.**  Let the set `K` have, near its point `p`, at least `n`
branches: a function `σ` with `n` values, locally constant on `K` away from `p`, each value of
which is taken on `K` arbitrarily near `p`.  Then fewer than `n` paths in `K` that start at `p`
do not cover `K` near `p`. -/
theorem frequently_forall_ne_of_strands [T2Space X] {K U : Set X} {p : X} {n m : ℕ}
    (hmn : m < n) (hUo : IsOpen U) (hpU : p ∈ U) (σ : X → Fin n)
    (hσ : ∀ x ∈ K ∩ U, x ≠ p → ∀ᶠ y in 𝓝[K] x, σ y = σ x)
    (hacc : ∀ j : Fin n, ∃ᶠ x in 𝓝 p, x ∈ K ∩ U ∧ x ≠ p ∧ σ x = j)
    (γ : Fin m → ℝ → X) (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = p)
    (hK : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ K ∧ γ i t ≠ p) :
    ∃ᶠ x in 𝓝 p, x ∈ K ∧ x ≠ p ∧ ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ x := by
  have hδ : ∀ i, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 δ, γ i t ∈ U := fun i =>
    exists_pos_forall_mem (hγ i) (by rw [h0 i]; exact hUo.mem_nhds hpU)
  choose δ hδ hδU using hδ
  -- a branch that no path enters
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, ∀ i, σ (γ i (δ i)) ≠ j₀ := by
    by_contra hcon
    have hsurj : Function.Surjective fun i => σ (γ i (δ i)) := fun j₀ => by
      by_contra hj
      exact hcon ⟨j₀, fun i hi => hj ⟨i, hi⟩⟩
    have := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fin] at this
    omega
  -- the far parts of the paths stay away from `p`
  have hfar : ∀ i, ∀ᶠ x in 𝓝 p, x ∉ γ i '' Icc (δ i) 1 := by
    intro i
    have hcomp : IsCompact (γ i '' Icc (δ i) 1) :=
      isCompact_Icc.image_of_continuousOn ((hγ i).mono fun s hs => ⟨(hδ i).1.le.trans hs.1, hs.2⟩)
    refine hcomp.isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨s, hs, hsp⟩
    exact (hK i s ⟨(hδ i).1.trans_le hs.1, hs.2⟩).2 hsp
  refine ((hacc j₀).and_eventually (Filter.eventually_all.2 hfar)).mono ?_
  rintro x ⟨⟨hxK, hxp, hxσ⟩, hxfar⟩
  refine ⟨hxK.1, hxp, fun i t ht htx => ?_⟩
  rcases le_or_gt t (δ i) with h | h
  · refine hj₀ i ?_
    rw [← strand_const σ hσ (hγ i) (hK i) (hδ i) (hδU i) ⟨ht.1, h⟩, htx, hxσ]
  · exact hxfar i ⟨t, ⟨h.le, ht.2⟩, htx⟩

/-- Points near `p` found along a path in local coordinates: if the path `g` starts at the image
of `p` and `P` holds at the preimage of `g t` for all small positive `t`, then `P` holds
arbitrarily near `p`. -/
theorem frequently_symm_path {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y)
    {p : X} (hp : p ∈ e.source) {g : ℝ → Y} (hg : Continuous g) (hg0 : g 0 = e p) {P : X → Prop}
    (hP : ∀ t : ℝ, 0 < t → g t ∈ e.target → P (e.symm (g t))) : ∃ᶠ x in 𝓝 p, P x := by
  have h0t : g 0 ∈ e.target := hg0 ▸ e.map_source hp
  have h2 : e.symm (g 0) = p := by rw [hg0, e.left_inv hp]
  have h1 : ContinuousAt (fun t => e.symm (g t)) 0 :=
    ContinuousAt.comp (f := g) (g := e.symm) (e.continuousAt_symm h0t) hg.continuousAt
  have htend : Filter.Tendsto (fun t => e.symm (g t)) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.frequently (Filter.Eventually.frequently ?_)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ e.target :=
    (hg.continuousAt.eventually (e.open_target.mem_nhds h0t)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h3, eventually_mem_nhdsWithin] with t ht htpos
  exact hP t htpos ht

end Strands

/-! ### A link diagram is a graph whose vertices have valence four -/

section Valence

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- The branches of an arc: near a point `p` at which the set `K` is an arc, the rest of `K` falls
into two branches, each of them a ray from `p`. -/
theorem exists_branches_of_isArcAt {K : Set F} {p : F} (h : IsArcAt K p) :
    ∃ (U : Set F) (σ : F → Fin 2) (r : F → ℝ), IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ K ∩ U, x ≠ p → ∀ᶠ y in 𝓝[K] x, σ y = σ x) ∧
      ContinuousOn r U ∧ r p = 0 ∧ (∀ x ∈ K ∩ U, x ≠ p → 0 < r x) ∧
      (∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, x ≠ p → y ≠ p → σ x = σ y → r x = r y → x = y) ∧
      ∀ j : Fin 2, ∃ᶠ x in 𝓝 p, x ∈ K ∩ U ∧ x ≠ p ∧ σ x = j := by
  obtain ⟨e, -, hp, hp0, hK⟩ := isArcAt_iff.1 h
  have hne : ∀ x ∈ e.source, x ≠ p → e x ≠ 0 := fun x hx hxp h0 =>
    hxp (e.injOn hx hp (h0.trans hp0.symm))
  have hc0 : ContinuousOn (fun x => e x 0) e.source :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn e.continuousOn
  have hx0 : ∀ x ∈ K ∩ e.source, x ≠ p → e x 0 ≠ 0 := by
    rintro x ⟨hxK, hxs⟩ hxp h0
    refine hne x hxs hxp ?_
    ext i
    fin_cases i
    · exact h0
    · exact (hK x hxs).1 hxK
  refine ⟨e.source, fun x => if 0 < e x 0 then 0 else 1, fun x => |e x 0|, e.open_source, hp,
    ?_, continuous_abs.comp_continuousOn hc0, by simp [hp0],
    fun x hx hxp => abs_pos.2 (hx0 x hx hxp), ?_, ?_⟩
  · rintro x hx hxp
    have hcx : ContinuousAt (fun y => e y 0) x := hc0.continuousAt (e.open_source.mem_nhds hx.2)
    rcases lt_or_gt_of_ne (hx0 x hx hxp) with hlt | hgt
    · filter_upwards [nhdsWithin_le_nhds (hcx.eventually (gt_mem_nhds hlt))] with y hy
      rw [if_neg (not_lt.2 (le_of_lt hy)), if_neg (not_lt.2 hlt.le)]
    · filter_upwards [nhdsWithin_le_nhds (hcx.eventually (lt_mem_nhds hgt))] with y hy
      rw [if_pos hy, if_pos hgt]
  · rintro x hx y hy hxp hyp hσ hr
    refine e.injOn hx.2 hy.2 ?_
    have h1 : e x 1 = e y 1 := by rw [(hK x hx.2).1 hx.1, (hK y hy.2).1 hy.1]
    have h0 : e x 0 = e y 0 := by
      have hr' : |e x 0| = |e y 0| := hr
      by_cases hxpos : 0 < e x 0
      · have hypos : 0 < e y 0 := by
          by_contra hcon
          simp [hxpos, hcon] at hσ
        rwa [abs_of_pos hxpos, abs_of_pos hypos] at hr'
      · have hyneg : ¬ 0 < e y 0 := by
          intro hcon
          simp [hxpos, hcon] at hσ
        rw [abs_of_nonpos (not_lt.1 hxpos), abs_of_nonpos (not_lt.1 hyneg)] at hr'
        linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro j
    have hmain : ∀ a : ℝ, a ≠ 0 → ∃ᶠ x in 𝓝 p, x ∈ K ∩ e.source ∧ x ≠ p ∧
        (if 0 < e x 0 then (0 : Fin 2) else 1) = if 0 < a then 0 else 1 := by
      intro a ha
      have hg : Continuous fun t : ℝ => (!₂[a * t, 0] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
      refine frequently_symm_path e hp hg ?_ fun t ht htt => ?_
      · rw [hp0]
        ext i
        fin_cases i <;> simp
      · have hs := e.map_target htt
        have hval : e (e.symm !₂[a * t, 0]) = !₂[a * t, 0] := e.right_inv htt
        refine ⟨⟨(hK _ hs).2 (by rw [hval]; rfl), hs⟩, fun heq => ?_, ?_⟩
        · have h1 : (!₂[a * t, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
            rw [← hval, heq, hp0]
            rfl
          have h2 : a * t = 0 := h1
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact ha h3
          · exact ht.ne' h3
        · rw [hval]
          have h1 : (!₂[a * t, 0] : EuclideanSpace ℝ (Fin 2)) 0 = a * t := rfl
          rw [h1]
          by_cases hapos : 0 < a
          · rw [if_pos (mul_pos hapos ht), if_pos hapos]
          · rw [if_neg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hapos) ht.le)),
              if_neg hapos]
    fin_cases j
    · exact (hmain 1 one_ne_zero).mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans (if_pos one_pos)⟩
    · exact (hmain (-1) (by norm_num)).mono fun x hx =>
        ⟨hx.1, hx.2.1, hx.2.2.trans (if_neg (by norm_num))⟩

/-- A labelling of the four half-axes of the cross in the plane. -/
theorem exists_cross_label : ∃ β : ℝ → ℝ → Fin 4,
    (∀ a b : ℝ, 0 < a → β a b = 0) ∧ (∀ a b : ℝ, a < 0 → β a b = 1) ∧
      (∀ b : ℝ, 0 < b → β 0 b = 2) ∧ (∀ b : ℝ, b < 0 → β 0 b = 3) :=
  ⟨fun a b => if 0 < a then 0 else if a < 0 then 1 else if 0 < b then 2 else 3,
    fun a b h => if_pos h,
    fun a b h => by
      show (if 0 < a then (0 : Fin 4) else if a < 0 then 1 else if 0 < b then 2 else 3) = 1
      rw [if_neg (not_lt.2 h.le), if_pos h],
    fun b h => by
      show (if (0 : ℝ) < 0 then (0 : Fin 4) else if (0 : ℝ) < 0 then 1 else
        if 0 < b then 2 else 3) = 2
      rw [if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), if_pos h],
    fun b h => by
      show (if (0 : ℝ) < 0 then (0 : Fin 4) else if (0 : ℝ) < 0 then 1 else
        if 0 < b then 2 else 3) = 3
      rw [if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), if_neg (not_lt.2 h.le)]⟩

/-- A point of the cross other than the origin lies on exactly one of the four half-axes. -/
theorem cross_label_cases {β : ℝ → ℝ → Fin 4} (h0 : ∀ a b : ℝ, 0 < a → β a b = 0)
    (h1 : ∀ a b : ℝ, a < 0 → β a b = 1) (h2 : ∀ b : ℝ, 0 < b → β 0 b = 2)
    (h3 : ∀ b : ℝ, b < 0 → β 0 b = 3) {a b : ℝ} (hab : a = 0 ∨ b = 0)
    (hne : ¬ (a = 0 ∧ b = 0)) :
    (0 < a ∧ b = 0 ∧ β a b = 0) ∨ (a < 0 ∧ b = 0 ∧ β a b = 1) ∨
      (a = 0 ∧ 0 < b ∧ β a b = 2) ∨ (a = 0 ∧ b < 0 ∧ β a b = 3) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inr (Or.inl ⟨ha, hab.resolve_left ha.ne, h1 a b ha⟩)
  · subst ha
    rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hb, h3 b hb⟩))
    · exact absurd ⟨rfl, hb⟩ hne
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hb, h2 b hb⟩))
  · exact Or.inl ⟨ha, hab.resolve_left ha.ne', h0 a b ha⟩

/-- Two points of the cross on the same half-axis and at the same distance from the origin are
equal. -/
theorem cross_eq_of_label_eq {β : ℝ → ℝ → Fin 4} (h0 : ∀ a b : ℝ, 0 < a → β a b = 0)
    (h1 : ∀ a b : ℝ, a < 0 → β a b = 1) (h2 : ∀ b : ℝ, 0 < b → β 0 b = 2)
    (h3 : ∀ b : ℝ, b < 0 → β 0 b = 3) {a b c d : ℝ} (hab : a = 0 ∨ b = 0) (hcd : c = 0 ∨ d = 0)
    (hab0 : ¬ (a = 0 ∧ b = 0)) (hcd0 : ¬ (c = 0 ∧ d = 0)) (hβ : β a b = β c d)
    (hr : |a| + |b| = |c| + |d|) : a = c ∧ b = d := by
  rcases cross_label_cases h0 h1 h2 h3 hab hab0 with ⟨ha, hb, hl⟩ | ⟨ha, hb, hl⟩ | ⟨ha, hb, hl⟩ |
    ⟨ha, hb, hl⟩ <;>
  rcases cross_label_cases h0 h1 h2 h3 hcd hcd0 with ⟨hc, hd, hl'⟩ | ⟨hc, hd, hl'⟩ |
    ⟨hc, hd, hl'⟩ | ⟨hc, hd, hl'⟩ <;>
  rw [hl, hl'] at hβ <;>
  first
    | exact absurd hβ (by decide)
    | (subst hb; subst hd; rw [abs_of_pos ha, abs_of_pos hc] at hr; simp at hr; exact ⟨hr, rfl⟩)
    | (subst hb; subst hd; rw [abs_of_neg ha, abs_of_neg hc] at hr; simp at hr; exact ⟨hr, rfl⟩)
    | (subst ha; subst hc; rw [abs_of_pos hb, abs_of_pos hd] at hr; simp at hr; exact ⟨rfl, hr⟩)
    | (subst ha; subst hc; rw [abs_of_neg hb, abs_of_neg hd] at hr; simp at hr; exact ⟨rfl, hr⟩)

/-- The branches of a crossing: near a point `p` at which the set `K` is a crossing, the rest of
`K` falls into four branches, each of them a ray from `p`. -/
theorem exists_branches_of_isCrossingAt {K : Set F} {p : F} {m : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt K p m) :
    ∃ (U : Set F) (σ : F → Fin 4) (r : F → ℝ), IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ K ∩ U, x ≠ p → ∀ᶠ y in 𝓝[K] x, σ y = σ x) ∧
      ContinuousOn r U ∧ r p = 0 ∧ (∀ x ∈ K ∩ U, x ≠ p → 0 < r x) ∧
      (∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, x ≠ p → y ≠ p → σ x = σ y → r x = r y → x = y) ∧
      ∀ j : Fin 4, ∃ᶠ x in 𝓝 p, x ∈ K ∩ U ∧ x ≠ p ∧ σ x = j := by
  obtain ⟨e, -, hp, hp0, hK, -⟩ := isCrossingAt_iff.1 h
  obtain ⟨β, h0, h1, h2, h3⟩ := exists_cross_label
  have hc : ∀ i : Fin 2, ContinuousOn (fun x => e x i) e.source := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn e.continuousOn
  have hne : ∀ x ∈ K ∩ e.source, x ≠ p → ¬ (e x 0 = 0 ∧ e x 1 = 0) := by
    rintro x ⟨-, hxs⟩ hxp ⟨ha, hb⟩
    refine hxp (e.injOn hxs hp ?_)
    rw [hp0]
    ext i
    fin_cases i
    · exact ha
    · exact hb
  have hcase := fun x (hx : x ∈ K ∩ e.source) (hxp : x ≠ p) =>
    cross_label_cases h0 h1 h2 h3 ((hK x hx.2).1 hx.1) (hne x hx hxp)
  refine ⟨e.source, fun x => β (e x 0) (e x 1), fun x => |e x 0| + |e x 1|, e.open_source, hp,
    ?_, (continuous_abs.comp_continuousOn (hc 0)).add (continuous_abs.comp_continuousOn (hc 1)),
    by simp [hp0], ?_, ?_, ?_⟩
  · rintro x hx hxp
    have hc0 : ContinuousAt (fun y => e y 0) x := (hc 0).continuousAt (e.open_source.mem_nhds hx.2)
    have hc1 : ContinuousAt (fun y => e y 1) x := (hc 1).continuousAt (e.open_source.mem_nhds hx.2)
    have hsrc : ∀ᶠ y in 𝓝[K] x, y ∈ K ∩ e.source :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (e.open_source.mem_nhds hx.2))
    rcases hcase x hx hxp with ⟨ha, -, hl⟩ | ⟨ha, -, hl⟩ | ⟨ha, hb, hl⟩ | ⟨ha, hb, hl⟩
    · filter_upwards [nhdsWithin_le_nhds (hc0.eventually (lt_mem_nhds ha))] with y hy
      show β (e y 0) (e y 1) = β (e x 0) (e x 1)
      rw [hl, h0 _ _ hy]
    · filter_upwards [nhdsWithin_le_nhds (hc0.eventually (gt_mem_nhds ha))] with y hy
      show β (e y 0) (e y 1) = β (e x 0) (e x 1)
      rw [hl, h1 _ _ hy]
    · filter_upwards [nhdsWithin_le_nhds (hc1.eventually (lt_mem_nhds hb)), hsrc] with y hy hys
      show β (e y 0) (e y 1) = β (e x 0) (e x 1)
      have hy0 : e y 0 = 0 := ((hK y hys.2).1 hys.1).resolve_right hy.ne'
      rw [hl, hy0, h2 _ hy]
    · filter_upwards [nhdsWithin_le_nhds (hc1.eventually (gt_mem_nhds hb)), hsrc] with y hy hys
      show β (e y 0) (e y 1) = β (e x 0) (e x 1)
      have hy0 : e y 0 = 0 := ((hK y hys.2).1 hys.1).resolve_right hy.ne
      rw [hl, hy0, h3 _ hy]
  · rintro x hx hxp
    have := hne x hx hxp
    by_contra hcon
    have h4 : |e x 0| + |e x 1| = 0 :=
      le_antisymm (not_lt.1 hcon) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have h5 : |e x 0| = 0 := by linarith [abs_nonneg (e x 0), abs_nonneg (e x 1)]
    have h6 : |e x 1| = 0 := by linarith [abs_nonneg (e x 0), abs_nonneg (e x 1)]
    exact this ⟨abs_eq_zero.1 h5, abs_eq_zero.1 h6⟩
  · rintro x hx y hy hxp hyp hσ hr
    obtain ⟨h7, h8⟩ := cross_eq_of_label_eq h0 h1 h2 h3 ((hK x hx.2).1 hx.1)
      ((hK y hy.2).1 hy.1) (hne x hx hxp) (hne y hy hyp) hσ hr
    refine e.injOn hx.2 hy.2 ?_
    ext i
    fin_cases i
    · exact h7
    · exact h8
  · have hmain : ∀ (a b : ℝ) (j : Fin 4), (a = 0 ∨ b = 0) → ¬ (a = 0 ∧ b = 0) →
        (∀ t : ℝ, 0 < t → β (a * t) (b * t) = j) →
        ∃ᶠ x in 𝓝 p, x ∈ K ∩ e.source ∧ x ≠ p ∧ β (e x 0) (e x 1) = j := by
      intro a b j hab hab0 hj
      have hg : Continuous fun t : ℝ => (!₂[a * t, b * t] : EuclideanSpace ℝ (Fin 2)) := by
        fun_prop
      refine frequently_symm_path e hp hg ?_ fun t ht htt => ?_
      · rw [hp0]
        ext i
        fin_cases i <;> simp
      · have hs := e.map_target htt
        have hval : e (e.symm !₂[a * t, b * t]) = !₂[a * t, b * t] := e.right_inv htt
        have hv0 : e (e.symm !₂[a * t, b * t]) 0 = a * t := by rw [hval]; rfl
        have hv1 : e (e.symm !₂[a * t, b * t]) 1 = b * t := by rw [hval]; rfl
        refine ⟨⟨(hK _ hs).2 ?_, hs⟩, fun heq => ?_, ?_⟩
        · rw [hv0, hv1]
          rcases hab with h | h
          · exact Or.inl (by rw [h, zero_mul])
          · exact Or.inr (by rw [h, zero_mul])
        · have h5 : a * t = 0 := by rw [← hv0, heq, hp0]; rfl
          have h6 : b * t = 0 := by rw [← hv1, heq, hp0]; rfl
          exact hab0 ⟨(mul_eq_zero.1 h5).resolve_right ht.ne',
            (mul_eq_zero.1 h6).resolve_right ht.ne'⟩
        · rw [hv0, hv1]
          exact hj t ht
    intro j
    fin_cases j
    · exact hmain 1 0 0 (Or.inr rfl) (by norm_num) fun t ht => h0 _ _ (by linarith)
    · exact hmain (-1) 0 1 (Or.inr rfl) (by norm_num) fun t ht => h1 _ _ (by linarith)
    · exact hmain 0 1 2 (Or.inl rfl) (by norm_num) fun t ht => by
        rw [zero_mul]
        exact h2 _ (by linarith)
    · exact hmain 0 (-1) 3 (Or.inl rfl) (by norm_num) fun t ht => by
        rw [zero_mul]
        exact h3 _ (by linarith)

/-- The branch of an end: near a point `p` at which the set `K` is the end of an arc, the rest of
`K` is a single branch, a ray from `p`. -/
theorem exists_branches_of_isEndAt {K : Set F} {p : F} (h : IsEndAt K p) :
    ∃ (U : Set F) (σ : F → Fin 1) (r : F → ℝ), IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ K ∩ U, x ≠ p → ∀ᶠ y in 𝓝[K] x, σ y = σ x) ∧
      ContinuousOn r U ∧ r p = 0 ∧ (∀ x ∈ K ∩ U, x ≠ p → 0 < r x) ∧
      (∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, x ≠ p → y ≠ p → σ x = σ y → r x = r y → x = y) ∧
      ∀ j : Fin 1, ∃ᶠ x in 𝓝 p, x ∈ K ∩ U ∧ x ≠ p ∧ σ x = j := by
  obtain ⟨e, -, hp, hp0, hK⟩ := isEndAt_iff.1 h
  have hc0 : ContinuousOn (fun x => (e x).1 0) e.source :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_subtype_val).comp_continuousOn e.continuousOn
  have hext : ∀ z w : EuclideanHalfSpace 2, z.1 0 = w.1 0 → z.1 1 = w.1 1 → z = w := by
    intro z w h0 h1
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hpos : ∀ x ∈ K ∩ e.source, x ≠ p → 0 < (e x).1 0 := by
    rintro x ⟨hxK, hxs⟩ hxp
    refine lt_of_le_of_ne (e x).2 fun h0 => hxp (e.injOn hxs hp ?_)
    rw [hp0]
    exact hext _ _ h0.symm ((hK x hxs).1 hxK)
  refine ⟨e.source, fun _ => 0, fun x => (e x).1 0, e.open_source, hp,
    fun x _ _ => Filter.Eventually.of_forall fun _ => rfl, hc0,
    by show (e p).1 0 = 0; rw [hp0]; rfl, hpos, ?_, ?_⟩
  · rintro x hx y hy - - - hr
    exact e.injOn hx.2 hy.2 (hext _ _ hr (by rw [(hK x hx.2).1 hx.1, (hK y hy.2).1 hy.1]))
  · intro j
    have hg : Continuous fun t : ℝ => (⟨!₂[|t|, 0], abs_nonneg t⟩ : EuclideanHalfSpace 2) :=
      Continuous.subtype_mk (by fun_prop) _
    refine frequently_symm_path e hp hg ?_ fun t ht htt => ?_
    · rw [hp0]
      exact hext _ _ abs_zero rfl
    · have hs := e.map_target htt
      have hval : e (e.symm ⟨!₂[|t|, 0], abs_nonneg t⟩) = ⟨!₂[|t|, 0], abs_nonneg t⟩ :=
        e.right_inv htt
      refine ⟨⟨(hK _ hs).2 (by rw [hval]; rfl), hs⟩, fun heq => ?_, Subsingleton.elim _ _⟩
      have h5 : |t| = 0 := by
        have h6 : (e (e.symm ⟨!₂[|t|, 0], abs_nonneg t⟩)).1 0 = |t| := by rw [hval]; rfl
        rw [← h6, heq, hp0]
        rfl
      exact ht.ne' (abs_eq_zero.1 h5)

/-- No more strands than the local model has: at a point `p` where the set `K` is an arc
(`n = 2`), a crossing (`n = 4`) or the end of an arc (`n = 1`), among more than `n` paths in `K`
that start at `p` and do not return to `p`, two meet again. -/
theorem exists_eq_of_local_model {K : Set F} {p : F} {n m : ℕ} (hnm : n < m)
    (h : n = 2 ∧ IsArcAt K p ∨ n = 4 ∧ (∃ c, IsCrossingAt K p c) ∨ n = 1 ∧ IsEndAt K p)
    (γ : Fin m → ℝ → F) (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = p)
    (hK : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ K ∧ γ i t ≠ p) :
    ∃ i j, i ≠ j ∧ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1, γ i s = γ j t := by
  have key : ∀ (U : Set F) (σ : F → Fin n) (r : F → ℝ), IsOpen U → p ∈ U →
      (∀ x ∈ K ∩ U, x ≠ p → ∀ᶠ y in 𝓝[K] x, σ y = σ x) →
      ContinuousOn r U → r p = 0 → (∀ x ∈ K ∩ U, x ≠ p → 0 < r x) →
      (∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, x ≠ p → y ≠ p → σ x = σ y → r x = r y → x = y) →
      ∃ i j, i ≠ j ∧ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1, γ i s = γ j t := by
    intro U σ r hUo hpU hσ hr hr0 hrpos hinj
    obtain ⟨i, j, hij, s, hs, t, ht, hst⟩ := exists_eq_of_strands hUo hpU σ r hσ hr hr0 hrpos hinj
      (fun i => γ (Fin.castLE hnm i)) (fun i => hγ _) (fun i => h0 _) (fun i => hK _)
    exact ⟨_, _, fun heq => hij (Fin.castLE_injective hnm heq), s, hs, t, ht, hst⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, c, h⟩ | ⟨rfl, h⟩
  · obtain ⟨U, σ, r, hUo, hpU, hσ, hr, hr0, hrpos, hinj, -⟩ := exists_branches_of_isArcAt h
    exact key U σ r hUo hpU hσ hr hr0 hrpos hinj
  · obtain ⟨U, σ, r, hUo, hpU, hσ, hr, hr0, hrpos, hinj, -⟩ := exists_branches_of_isCrossingAt h
    exact key U σ r hUo hpU hσ hr hr0 hrpos hinj
  · obtain ⟨U, σ, r, hUo, hpU, hσ, hr, hr0, hrpos, hinj, -⟩ := exists_branches_of_isEndAt h
    exact key U σ r hUo hpU hσ hr hr0 hrpos hinj

/-- No fewer strands than the local model has: at a point `p` where the set `K` is an arc
(`n = 2`), a crossing (`n = 4`) or the end of an arc (`n = 1`), fewer than `n` paths in `K` that
start at `p` do not cover `K` near `p`. -/
theorem frequently_forall_ne_of_local_model [T2Space F] {K : Set F} {p : F} {n m : ℕ}
    (hmn : m < n)
    (h : n = 2 ∧ IsArcAt K p ∨ n = 4 ∧ (∃ c, IsCrossingAt K p c) ∨ n = 1 ∧ IsEndAt K p)
    (γ : Fin m → ℝ → F) (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = p)
    (hK : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ K ∧ γ i t ≠ p) :
    ∃ᶠ x in 𝓝 p, x ∈ K ∧ x ≠ p ∧ ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ x := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, c, h⟩ | ⟨rfl, h⟩
  · obtain ⟨U, σ, r, hUo, hpU, hσ, -, -, -, -, hacc⟩ := exists_branches_of_isArcAt h
    exact frequently_forall_ne_of_strands hmn hUo hpU σ hσ hacc γ hγ h0 hK
  · obtain ⟨U, σ, r, hUo, hpU, hσ, -, -, -, -, hacc⟩ := exists_branches_of_isCrossingAt h
    exact frequently_forall_ne_of_strands hmn hUo hpU σ hσ hacc γ hγ h0 hK
  · obtain ⟨U, σ, r, hUo, hpU, hσ, -, -, -, -, hacc⟩ := exists_branches_of_isEndAt h
    exact frequently_forall_ne_of_strands hmn hUo hpU σ hσ hacc γ hγ h0 hK

/-- **A link diagram is a graph whose vertices have valence four.**  Let `m` strands leave the
point `p` of a link diagram: `m` paths in the diagram that start at `p`, do not return to `p`, do
not meet one another, and together cover the diagram near `p`.  Then `m = 2` and `p` is a point
of an arc, or `m = 4` and `p` is a crossing, or `m = 1` and `p` is the end of an arc on the
boundary. -/
theorem strands_eq [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.carrier) {m : ℕ}
    (γ : Fin m → ℝ → F) (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = p)
    (hK : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ D.carrier ∧ γ i t ≠ p)
    (hdisj : ∀ i j, i ≠ j → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, γ i s ≠ γ j t)
    (hcover : ∀ᶠ q in 𝓝 p, q ∈ D.carrier → q = p ∨ ∃ i, ∃ t ∈ Ioc (0 : ℝ) 1, γ i t = q) :
    m = 2 ∧ IsArcAt D.carrier p ∨ m = 4 ∧ p ∈ D.crossings ∨ m = 1 ∧ IsEndAt D.carrier p := by
  have key : ∀ n : ℕ, (n = 2 ∧ IsArcAt D.carrier p ∨ n = 4 ∧ (∃ c, IsCrossingAt D.carrier p c) ∨
      n = 1 ∧ IsEndAt D.carrier p) → m = n := by
    intro n hn
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exfalso
      obtain ⟨x, ⟨hxK, hxp, hx⟩, hxc⟩ :=
        ((frequently_forall_ne_of_local_model hlt hn γ hγ h0 hK).and_eventually hcover).exists
      rcases hxc hxK with h | ⟨i, t, ht, htx⟩
      · exact hxp h
      · exact hx i t ht htx
    · exact heq
    · exfalso
      obtain ⟨i, j, hij, s, hs, t, ht, hst⟩ := exists_eq_of_local_model hgt hn γ hγ h0 hK
      exact hdisj i j hij s hs t ht hst
  rcases D.local_model p hp with h | h | h
  · exact Or.inl ⟨key 2 (Or.inl ⟨rfl, h⟩), h⟩
  · exact Or.inr (Or.inl ⟨key 4 (Or.inr (Or.inl ⟨rfl, _, h⟩)), h⟩)
  · exact Or.inr (Or.inr ⟨key 1 (Or.inr (Or.inr ⟨rfl, h⟩)), h⟩)

/-- At most four strands of a link diagram leave one point: among five paths in the diagram that
start at a point and do not return to it, two meet again.  In particular three curves of a
diagram never pass through one point. -/
theorem exists_eq_of_five_strands [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.carrier)
    (γ : Fin 5 → ℝ → F) (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = p)
    (hK : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ D.carrier ∧ γ i t ≠ p) :
    ∃ i j, i ≠ j ∧ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1, γ i s = γ j t := by
  rcases D.local_model p hp with h | h | h
  · exact exists_eq_of_local_model (n := 2) (by norm_num) (Or.inl ⟨rfl, h⟩) γ hγ h0 hK
  · exact exists_eq_of_local_model (n := 4) (by norm_num) (Or.inr (Or.inl ⟨rfl, _, h⟩)) γ hγ h0 hK
  · exact exists_eq_of_local_model (n := 1) (by norm_num) (Or.inr (Or.inr ⟨rfl, h⟩)) γ hγ h0 hK

/-- On the boundary of the surface a single strand of a link diagram leaves each point: two paths
in the diagram that start at a boundary point and do not return to it meet again.  So no curve
of a diagram touches the boundary and goes on. -/
theorem exists_eq_of_two_strands [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.carrier)
    (hb : (𝓡∂ 2).IsBoundaryPoint p) (γ : Fin 2 → ℝ → F)
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = p)
    (hK : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∈ D.carrier ∧ γ i t ≠ p) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1, γ 0 s = γ 1 t := by
  have hend : IsEndAt D.carrier p := by
    rcases D.local_model p hp with h | h | h
    · exact absurd hb
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt h))
    · exact absurd hb
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isCrossingAt h))
    · exact h
  obtain ⟨i, j, hij, s, hs, t, ht, hst⟩ :=
    exists_eq_of_local_model (n := 1) (by norm_num) (Or.inr (Or.inr ⟨rfl, hend⟩)) γ hγ h0 hK
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨s, hs, t, ht, hst⟩
  · exact ⟨t, ht, s, hs, hst.symm⟩
  · exact absurd rfl hij

end Valence

/-! ### Crossings are transverse -/

section Tangent

/-- A function bounded by the square of a function that vanishes at `0` and is differentiable
there has derivative `0` at `0`. -/
theorem deriv_eq_zero_of_abs_le_sq {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (hg0 : g 0 = 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), |f t| ≤ g t ^ 2) :
    f' = 0 := by
  have hf0 : f 0 = 0 := by
    have h1 := h.self_of_nhds
    rw [hg0] at h1
    exact abs_eq_zero.1 (le_antisymm (by simpa using h1) (abs_nonneg _))
  have h1 : Filter.Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 f') := hf.tendsto_slope
  have h2 : Filter.Tendsto (slope (fun t => g t ^ 2) 0) (𝓝[≠] 0) (𝓝 0) := by
    have h3 : Filter.Tendsto (slope (fun t => g t ^ 2) 0) (𝓝[≠] 0)
        (𝓝 (((2 : ℕ) : ℝ) * g 0 ^ (2 - 1) * g')) := (hg.pow 2).tendsto_slope
    rw [hg0] at h3
    simpa using h3
  have h3 : Filter.Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using h2.abs)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    rw [slope_def_field, slope_def_field, hf0, hg0, Real.norm_eq_abs]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_div]
    exact div_le_div_of_nonneg_right (ht.trans (le_abs_self _)) (abs_nonneg t)
  exact tendsto_nhds_unique h1 h3

/-- No diffeomorphism between open subsets of the plane carries the two coordinate axes into a
pair of curves tangent to each other, such as a line and a parabola that touches it: its
derivative at the origin would send both basis vectors into the common tangent line. -/
theorem not_forall_cross_abs_le_sq
    (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hψ : ContDiffOn ℝ ∞ ψ ψ.source) (hψ' : ContDiffOn ℝ ∞ ψ.symm ψ.target)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ψ.source) :
    ¬ ∀ x ∈ ψ.source, (x 0 = 0 ∨ x 1 = 0) → |ψ x 1 - ψ 0 1| ≤ (ψ x 0 - ψ 0 0) ^ 2 := by
  intro hcross
  have h0t : ψ 0 ∈ ψ.target := ψ.map_source h0
  have hd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 :=
    ((hψ.contDiffAt (ψ.open_source.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (ψ 0)) (ψ 0) :=
    ((hψ'.contDiffAt (ψ.open_target.mem_nhds h0t)).differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (ψ ∘ ψ.symm) ((fderiv ℝ ψ 0).comp (fderiv ℝ ψ.symm (ψ 0))) (ψ 0) := by
    refine HasFDerivAt.comp (ψ 0) ?_ hd'
    rw [ψ.left_inv h0]
    exact hd
  have hid : HasFDerivAt (ψ ∘ ψ.symm) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (ψ 0) := by
    refine (hasFDerivAt_id (ψ 0)).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds h0t] with y hy
    exact ψ.right_inv hy
  have hDD' : (fderiv ℝ ψ 0).comp (fderiv ℝ ψ.symm (ψ 0)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := hcomp.unique hid
  have haxis : ∀ v : EuclideanSpace ℝ (Fin 2), (v 0 = 0 ∨ v 1 = 0) → fderiv ℝ ψ 0 v 1 = 0 := by
    intro v hv
    have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
    have hg : HasDerivAt (fun t : ℝ => ψ (t • v)) (fderiv ℝ ψ 0 v) 0 := by
      have hd0 : HasFDerivAt ψ (fderiv ℝ ψ 0) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact hd
      exact hd0.comp_hasDerivAt (0 : ℝ) hline
    have hg1 : HasDerivAt (fun t : ℝ => ψ (t • v) 1 - ψ 0 1) (fderiv ℝ ψ 0 v 1) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hg).sub_const _
    have hg0 : HasDerivAt (fun t : ℝ => ψ (t • v) 0 - ψ 0 0) (fderiv ℝ ψ 0 v 0) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hg).sub_const _
    refine deriv_eq_zero_of_abs_le_sq hg1 hg0 (by simp) ?_
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ψ.source := by
      refine hline.continuousAt.eventually ?_
      show ∀ᶠ y in 𝓝 ((0 : ℝ) • v), y ∈ ψ.source
      rw [zero_smul]
      exact ψ.open_source.mem_nhds h0
    filter_upwards [hmem] with t ht
    refine hcross _ ht ?_
    rcases hv with hv | hv
    · left
      simp [hv]
    · right
      simp [hv]
  have hall : ∀ v : EuclideanSpace ℝ (Fin 2), fderiv ℝ ψ 0 v 1 = 0 := by
    intro v
    have hv : v = EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 (v 1) := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, PiLp.add_apply, haxis _ (Or.inr (by simp)), haxis _ (Or.inl (by simp)),
      add_zero]
  have h1 := hall (fderiv ℝ ψ.symm (ψ 0) (EuclideanSpace.single 1 (1 : ℝ)))
  have h2 : fderiv ℝ ψ 0 (fderiv ℝ ψ.symm (ψ 0) (EuclideanSpace.single 1 (1 : ℝ))) =
      EuclideanSpace.single 1 (1 : ℝ) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      L (EuclideanSpace.single 1 (1 : ℝ))) hDD'
  rw [h2] at h1
  simp at h1

end Tangent

/-! ### Pictures that are not diagrams: triple points, free ends, tangencies -/

section HalfPlaneStrands

/-- The half-plane is a Hausdorff space. -/
theorem t2Space_halfSpace : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- A point of the half-plane is determined by its two coordinates. -/
theorem halfSpace_ext {z w : EuclideanHalfSpace 2} (h0 : z.1 0 = w.1 0) (h1 : z.1 1 = w.1 1) :
    z = w :=
  (Parabolas.eq_pt z w.2 h0 h1).trans (Parabolas.eq_pt w w.2 rfl rfl).symm

/-- Finitely many paths from a point `(a, b)` of the half-plane with prescribed coordinates
`(a + f s, b + w s)`, slowed down so that they stay in a given neighbourhood of the point. -/
theorem exists_paths_halfSpace {a b : ℝ} (ha : 0 ≤ a) {U : Set (EuclideanHalfSpace 2)}
    (hU : U ∈ 𝓝 (Parabolas.pt a b ha)) {ι : Type*} [Finite ι] (f w : ι → ℝ → ℝ)
    (hf : ∀ k, Continuous (f k)) (hw : ∀ k, Continuous (w k)) (hf0 : ∀ k, f k 0 = 0)
    (hw0 : ∀ k, w k 0 = 0) (hpos : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ a + f k s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ γ : ι → ℝ → EuclideanHalfSpace 2,
      (∀ k, ContinuousOn (γ k) (Icc 0 1)) ∧ (∀ k, γ k 0 = Parabolas.pt a b ha) ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, γ k t ∈ U ∧ (γ k t).1 0 = a + f k (ρ * t) ∧
        (γ k t).1 1 = b + w k (ρ * t) := by
  have hcont : ∀ k, Continuous fun s : ℝ =>
      Parabolas.pt |a + f k s| (b + w k s) (abs_nonneg _) := by
    intro k
    have h1 := hf k
    have h2 := hw k
    exact Continuous.subtype_mk (by fun_prop) _
  have hzero : ∀ k, Parabolas.pt |a + f k 0| (b + w k 0) (abs_nonneg _) = Parabolas.pt a b ha := by
    intro k
    refine Parabolas.eq_pt _ ha ?_ ?_
    · rw [Parabolas.pt_coe_zero, hf0 k, add_zero, abs_of_nonneg ha]
    · rw [Parabolas.pt_coe_one, hw0 k, add_zero]
  have h1 : ∀ k, ∀ᶠ s in 𝓝 (0 : ℝ),
      Parabolas.pt |a + f k s| (b + w k s) (abs_nonneg _) ∈ U := by
    intro k
    have h3 : Filter.Tendsto
        (fun s : ℝ => Parabolas.pt |a + f k s| (b + w k s) (abs_nonneg _))
        (𝓝 0) (𝓝 (Parabolas.pt a b ha)) := by
      rw [← hzero k]
      exact (hcont k).continuousAt
    exact h3.eventually hU
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h1)
  have hρ : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  refine ⟨min (ε / 2) 1, hρ, min_le_right _ _,
    fun k t => Parabolas.pt |a + f k (min (ε / 2) 1 * t)| (b + w k (min (ε / 2) 1 * t))
      (abs_nonneg _),
    fun k => ((hcont k).comp (continuous_const.mul continuous_id)).continuousOn,
    fun k => by
      show Parabolas.pt |a + f k (min (ε / 2) 1 * 0)| (b + w k (min (ε / 2) 1 * 0))
        (abs_nonneg _) = _
      simp only [mul_zero]
      exact hzero k, fun k t ht => ⟨?_, ?_, rfl⟩⟩
  · refine h3 ?_ k
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hρ, abs_of_nonneg ht.1]
    calc min (ε / 2) 1 * t ≤ min (ε / 2) 1 * 1 := mul_le_mul_of_nonneg_left ht.2 hρ.le
      _ = min (ε / 2) 1 := mul_one _
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := half_lt_self hε
  · rw [Parabolas.pt_coe_zero]
    exact abs_of_nonneg (hpos k _ ⟨mul_nonneg hρ.le ht.1,
      (mul_le_mul (min_le_right _ _) ht.2 ht.1 zero_le_one).trans (mul_one 1).le⟩)

/-- Three lines through one point are no part of a link diagram: no diagram coincides near the
point `(2, 0)` with the union of the lines `x₁ = 0`, `x₀ = 2` and `x₁ = x₀ - 2`. -/
theorem carrier_inter_ne_three_lines {B : Set (EuclideanHalfSpace 2)} (D : SurfaceDiagram B)
    {U : Set (EuclideanHalfSpace 2)} (hU : U ∈ 𝓝 (Parabolas.pt 2 0 zero_le_two)) :
    D.carrier ∩ U ≠ {z | z.1 1 = 0 ∨ z.1 0 = 2 ∨ z.1 1 = z.1 0 - 2} ∩ U := by
  intro h
  have hmem : ∀ z ∈ U, (z ∈ D.carrier ↔ z.1 1 = 0 ∨ z.1 0 = 2 ∨ z.1 1 = z.1 0 - 2) :=
    fun z hz => mem_iff_of_inter_eq h hz
  set u : Fin 5 → ℝ := ![1, -1, 0, 0, 1] with hu
  set v : Fin 5 → ℝ := ![0, 0, 1, -1, 1] with hv
  obtain ⟨ρ, hρ, -, γ, hγc, hγ0, hγ⟩ := exists_paths_halfSpace zero_le_two hU
    (fun k s => u k * s) (fun k s => v k * s) (fun k => by fun_prop) (fun k => by fun_prop)
    (fun k => mul_zero _) (fun k => mul_zero _) (fun k s hs => by
      have h1 : -1 ≤ u k := by fin_cases k <;> simp [hu]
      nlinarith [hs.1, hs.2])
  have hc : Parabolas.pt 2 0 zero_le_two ∈ D.carrier :=
    (hmem _ (mem_of_mem_nhds hU)).2 (Or.inl rfl)
  obtain ⟨i, j, hij, s, hs, t, ht, hst⟩ := exists_eq_of_five_strands D hc γ hγc hγ0
    (fun k t ht => by
      obtain ⟨hU', h0, h1⟩ := hγ k t ⟨ht.1.le, ht.2⟩
      have hρt : 0 < ρ * t := mul_pos hρ ht.1
      refine ⟨(hmem _ hU').2 ?_, fun heq => ?_⟩
      · rw [h0, h1]
        fin_cases k <;> simp [hu, hv]
      · rw [heq, Parabolas.pt_coe_zero] at h0
        rw [heq, Parabolas.pt_coe_one] at h1
        generalize ρ * t = w at h0 h1 hρt
        fin_cases k <;> simp [hu, hv] at h0 h1 <;> linarith)
  obtain ⟨-, hs0, hs1⟩ := hγ i s ⟨hs.1.le, hs.2⟩
  obtain ⟨-, ht0, ht1⟩ := hγ j t ⟨ht.1.le, ht.2⟩
  have hρs : 0 < ρ * s := mul_pos hρ hs.1
  have hρt : 0 < ρ * t := mul_pos hρ ht.1
  rw [hst, ht0] at hs0
  rw [hst, ht1] at hs1
  generalize ρ * s = ws at hs0 hs1 hρs
  generalize ρ * t = wt at hs0 hs1 hρt
  fin_cases i <;> fin_cases j <;> simp [hu, hv] at hs0 hs1 hij <;> linarith

/-- An arc that stops inside the surface is no part of a link diagram: no diagram coincides near
the interior point `(2, 0)` with the ray `x₁ = 0`, `2 ≤ x₀`. -/
theorem carrier_inter_ne_ray {B : Set (EuclideanHalfSpace 2)} (D : SurfaceDiagram B)
    {U : Set (EuclideanHalfSpace 2)} (hU : U ∈ 𝓝 (Parabolas.pt 2 0 zero_le_two)) :
    D.carrier ∩ U ≠ {z | z.1 1 = 0 ∧ 2 ≤ z.1 0} ∩ U := by
  intro h
  have := t2Space_halfSpace
  have hmem : ∀ z ∈ U, (z ∈ D.carrier ↔ z.1 1 = 0 ∧ 2 ≤ z.1 0) :=
    fun z hz => mem_iff_of_inter_eq h hz
  obtain ⟨ρ, hρ, -, γ, hγc, hγ0, hγ⟩ := exists_paths_halfSpace zero_le_two hU
    (fun (_ : Fin 1) s => s) (fun _ _ => 0) (fun k => continuous_id) (fun k => continuous_const)
    (fun k => rfl) (fun k => rfl) (fun k s hs => by linarith [hs.1])
  have hc : Parabolas.pt 2 0 zero_le_two ∈ D.carrier :=
    (hmem _ (mem_of_mem_nhds hU)).2 ⟨rfl, le_rfl⟩
  have hcover : ∀ᶠ q in 𝓝 (Parabolas.pt 2 0 zero_le_two), q ∈ D.carrier →
      q = Parabolas.pt 2 0 zero_le_two ∨ ∃ i, ∃ t ∈ Ioc (0 : ℝ) 1, γ i t = q := by
    have hcont : Continuous fun q : EuclideanHalfSpace 2 => q.1 0 := by fun_prop
    have hlt : ∀ᶠ q in 𝓝 (Parabolas.pt 2 0 zero_le_two), q.1 0 < 2 + ρ :=
      hcont.continuousAt.eventually (gt_mem_nhds (by
        show (Parabolas.pt 2 0 zero_le_two).1 0 < 2 + ρ
        rw [Parabolas.pt_coe_zero]
        linarith))
    filter_upwards [hU, hlt] with q hqU hq hqK
    obtain ⟨hq1, hq0⟩ := (hmem q hqU).1 hqK
    rcases hq0.eq_or_lt with h2 | h2
    · exact Or.inl (Parabolas.eq_pt q zero_le_two h2.symm hq1)
    · have ht : (q.1 0 - 2) / ρ ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) hρ, (div_le_one hρ).2 (by linarith)⟩
      obtain ⟨-, h0, h1⟩ := hγ 0 _ ⟨ht.1.le, ht.2⟩
      refine Or.inr ⟨0, _, ht, halfSpace_ext ?_ ?_⟩
      · rw [h0]
        field_simp
        ring
      · rw [h1, add_zero, hq1]
  have hres := strands_eq D hc γ hγc hγ0
    (fun k t ht => by
      obtain ⟨hU', h0, h1⟩ := hγ k t ⟨ht.1.le, ht.2⟩
      have hρt : 0 < ρ * t := mul_pos hρ ht.1
      refine ⟨(hmem _ hU').2 ⟨by rw [h1, add_zero], by rw [h0]; linarith⟩, fun heq => ?_⟩
      rw [heq, Parabolas.pt_coe_zero] at h0
      linarith)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hcover
  rcases hres with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by norm_num)
  · exact absurd h1 (by norm_num)
  · have h2 := (isBoundaryPoint_halfSpace_iff _).1 (isBoundaryPoint_of_isEndAt h1)
    rw [Parabolas.pt_coe_zero] at h2
    exact two_ne_zero h2

/-- A curve that touches the boundary and goes on is no part of a link diagram: no diagram
coincides near the boundary point `(0, 0)` with the parabola `x₀ = x₁²`. -/
theorem carrier_inter_ne_tangent_boundary {B : Set (EuclideanHalfSpace 2)} (D : SurfaceDiagram B)
    {U : Set (EuclideanHalfSpace 2)} (hU : U ∈ 𝓝 (Parabolas.pt 0 0 le_rfl)) :
    D.carrier ∩ U ≠ {z | z.1 0 = z.1 1 ^ 2} ∩ U := by
  intro h
  have hmem : ∀ z ∈ U, (z ∈ D.carrier ↔ z.1 0 = z.1 1 ^ 2) :=
    fun z hz => mem_iff_of_inter_eq h hz
  set ε : Fin 2 → ℝ := ![1, -1] with hε
  have hε2 : ∀ k, ε k ^ 2 = 1 := by
    intro k
    fin_cases k <;> simp [hε]
  obtain ⟨ρ, hρ, -, γ, hγc, hγ0, hγ⟩ := exists_paths_halfSpace le_rfl hU
    (fun (_ : Fin 2) s => s ^ 2) (fun k s => ε k * s) (fun k => by fun_prop)
    (fun k => by fun_prop) (fun k => by norm_num) (fun k => mul_zero _)
    (fun k s hs => by positivity)
  have hc : Parabolas.pt 0 0 le_rfl ∈ D.carrier :=
    (hmem _ (mem_of_mem_nhds hU)).2 (by
      rw [Parabolas.pt_coe_zero, Parabolas.pt_coe_one]
      norm_num)
  obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_two_strands D hc
    ((isBoundaryPoint_halfSpace_iff _).2 (Parabolas.pt_coe_zero 0 0 le_rfl)) γ hγc hγ0
    (fun k t ht => by
      obtain ⟨hU', h0, h1⟩ := hγ k t ⟨ht.1.le, ht.2⟩
      have hρt : 0 < ρ * t := mul_pos hρ ht.1
      refine ⟨(hmem _ hU').2 ?_, fun heq => ?_⟩
      · rw [h0, h1, zero_add, zero_add, mul_pow (ε k), hε2 k, one_mul]
      · rw [heq, Parabolas.pt_coe_zero, zero_add] at h0
        exact (pow_pos hρt 2).ne h0)
  obtain ⟨-, -, hs1⟩ := hγ 0 s ⟨hs.1.le, hs.2⟩
  obtain ⟨-, -, ht1⟩ := hγ 1 t ⟨ht.1.le, ht.2⟩
  have hρs : 0 < ρ * s := mul_pos hρ hs.1
  have hρt : 0 < ρ * t := mul_pos hρ ht.1
  rw [hst, ht1] at hs1
  simp [hε] at hs1
  linarith

/-- Two curves that touch are no part of a link diagram: no diagram coincides near the point
`(2, 0)` with the union of the line `x₁ = 0` and the parabola `x₁ = (x₀ - 2)²`, which is tangent
to the line there.  The double points of a diagram are transverse. -/
theorem carrier_inter_ne_tangent_curves {B : Set (EuclideanHalfSpace 2)} (D : SurfaceDiagram B)
    {U : Set (EuclideanHalfSpace 2)} (hU : U ∈ 𝓝 (Parabolas.pt 2 0 zero_le_two)) :
    D.carrier ∩ U ≠ {z | z.1 1 = 0 ∨ z.1 1 = (z.1 0 - 2) ^ 2} ∩ U := by
  intro h
  have hmem : ∀ z ∈ U, (z ∈ D.carrier ↔ z.1 1 = 0 ∨ z.1 1 = (z.1 0 - 2) ^ 2) :=
    fun z hz => mem_iff_of_inter_eq h hz
  have hc : Parabolas.pt 2 0 zero_le_two ∈ D.carrier :=
    (hmem _ (mem_of_mem_nhds hU)).2 (Or.inl rfl)
  have hint : ¬ (𝓡∂ 2).IsBoundaryPoint (Parabolas.pt 2 0 zero_le_two) := fun hb =>
    two_ne_zero ((isBoundaryPoint_halfSpace_iff _).1 hb)
  rcases D.local_model _ hc with harc | hcr | hend
  · -- an arc has two strands, the two touching curves have more
    set u : Fin 3 → ℝ := ![1, -1, 1] with hu
    set q : Fin 3 → ℝ := ![0, 0, 1] with hq
    obtain ⟨ρ, hρ, -, γ, hγc, hγ0, hγ⟩ := exists_paths_halfSpace zero_le_two hU
      (fun k s => u k * s) (fun k s => q k * s ^ 2) (fun k => by fun_prop) (fun k => by fun_prop)
      (fun k => mul_zero _) (fun k => by norm_num) (fun k s hs => by
        have h1 : -1 ≤ u k := by fin_cases k <;> simp [hu]
        nlinarith [hs.1, hs.2])
    obtain ⟨i, j, hij, s, hs, t, ht, hst⟩ := exists_eq_of_local_model (n := 2) (by norm_num)
      (Or.inl ⟨rfl, harc⟩) γ hγc hγ0
      (fun k t ht => by
        obtain ⟨hU', h0, h1⟩ := hγ k t ⟨ht.1.le, ht.2⟩
        have hρt : 0 < ρ * t := mul_pos hρ ht.1
        refine ⟨(hmem _ hU').2 ?_, fun heq => ?_⟩
        · rw [h0, h1]
          fin_cases k <;> simp [hu, hq]
        · rw [heq, Parabolas.pt_coe_zero] at h0
          generalize ρ * t = w at h0 hρt
          fin_cases k <;> simp [hu] at h0 <;> linarith)
    obtain ⟨-, hs0, hs1⟩ := hγ i s ⟨hs.1.le, hs.2⟩
    obtain ⟨-, ht0, ht1⟩ := hγ j t ⟨ht.1.le, ht.2⟩
    have hρs : 0 < ρ * s := mul_pos hρ hs.1
    have hρt : 0 < ρ * t := mul_pos hρ ht.1
    rw [hst, ht0] at hs0
    rw [hst, ht1] at hs1
    generalize ρ * s = ws at hs0 hs1 hρs
    generalize ρ * t = wt at hs0 hs1 hρt
    fin_cases i <;> fin_cases j <;> simp [hu, hq] at hs0 hs1 hij <;>
      first | linarith | nlinarith [pow_pos hρs 2, pow_pos hρt 2]
  · -- a crossing is transverse
    obtain ⟨e, he, hp, hp0, hK, -⟩ := isCrossingAt_iff.1 hcr
    have hpV : Parabolas.pt 2 0 zero_le_two ∈ interior U := mem_interior_iff_mem_nhds.2 hU
    have he' := he.restrOpen (interior U) isOpen_interior
    have hι := isSmoothChart_halfPlaneChart
      (OpenPartialHomeomorph.ofSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
        isOpen_setOf_zero_lt_apply_zero) (fun x hx => hx) contDiffOn_id contDiffOn_id
    set e₁ := e.restrOpen (interior U) isOpen_interior with he₁
    set ι := halfPlaneChart (OpenPartialHomeomorph.ofSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
        isOpen_setOf_zero_lt_apply_zero) (fun x hx => hx) with hιdef
    have hsrc : ∀ z, z ∈ e₁.source ↔ z ∈ e.source ∧ z ∈ interior U := fun z => by
      rw [he₁, OpenPartialHomeomorph.restrOpen_source]
      rfl
    have hp₁ : Parabolas.pt 2 0 zero_le_two ∈ e₁.source := (hsrc _).2 ⟨hp, hpV⟩
    have hp₁0 : e₁ (Parabolas.pt 2 0 zero_le_two) = 0 := hp0
    have hsymm : (e₁.symm ≫ₕ ι).symm = ι.symm ≫ₕ e₁ := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    have hsymm0 : e₁.symm 0 = Parabolas.pt 2 0 zero_le_two := by rw [← hp₁0, e₁.left_inv hp₁]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (e₁.symm ≫ₕ ι).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨?_, ?_⟩
      · rw [← hp₁0]
        exact e₁.map_source hp₁
      · rw [mem_preimage, hsymm0]
        show (0 : ℝ) < (Parabolas.pt 2 0 zero_le_two).1 0
        rw [Parabolas.pt_coe_zero]
        exact two_pos
    have hval : ∀ x, (e₁.symm ≫ₕ ι) x = (e₁.symm x).1 := fun x => rfl
    refine not_forall_cross_abs_le_sq (e₁.symm ≫ₕ ι) (he'.contDiffOn_symm_trans hι) ?_ h0 ?_
    · have := hι.contDiffOn_symm_trans he'
      rw [← hsymm] at this
      exact this
    · intro x hx hx'
      rw [OpenPartialHomeomorph.trans_source] at hx
      have hxs : e₁.symm x ∈ e₁.source := e₁.map_target hx.1
      obtain ⟨hxe, hxU⟩ := (hsrc _).1 hxs
      have hxe' : e (e₁.symm x) = x := e₁.right_inv hx.1
      have hxK : e₁.symm x ∈ D.carrier := (hK _ hxe).2 (by rw [hxe']; exact hx')
      have hT := (hmem _ (interior_subset hxU)).1 hxK
      rw [hval, hval, hsymm0, Parabolas.pt_coe_zero, Parabolas.pt_coe_one, sub_zero]
      rcases hT with hT | hT
      · rw [hT, abs_zero]
        exact sq_nonneg _
      · rw [hT, abs_of_nonneg (sq_nonneg _)]
  · exact hint (isBoundaryPoint_of_isEndAt hend)

/-- A curve that touches a line and passes through it does not cross it: near the point `(2, 0)`
of the half-plane the union of the line `x₁ = 0` and the cubic `x₁ = (x₀ - 2)³`, which is tangent
to the line there and changes sides, is no crossing, whatever the mark.  The double points of a
diagram are transverse: smooth local coordinates have a smooth inverse, so they cannot straighten
two curves with a common tangent to the two coordinate axes. -/
theorem not_isCrossingAt_tangent {p : EuclideanHalfSpace 2} (hp0 : p.1 0 = 2) (hp1 : p.1 1 = 0)
    (m : Filter.Germ (𝓝 p) Prop) :
    ¬ IsCrossingAt {z : EuclideanHalfSpace 2 | z.1 1 = 0 ∨ z.1 1 = (z.1 0 - 2) ^ 3} p m := by
  intro hcr
  obtain ⟨e, he, hp, hpe, hK, -⟩ := isCrossingAt_iff.1 hcr
  have hVo : IsOpen {z : EuclideanHalfSpace 2 | |z.1 0 - 2| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hpV : p ∈ {z : EuclideanHalfSpace 2 | |z.1 0 - 2| < 1} := by
    rw [mem_ofPred_eq, hp0, sub_self, abs_zero]
    exact one_pos
  have he' := he.restrOpen _ hVo
  have hι := isSmoothChart_halfPlaneChart
    (OpenPartialHomeomorph.ofSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
      isOpen_setOf_zero_lt_apply_zero) (fun x hx => hx) contDiffOn_id contDiffOn_id
  set e₁ := e.restrOpen _ hVo with he₁
  set ι := halfPlaneChart (OpenPartialHomeomorph.ofSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
      isOpen_setOf_zero_lt_apply_zero) (fun x hx => hx) with hιdef
  have hsrc : ∀ z, z ∈ e₁.source ↔ z ∈ e.source ∧ |z.1 0 - 2| < 1 := fun z => by
    rw [he₁, OpenPartialHomeomorph.restrOpen_source]
    rfl
  have hp₁ : p ∈ e₁.source := (hsrc _).2 ⟨hp, hpV⟩
  have hp₁0 : e₁ p = 0 := hpe
  have hsymm : (e₁.symm ≫ₕ ι).symm = ι.symm ≫ₕ e₁ := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hsymm0 : e₁.symm 0 = p := by rw [← hp₁0, e₁.left_inv hp₁]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (e₁.symm ≫ₕ ι).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [← hp₁0]
      exact e₁.map_source hp₁
    · rw [mem_preimage, hsymm0]
      show (0 : ℝ) < p.1 0
      rw [hp0]
      exact two_pos
  have hval : ∀ x, (e₁.symm ≫ₕ ι) x = (e₁.symm x).1 := fun x => rfl
  refine not_forall_cross_abs_le_sq (e₁.symm ≫ₕ ι) (he'.contDiffOn_symm_trans hι) ?_ h0 ?_
  · have := hι.contDiffOn_symm_trans he'
    rw [← hsymm] at this
    exact this
  · intro x hx hx'
    rw [OpenPartialHomeomorph.trans_source] at hx
    have hxs : e₁.symm x ∈ e₁.source := e₁.map_target hx.1
    obtain ⟨hxe, hxV⟩ := (hsrc _).1 hxs
    have hxe' : e (e₁.symm x) = x := e₁.right_inv hx.1
    have hT : (e₁.symm x).1 1 = 0 ∨ (e₁.symm x).1 1 = ((e₁.symm x).1 0 - 2) ^ 3 :=
      (hK _ hxe).2 (by rw [hxe']; exact hx')
    rw [hval, hval, hsymm0, hp0, hp1, sub_zero]
    rcases hT with hT | hT
    · rw [hT, abs_zero]
      exact sq_nonneg _
    · rw [hT, abs_pow]
      have h1 : |(e₁.symm x).1 0 - 2| ^ 3 ≤ |(e₁.symm x).1 0 - 2| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) hxV.le (by norm_num)
      rwa [sq_abs] at h1

end HalfPlaneStrands

/-! ### A surface with two boundary components, one of them without marked point -/

section Smoothness

/-- The function `t ↦ t|t|` has derivative `2|t|` at every point. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · exact ((hasDerivAt_id t).mul (hasDerivAt_abs_neg h)).congr_deriv (by
      simp [abs_of_neg h]; ring)
  · subst h
    rw [hasDerivAt_iff_tendsto_slope, abs_zero, mul_zero]
    refine Filter.Tendsto.congr' ?_ ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [slope_def_field]
    field_simp
    simp
  · exact ((hasDerivAt_id t).mul (hasDerivAt_abs_pos h)).congr_deriv (by
      simp [abs_of_pos h]; ring)

/-- The function `t ↦ t ^ (n + 1) |t|` has derivative `(n + 2) t ^ n |t|` at every point. -/
theorem hasDerivAt_pow_mul_abs (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ (n + 1) * |s|) ((n + 2) * (t ^ n * |t|)) t := by
  have h : (fun s : ℝ => s ^ (n + 1) * |s|) = fun s => s ^ n * (s * |s|) := by
    ext s
    ring
  rw [h]
  refine ((hasDerivAt_pow n t).mul (hasDerivAt_mul_abs t)).congr_deriv ?_
  rcases n with _ | n
  · simp
  · push_cast
    ring

/-- The function `t ↦ t ^ (n + 1) |t|` is not `n + 2` times continuously differentiable. -/
theorem not_contDiffAt_pow_mul_abs (n : ℕ) :
    ¬ ContDiffAt ℝ (n + 2 : ℕ) (fun t : ℝ => t ^ (n + 1) * |t|) 0 := by
  have hd : ∀ n : ℕ, ContDiffAt ℝ (n + 2 : ℕ) (fun t : ℝ => t ^ (n + 1) * |t|) 0 →
      ContDiffAt ℝ (n + 1 : ℕ) (fun t : ℝ => t ^ n * |t|) 0 := fun n h => by
    have h1 : ContDiffAt ℝ (n + 1 : ℕ) (deriv fun t : ℝ => t ^ (n + 1) * |t|) 0 :=
      (h.fderiv_right (m := (n + 1 : ℕ)) (by norm_cast)).clm_apply contDiffAt_const
    rw [funext fun t => (hasDerivAt_pow_mul_abs n t).deriv] at h1
    have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
    refine (contDiffAt_const (c := (n + 2 : ℝ)⁻¹)).mul h1 |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    field_simp
  induction n with
  | zero =>
    intro h
    have := (hd 0 h).differentiableAt (by simp)
    simp only [pow_zero, one_mul] at this
    exact not_differentiableAt_abs_zero this
  | succ n ih => exact fun h => ih (hd (n + 1) h)

/-- A change of parameter that is `n + 2` times continuously differentiable, with non-zero
derivative at `0`, does not make `t ↦ t ^ (n + 1) |t|` so often differentiable. -/
theorem not_contDiffAt_pow_mul_abs_comp (n : ℕ) {a : ℝ → ℝ} (ha : ContDiffAt ℝ (n + 2 : ℕ) a 0)
    (ha0 : a 0 = 0) (ha' : deriv a 0 ≠ 0) :
    ¬ ContDiffAt ℝ (n + 2 : ℕ) (fun t => a t ^ (n + 1) * |a t|) 0 := by
  intro hb
  have hn : ((n + 2 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hs := (ha.hasStrictDerivAt hn).hasStrictFDerivAt_equiv ha'
  have hr := ha.to_localInverse hs.hasFDerivAt hn
  have hr0 : ha.localInverse hs.hasFDerivAt hn (a 0) = 0 := ha.localInverse_apply_image _ hn
  rw [ha0] at hr hr0
  have hev := hs.eventually_right_inverse
  rw [ha0] at hev
  refine not_contDiffAt_pow_mul_abs n ((ContDiffAt.comp (g := fun t => a t ^ (n + 1) * |a t|)
    (0 : ℝ) (by rwa [hr0]) hr).congr_of_eventuallyEq (hev.mono fun t ht => ?_))
  show t ^ (n + 1) * |t| = a (hs.localInverse _ _ _ t) ^ (n + 1) * |a (hs.localInverse _ _ _ t)|
  rw [ht]

/-- A curve which is only finitely often continuously differentiable is no arc of a diagram: near
the point `(2, 0)` of the half-plane the graph `x₀ = 2 + x₁ ^ (n + 1) |x₁|` is no smooth arc. -/
theorem not_isArcAt_finite_class (n : ℕ) {p : EuclideanHalfSpace 2} (hp0 : p.1 0 = 2)
    (hp1 : p.1 1 = 0) :
    ¬ IsArcAt {z : EuclideanHalfSpace 2 | z.1 0 = 2 + z.1 1 ^ (n + 1) * |z.1 1|} p := by
  intro harc
  obtain ⟨e, he, hp, hpe, hK⟩ := isArcAt_iff.1 harc
  have hVo : IsOpen {z : EuclideanHalfSpace 2 | 0 < z.1 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have he' := he.restrOpen _ hVo
  have hι := isSmoothChart_halfPlaneChart
    (OpenPartialHomeomorph.ofSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
      isOpen_setOf_zero_lt_apply_zero) (fun x hx => hx) contDiffOn_id contDiffOn_id
  set e₁ := e.restrOpen _ hVo with he₁
  set ι := halfPlaneChart (OpenPartialHomeomorph.ofSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
      isOpen_setOf_zero_lt_apply_zero) (fun x hx => hx) with hιdef
  set f := e₁.symm ≫ₕ ι with hf
  have hsymm : f.symm = ι.symm ≫ₕ e₁ := by
    rw [hf, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hcd : ContDiffOn ℝ ∞ f f.source := he'.contDiffOn_symm_trans hι
  have hcd' : ContDiffOn ℝ ∞ f.symm f.target := by
    have := hι.contDiffOn_symm_trans he'
    rw [← hsymm] at this
    exact this
  have hp₁ : p ∈ e₁.source := by
    rw [he₁, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hp, by rw [mem_ofPred_eq, hp0]; exact two_pos⟩
  have hp₁0 : e₁ p = 0 := hpe
  have hsymm0 : e₁.symm 0 = p := by rw [← hp₁0, e₁.left_inv hp₁]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ f.source := by
    rw [hf, OpenPartialHomeomorph.trans_source]
    refine ⟨hp₁0 ▸ e₁.map_source hp₁, ?_⟩
    rw [mem_preimage, hsymm0]
    show (0 : ℝ) < p.1 0
    rw [hp0]
    exact two_pos
  have hval : ∀ x, f x = (e₁.symm x).1 := fun x => rfl
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with hv
  set a : ℝ → ℝ := fun t => f (t • v) 1 with ha
  set b : ℝ → ℝ := fun t => f (t • v) 0 - 2 with hb
  have hline : ContDiff ℝ ∞ fun t : ℝ => t • v := by fun_prop
  have hf0 : ContDiffAt ℝ ∞ f ((fun t : ℝ => t • v) 0) := by
    simpa using hcd.contDiffAt (f.open_source.mem_nhds h0)
  have hfv : ContDiffAt ℝ (n + 2 : ℕ) (fun t : ℝ => f (t • v)) 0 :=
    (hf0.comp (0 : ℝ) hline.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  have hac : ContDiffAt ℝ (n + 2 : ℕ) a 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp 0 hfv
  have hbc : ContDiffAt ℝ (n + 2 : ℕ) b 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp 0 hfv).sub
      contDiffAt_const
  have hev : b =ᶠ[𝓝 0] fun t => a t ^ (n + 1) * |a t| := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ f.source :=
      (hline.continuous.tendsto' 0 0 (by simp)).eventually (f.open_source.mem_nhds h0)
    filter_upwards [hmem] with t ht
    rw [hf, OpenPartialHomeomorph.trans_source] at ht
    have hs : e₁.symm (t • v) ∈ e₁.source := e₁.map_target ht.1
    rw [he₁, OpenPartialHomeomorph.restrOpen_source] at hs
    have hT : (e₁.symm (t • v)).1 0 =
        2 + (e₁.symm (t • v)).1 1 ^ (n + 1) * |(e₁.symm (t • v)).1 1| :=
      (hK _ hs.1).2 (by
        have hr : e (e₁.symm (t • v)) = t • v := e₁.right_inv ht.1
        rw [hr]
        simp [hv])
    simp only [hb, ha, hval, hT]
    ring
  have ha0 : a 0 = 0 := by simp [ha, hval, hsymm0, hp1]
  refine not_contDiffAt_pow_mul_abs_comp n hac ha0 ?_ (hbc.congr_of_eventuallyEq hev.symm)
  intro hza
  have hda := (hac.differentiableAt (by simp)).hasDerivAt
  rw [hza] at hda
  have hdb : HasDerivAt b 0 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    show HasDerivAt (fun t => a t ^ (n + 1) * |a t|) 0 0
    exact ((hasDerivAt_pow_mul_abs n (a 0)).comp (0 : ℝ) hda).congr_deriv (mul_zero _)
  have hfd := (hfv.differentiableAt (by simp)).hasDerivAt
  have hD : deriv (fun t : ℝ => f (t • v)) 0 = 0 := by
    ext i
    fin_cases i
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hfd).sub_const 2).unique hdb
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hfd).unique hda
  rw [hD] at hfd
  have hg := ((hcd'.contDiffAt (f.open_target.mem_nhds
    (f.map_source (by simpa using h0)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hfd
  have hid : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hgid : (f.symm ∘ fun t : ℝ => f (t • v)) =ᶠ[𝓝 0] fun t => t • v := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ f.source :=
      (hline.continuous.tendsto' 0 0 (by simp)).eventually (f.open_source.mem_nhds h0)
    filter_upwards [hmem] with t ht using f.left_inv ht
  have := (hid.congr_of_eventuallyEq hgid).unique hg
  rw [map_zero] at this
  simpa [hv] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) this

/-- A curve which is only once continuously differentiable is no arc of a diagram: near the point
`(2, 0)` of the half-plane the graph `x₀ = 2 + x₁ |x₁|` is no smooth arc. -/
theorem not_isArcAt_not_smooth {p : EuclideanHalfSpace 2} (hp0 : p.1 0 = 2) (hp1 : p.1 1 = 0) :
    ¬ IsArcAt {z : EuclideanHalfSpace 2 | z.1 0 = 2 + z.1 1 * |z.1 1|} p := by
  simpa using not_isArcAt_finite_class 0 hp0 hp1

end Smoothness

section SplitBoundary

/-- The surface of this section is the half-plane without its boundary point `(0, 3)`. -/
theorem mem_splitSurface_iff {z : EuclideanHalfSpace 2} :
    z ∈ SplitBoundary.surface ↔ ¬ (z.1 0 = 0 ∧ z.1 1 = 3) := by
  rw [SplitBoundary.mem_surface_iff, not_iff_not]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    exact Parabolas.eq_pt z le_rfl h0 h1

/-- Its only marked point is the boundary point `(0, 5)`. -/
theorem mem_splitMarked_iff {x : SplitBoundary.surface} :
    x ∈ SplitBoundary.marked ↔ x.1.1 0 = 0 ∧ x.1.1 1 = 5 := by
  rw [SplitBoundary.mem_marked_iff]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    exact Subtype.ext (Parabolas.eq_pt x.1 le_rfl h0 h1)

/-- Its boundary is the line `x₀ = 0` without the point `(0, 3)`. -/
theorem isBoundaryPoint_split_iff (p : SplitBoundary.surface) :
    (𝓡∂ 2).IsBoundaryPoint p ↔ p.1.1 0 = 0 :=
  SplitBoundary.isBoundaryPoint_iff p

/-- Its boundary has two components, the half-lines below and above the removed point: two
boundary points lie in one boundary component exactly when they are on the same side of it. -/
theorem mem_connectedComponentIn_boundary_split_iff {p q : SplitBoundary.surface}
    (hp : (𝓡∂ 2).IsBoundaryPoint p) (hq : (𝓡∂ 2).IsBoundaryPoint q) :
    q ∈ connectedComponentIn ((𝓡∂ 2).boundary SplitBoundary.surface) p ↔
      (p.1.1 1 < 3 ↔ q.1.1 1 < 3) :=
  SplitBoundary.mem_connectedComponentIn_boundary_iff hp hq

/-- An arc with both ends on the marked boundary component is a link diagram: the curve of the
high arc is the parabola arc `x₀ = 1 - (x₁ - 10)²`. -/
theorem splitHighArc_carrier :
    SplitBoundary.highArc.carrier =
      {x : SplitBoundary.surface | x.1.1 0 = 1 - (x.1.1 1 - 10) ^ 2} :=
  rfl

/-- The high arc ends exactly at the boundary points `(0, 9)` and `(0, 11)`, above the removed
point like the marked point. -/
theorem splitHighArc_isEndAt_iff {p : SplitBoundary.surface} :
    IsEndAt SplitBoundary.highArc.carrier p ↔ p.1.1 0 = 0 ∧ (p.1.1 1 = 9 ∨ p.1.1 1 = 11) := by
  constructor
  · intro h
    have h0 := (SplitBoundary.isBoundaryPoint_iff p).1 (isBoundaryPoint_of_isEndAt h)
    refine ⟨h0, ?_⟩
    have hp : p.1.1 0 = 1 - (p.1.1 1 - 10) ^ 2 := h.mem
    have h1 : (p.1.1 1 - 9) * (p.1.1 1 - 11) = 0 := by nlinarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨h0, h1 | h1⟩
    · have hp : p.1 = Parabolas.pt 0 (10 + -1) le_rfl :=
        Parabolas.eq_pt p.1 le_rfl h0 (by rw [h1]; norm_num)
      refine isEndAt_preimage_val ?_
      rw [hp]
      exact Parabolas.isEndAt_arc 10 (-1) (by norm_num)
    · have hp : p.1 = Parabolas.pt 0 (10 + 1) le_rfl :=
        Parabolas.eq_pt p.1 le_rfl h0 (by rw [h1]; norm_num)
      refine isEndAt_preimage_val ?_
      rw [hp]
      exact Parabolas.isEndAt_arc 10 1 (by norm_num)

/-- No link diagram reaches the boundary component without marked point: a link diagram on the
half-plane without `(0, 3)`, marked at `(0, 5)`, meets the boundary above the removed point
only. -/
theorem three_lt_of_mem_carrier_split (D : SurfaceDiagram SplitBoundary.marked)
    {p : SplitBoundary.surface} (hp : p ∈ D.carrier) (hb : (𝓡∂ 2).IsBoundaryPoint p) :
    3 < p.1.1 1 :=
  SplitBoundary.three_lt_of_mem_carrier D hp hb

/-- An arc that ends on the boundary component without marked point is not a link diagram: the
parabola arc `x₀ = 1 - x₁²`, with its ends `(0, -1)` and `(0, 1)` below the removed point, is
not a link diagram on the half-plane without `(0, 3)` marked at `(0, 5)`, although it is one on
the whole half-plane with the same marked point. -/
theorem carrier_ne_lowArc_split (D : SurfaceDiagram SplitBoundary.marked) :
    D.carrier ≠ {x : SplitBoundary.surface | x.1.1 0 = 1 - (x.1.1 1 - 0) ^ 2} := by
  intro h
  have hz : Parabolas.pt 0 1 le_rfl ∈ SplitBoundary.surface :=
    mem_splitSurface_iff.2 fun h' => by
      have h1 : (1 : ℝ) = 3 := h'.2
      norm_num at h1
  have hmem : (⟨Parabolas.pt 0 1 le_rfl, hz⟩ : SplitBoundary.surface) ∈ D.carrier := by
    rw [h]
    show (0 : ℝ) = 1 - (1 - 0) ^ 2
    norm_num
  have h3 := SplitBoundary.three_lt_of_mem_carrier D hmem
    ((SplitBoundary.isBoundaryPoint_iff _).2 rfl)
  have h4 : (3 : ℝ) < 1 := h3
  norm_num at h4

end SplitBoundary

/-! ### Isotopy -/

section Isotopy

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- Isotopy of link diagrams is an equivalence relation. -/
theorem isotopic_equivalence [IsManifold (𝓡∂ 2) ∞ F] : Equivalence (IsotopicB (B := B)) :=
  SurfaceDiagram.isotopic_equivalence

/-- Isotopic link diagrams are carried to one another by a homeomorphism of the surface that
fixes the marked points. -/
theorem exists_homeomorph_of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    ∃ φ : F ≃ₜ F, φ '' D.carrier = D'.carrier ∧ φ '' D.crossings = D'.crossings ∧
      ∀ b ∈ B, φ b = b := by
  obtain ⟨Φ, h1, -, hB, him⟩ := h
  have him' : IsImage (timeMap Φ.toHomeomorph h1 1) D D' := him
  refine ⟨timeMap Φ.toHomeomorph h1 1, him'.1, (him'.crossings_eq _).symm, fun b hb => ?_⟩
  exact congrArg Prod.snd (hB 1 b hb)

/-- Isotopic link diagrams have the same number of crossings. -/
theorem ncard_crossings_of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    D.crossings.ncard = D'.crossings.ncard := by
  obtain ⟨φ, -, hφ, -⟩ := exists_homeomorph_of_isotopic h
  rw [← hφ, Set.ncard_image_of_injective _ φ.injective]

/-- Two link diagrams have the same isotopy class exactly when they are isotopic. -/
theorem diagramClass_mk_eq_iff [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} :
    (Quot.mk _ D : DiagramClass B) = Quot.mk _ D' ↔ D.IsotopicB D' :=
  quot_mk_eq_iff

end Isotopy

section HalfPlaneIsotopy

/-- Sliding the half-plane along its boundary is an isotopy between two round circles. -/
theorem isotopic_circleDiagram (a a' : ℝ) :
    (Circle.circleDiagram ∅ a).IsotopicB (Circle.circleDiagram ∅ a') :=
  Circle.isotopic_circleDiagram a a'

/-- A circle is not isotopic to the empty diagram. -/
theorem not_isotopic_circleDiagram_emptyDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    ¬ (Circle.circleDiagram B a).IsotopicB (Circle.emptyDiagram B) :=
  Circle.not_isotopic_circleDiagram_emptyDiagram B a

/-- Two disjoint circles are not isotopic to one circle. -/
theorem not_isotopic_twoCircles_circleDiagram (B : Set (EuclideanHalfSpace 2)) (a : ℝ) :
    ¬ (Circle.twoCircles B).IsotopicB (Circle.circleDiagram B a) :=
  Circle.not_isotopic_twoCircles_circleDiagram B a

/-- The two crossing arcs are not isotopic to one arc: the numbers of crossings differ. -/
theorem not_isotopic_twoArcs_oneArc : ¬ Parabolas.twoArcs.IsotopicB Parabolas.oneArc := by
  intro h
  have h1 := ncard_crossings_of_isotopic h
  rw [Parabolas.crossings_twoArcs, Parabolas.crossings_oneArc] at h1
  simp at h1

/-- An isotopy starts at the identity and fixes the marked points.  The reflection
`x₁ ↦ 10 - x₁` of the half-plane fixes the marked point `(0, 5)` and exchanges the arc with ends
`(0, -1)` and `(0, 1)` and the arc with ends `(0, 9)` and `(0, 11)`, but the two arcs are not
isotopic. -/
theorem not_isotopic_oneArc_highArc :
    (∀ x y : EuclideanHalfSpace 2, y.1 0 = x.1 0 → y.1 1 = 10 - x.1 1 →
        (x ∈ Parabolas.oneArc.carrier ↔ y ∈ Parabolas.highArc.carrier)) ∧
      ¬ Parabolas.oneArc.IsotopicB Parabolas.highArc := by
  refine ⟨fun x y h0 h1 => ?_, Parabolas.not_isotopic_oneArc_highArc⟩
  change x.1 0 = 1 - (x.1 1 - 0) ^ 2 ↔ y.1 0 = 1 - (y.1 1 - 10) ^ 2
  rw [h0, h1, show (10 - x.1 1 - 10) ^ 2 = (x.1 1 - 0) ^ 2 by ring]

end HalfPlaneIsotopy

/-! ### Diagrams given by parametrised curves -/

section Parametrised

open Diagram

/-- **Parametrised closed curves in general position form a link diagram.**  Let `D` be a marked
diagram on a Hausdorff surface `F`, in the sense of `Diagram.MarkedDiagram` (finitely many
immersed closed curves whose only multiple points are transverse double points, with one marked
corner at each), and let `B` be any set of marked points.  Then there is a link diagram `S` on
`(F, B)` whose underlying set is the union of the curves of `D`, whose crossings are the double
points of `D`, and whose marked pair of corners at each crossing is the corner marked by `D`
with its opposite: whenever `D i s = D j t` is a double point there are smooth local coordinates
around it in which the marked pair of corners of `S` is the open first and third quadrants, and
the positive half-axes are the half-branches of the `i`-th and of the `j`-th curve that bound the
corner marked by `D`. -/
theorem exists_surfaceDiagram_of_markedDiagram {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {n : ℕ}
    (D : MarkedDiagram (𝓡∂ 2) F n) (B : Set F) :
    ∃ S : SurfaceDiagram B,
      S.carrier = ⋃ k, range (D k) ∧
      S.crossings = {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t} ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
          IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
          S.mark (D i s) =
            ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
            e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] :=
  D.exists_surfaceDiagram B

end Parametrised

end Skein.SurfaceDiagramSanity
