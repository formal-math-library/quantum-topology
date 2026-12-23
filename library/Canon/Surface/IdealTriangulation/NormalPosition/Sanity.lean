/-
Tests for the normal position of a simple diagram, of
`Canon.Surface.IdealTriangulation.NormalPosition`.
-/
import Canon.Surface.IdealTriangulation.NormalPosition
import Canon.Surface.DiagramWeight
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulationEdges
import Canon.Lemmas.Surface.PuncturedTorusArcs
import Canon.Lemmas.Surface.PuncturedTorusSlope
import Canon.Lemmas.Surface.PuncturedTorusShear
import Canon.Lemmas.Surface.PuncturedTorusTriangulation

/-!
# Tests for `Surface.IdealTriangulation.IsNormalPosition`

* Minimal position: a simple diagram is in normal position exactly when it meets every edge in
  at most as many points as each diagram isotopic to it; a simple diagram disjoint from the
  edges, and so the empty diagram, is in normal position; the weight of a diagram in normal
  position is the number of its points on the edges; a set which is not a simple diagram, such
  as a single point, is not in normal position.
* The triangulation: normal position does not change when the edges are renamed, when the
  triangles are reflected or when everything is carried along a homeomorphism.
* The once-punctured torus with the ideal triangulation
  `Surface.IdealTriangulation.puncturedTorus`, whose three edges are the arcs of the meridian,
  the longitude and the diagonal: the simple diagram `Circle × {-1}`, which meets them in `0`,
  `1` and `1` points, and the graph of `z ↦ -z ^ 2`, which meets them in `2`, `1` and `1` points,
  are in normal position; the graph of `z ↦ exp (Re z)`, a simple diagram which meets the arc of
  the meridian and can be moved off it, is not.
-/

noncomputable section

namespace Surface

namespace IdealTriangulation

namespace NormalPositionSanity

open Set

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-! ### Minimal position -/

/-- A diagram in normal position is a simple diagram. -/
theorem isMulticurve_of_isNormalPosition {α : Set S} (h : T.IsNormalPosition α) :
    IsMulticurve α :=
  h.1

/-- A simple diagram which meets every edge in at most as many points as the geometric
intersection number is in normal position: it never meets an edge in fewer points. -/
theorem isNormalPosition_of_encard_le {α : Set S} (hα : IsMulticurve α)
    (h : ∀ e, (α ∩ T.edgeSet e).encard ≤ geometricIntersection (T.edgeSet e) α) :
    T.IsNormalPosition α :=
  ⟨hα, fun e => le_antisymm (h e) (by
    rw [inter_comm]
    exact geometricIntersection_le_encard_inter_self (T.edgeSet e) α)⟩

/-- **Minimal position.**  A simple diagram is in normal position exactly when it meets every
edge in at most as many points as each set isotopic to it by an isotopy with compact
support. -/
theorem isNormalPosition_iff_forall_isotopic_le {α : Set S} :
    T.IsNormalPosition α ↔ IsMulticurve α ∧ ∀ e, ∀ α' : Set S,
      IsotopicWithCompactSupport α α' →
        (α ∩ T.edgeSet e).encard ≤ (α' ∩ T.edgeSet e).encard := by
  constructor
  · rintro ⟨hα, h⟩
    refine ⟨hα, fun e α' hα' => ?_⟩
    rw [h e, inter_comm]
    exact geometricIntersection_le_encard_inter (IsotopicWithCompactSupport.refl _) hα'
  · rintro ⟨hα, h⟩
    refine isNormalPosition_of_encard_le T hα fun e => ?_
    obtain ⟨α', hα', hcard⟩ := exists_isotopic_encard_inter_eq (T.edgeSet e) α
    rw [← hcard, inter_comm (T.edgeSet e) α']
    exact h e α' hα'

/-- The intersection number may be written with the diagram first: a simple diagram `α` is in
normal position exactly when it has `i(α, e)` points on every edge `e`. -/
theorem isNormalPosition_iff_comm {α : Set S} :
    T.IsNormalPosition α ↔ IsMulticurve α ∧
      ∀ e, (α ∩ T.edgeSet e).encard = geometricIntersection α (T.edgeSet e) := by
  unfold IsNormalPosition
  simp only [geometricIntersection_comm α]

/-- A simple diagram disjoint from all the edges is in normal position. -/
theorem isNormalPosition_of_disjoint {α : Set S} (hα : IsMulticurve α)
    (h : ∀ e, Disjoint α (T.edgeSet e)) : T.IsNormalPosition α :=
  isNormalPosition_of_encard_le T hα fun e => by
    rw [(h e).inter_eq, encard_empty]
    exact zero_le

/-- The empty diagram is in normal position with respect to every ideal triangulation. -/
theorem isNormalPosition_empty : T.IsNormalPosition (∅ : Set S) :=
  isNormalPosition_of_disjoint T isMulticurve_empty fun _ => empty_disjoint _

open Classical in
/-- The weight of a diagram in normal position with respect to the edges of the triangulation
(`Surface.diagramWeight`) is the number of its points on the edges. -/
theorem diagramWeight_eq_sum_encard [Fintype E] {α : Set S} (h : T.IsNormalPosition α) :
    diagramWeight (Finset.univ.image T.edgeSet) α = ∑ e, (α ∩ T.edgeSet e).encard := by
  unfold diagramWeight
  rw [T.sum_image_edgeSet]
  exact Finset.sum_congr rfl fun e _ => by rw [h.2 e, geometricIntersection_comm]

/-- A single point is not a simple diagram. -/
theorem not_isMulticurve_singleton (p : S) : ¬ IsMulticurve ({p} : Set S) := by
  rintro ⟨n, c, hc, -, h⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp : p ∈ ⋃ i : Fin 0, c i := h ▸ mem_singleton p
    obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact i.elim0
  · have hsub : c ⟨0, hn⟩ ⊆ {p} := h ▸ subset_iUnion c ⟨0, hn⟩
    exact (hc ⟨0, hn⟩).1.infinite ((finite_singleton p).subset hsub)

/-- **What is not a simple diagram is not in normal position.**  A single point is not in normal
position, although off the edges it has as many points on every edge, none, as the geometric
intersection number. -/
theorem not_isNormalPosition_singleton (p : S) : ¬ T.IsNormalPosition {p} := fun h =>
  not_isMulticurve_singleton p h.1

/-! ### The triangulation -/

/-- Renaming the edges of the triangulation does not change the diagrams in normal position. -/
theorem isNormalPosition_relabel {E' : Type*} (σ : E ≃ E') {α : Set S} :
    (T.relabel σ).IsNormalPosition α ↔ T.IsNormalPosition α := by
  unfold IsNormalPosition
  refine and_congr_right fun _ => ⟨fun h e => ?_, fun h e' => ?_⟩
  · rw [← T.relabel_edgeSet σ e]
    exact h (σ e)
  · have := h (σ.symm e')
    rwa [← T.relabel_edgeSet σ, Equiv.apply_symm_apply] at this

/-- Reflecting the triangles, which reverses the order of the sides of every face, does not
change the diagrams in normal position. -/
theorem isNormalPosition_mirrored {α : Set S} :
    T.mirrored.IsNormalPosition α ↔ T.IsNormalPosition α := by
  unfold IsNormalPosition
  simp only [mirrored_edgeSet]

/-- A homeomorphism carries the diagrams in normal position with respect to a triangulation
onto the diagrams in normal position with respect to the transported triangulation. -/
theorem isNormalPosition_congr {S' : Type*} [TopologicalSpace S'] (h : S ≃ₜ S') {α : Set S}
    (hα : T.IsNormalPosition α) : (T.congr h).IsNormalPosition (h '' α) := by
  refine ⟨hα.1.image_homeomorph h, fun e => ?_⟩
  rw [T.congr_edgeSet h e, ← image_inter h.injective, h.injective.encard_image,
    geometricIntersection_image, hα.2 e]

/-! ### The once-punctured torus with its ideal triangulation -/

/-- **A diagram in normal position, in the source's setting.**  The arcs of the meridian, of
the longitude and of the diagonal are the edges of the ideal triangulation
`Surface.IdealTriangulation.puncturedTorus` of the once-punctured torus.  The simple diagram
`Circle × {-1}` is in normal position with respect to it: it does not meet the first edge and
has one point on each of the other two, and these are its geometric intersection numbers with
the three arcs. -/
theorem isNormalPosition_puncturedTorus_neg_meridian :
    puncturedTorus.IsNormalPosition
      {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} := by
  have hmem : ∀ z : Circle, ((z, -1) : Circle × Circle) ∈ Surface.puncturedTorus := fun z h =>
    Circle.neg_ne_self 1 (congrArg Prod.snd h)
  refine isNormalPosition_of_encard_le _ isMulticurve_puncturedTorus_neg_meridian fun e => ?_
  fin_cases e
  · show (_ ∩ puncturedTorus.edgeSet 0).encard ≤
      geometricIntersection (puncturedTorus.edgeSet 0) _
    rw [puncturedTorus_edgeSet_zero, geometricIntersection_comm,
      geometricIntersection_puncturedTorus_neg_meridian_meridian_arc, nonpos_iff_eq_zero,
      encard_eq_zero, ← disjoint_iff_inter_eq_empty, Set.disjoint_left]
    intro x h1 h2
    have h1' : (x : Circle × Circle).2 = -1 := h1
    have h2' : (x : Circle × Circle).2 = 1 := h2
    rw [h2'] at h1'
    exact Circle.neg_ne_self 1 h1'.symm
  · show (_ ∩ puncturedTorus.edgeSet 1).encard ≤
      geometricIntersection (puncturedTorus.edgeSet 1) _
    rw [puncturedTorus_edgeSet_one, geometricIntersection_comm,
      geometricIntersection_puncturedTorus_neg_meridian_longitude_arc]
    have hsub : {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ∩
        {x : Surface.puncturedTorus | (x : Circle × Circle).1 = 1} ⊆
          {⟨(1, -1), hmem 1⟩} := by
      rintro x ⟨h2, h1⟩
      exact Subtype.ext (Prod.ext h1 h2)
    exact (encard_le_encard hsub).trans (encard_singleton _).le
  · show (_ ∩ puncturedTorus.edgeSet 2).encard ≤
      geometricIntersection (puncturedTorus.edgeSet 2) _
    rw [puncturedTorus_edgeSet_two, geometricIntersection_comm,
      geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc]
    have hsub : {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ∩
        {x : Surface.puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} ⊆
          {⟨(-1, -1), hmem (-1)⟩} := by
      rintro x ⟨h2, h1⟩
      have h2' : (x : Circle × Circle).2 = -1 := h2
      have h1' : (x : Circle × Circle).1 = (x : Circle × Circle).2 := h1
      exact Subtype.ext (Prod.ext (h1'.trans h2') h2')
    exact (encard_le_encard hsub).trans (encard_singleton _).le

/-- The diagram `Circle × {-1}` has exactly one point on the edge `1`, the arc of the longitude:
a diagram in normal position may meet the edges. -/
theorem encard_puncturedTorus_neg_meridian_inter_edgeSet_one :
    ({x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ∩
      puncturedTorus.edgeSet 1).encard = 1 := by
  rw [isNormalPosition_puncturedTorus_neg_meridian.2 1, puncturedTorus_edgeSet_one,
    geometricIntersection_comm, geometricIntersection_puncturedTorus_neg_meridian_longitude_arc]

/-- **A second diagram in normal position.**  The graph of `z ↦ -z ^ 2`, a closed curve of
slope `(1, 2)` of the once-punctured torus, is in normal position with respect to the ideal
triangulation: it has two points on the arc of the meridian and one point on each of the arcs
of the longitude and of the diagonal, and these are its geometric intersection numbers with the
three arcs. -/
theorem isNormalPosition_puncturedTorus_negSq :
    puncturedTorus.IsNormalPosition
      {x : Surface.puncturedTorus |
        (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} := by
  refine isNormalPosition_of_encard_le _ isMulticurve_puncturedTorus_negSq fun e => ?_
  fin_cases e
  · show (_ ∩ puncturedTorus.edgeSet 0).encard ≤
      geometricIntersection (puncturedTorus.edgeSet 0) _
    rw [puncturedTorus_edgeSet_zero, geometricIntersection_comm,
      geometricIntersection_puncturedTorus_negSq_meridian_arc]
    exact encard_puncturedTorus_negSq_inter_meridian_arc_le
  · show (_ ∩ puncturedTorus.edgeSet 1).encard ≤
      geometricIntersection (puncturedTorus.edgeSet 1) _
    rw [puncturedTorus_edgeSet_one, geometricIntersection_comm,
      geometricIntersection_puncturedTorus_negSq_longitude_arc]
    exact encard_puncturedTorus_negSq_inter_longitude_arc_le
  · show (_ ∩ puncturedTorus.edgeSet 2).encard ≤
      geometricIntersection (puncturedTorus.edgeSet 2) _
    rw [puncturedTorus_edgeSet_two, geometricIntersection_comm,
      geometricIntersection_puncturedTorus_negSq_diagonal_arc]
    exact encard_puncturedTorus_negSq_inter_diagonal_arc_le

/-- The graph of `z ↦ -z ^ 2` has exactly two points on the edge `0`, the arc of the
meridian. -/
theorem encard_puncturedTorus_negSq_inter_edgeSet_zero :
    ({x : Surface.puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
      puncturedTorus.edgeSet 0).encard = 2 := by
  rw [isNormalPosition_puncturedTorus_negSq.2 0, puncturedTorus_edgeSet_zero,
    geometricIntersection_comm, geometricIntersection_puncturedTorus_negSq_meridian_arc]

/-- The graph of `z ↦ exp (Re z)` is a simple diagram of the once-punctured torus. -/
theorem isMulticurve_puncturedTorus_graph' :
    IsMulticurve {x : Surface.puncturedTorus |
      (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} :=
  isMulticurve_puncturedTorus_graph

/-- **A diagram not in normal position, in the source's setting.**  The graph of
`z ↦ exp (Re z)`, a simple diagram of the once-punctured torus, is not in normal position with
respect to the ideal triangulation: it meets the edge `0`, the arc of the meridian, in the point
`(i, 1)`, and an isotopy with compact support moves it off this arc. -/
theorem not_isNormalPosition_puncturedTorus_graph :
    ¬ puncturedTorus.IsNormalPosition
      {x : Surface.puncturedTorus |
        (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} := by
  intro h
  have h1 := h.2 0
  rw [puncturedTorus_edgeSet_zero, geometricIntersection_puncturedTorus_meridian_arc_graph,
    encard_eq_zero] at h1
  exact nonempty_puncturedTorus_graph_inter_meridian_arc.ne_empty h1

end NormalPositionSanity

end IdealTriangulation

end Surface

end
