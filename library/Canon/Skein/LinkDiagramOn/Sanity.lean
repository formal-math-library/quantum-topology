/-
Tests for link diagrams on a surface.
-/
import Canon.Skein.LinkDiagramOn
import Canon.Skein.SurfaceDiagram.Sanity
import Canon.Skein.DiagramSkein.Witnesses.FigureEight

/-!
# Tests for link diagrams on a surface

* The link with the local models of `Skein.SurfaceDiagram`: `Skein.IsLinkDiagram K m` holds
  exactly when `K` is compact, near each of its points an arc (`SurfaceDiagram.IsArcAt`) or a
  crossing with the marked pair of corners `m` (`SurfaceDiagram.IsCrossingAt`), and `m` is the
  empty germ away from these crossings.
* The other form: `Skein.IsLinkDiagram K m` holds exactly when `K` and `m` are the curves and the
  marks of a diagram `Skein.SurfaceDiagram ∅` of the surface without marked points; a diagram of
  a marked surface is a link diagram exactly when it has no point on the boundary.
* Examples on the closed half-plane: the empty diagram, a round circle and two round circles
  (loops without vertices), the figure-eight curve with each of its two marks (one vertex).
* Sets that are not link diagrams: an arc without its ends and a whole line (not compact), an arc
  with its ends on the boundary (vertices of valence one), a point, three lines through a point
  (a vertex of valence six); the figure-eight curve without a mark or with a single corner
  marked.
* Values: the figure-eight curve carries exactly two link diagrams, a round circle exactly one,
  the one without marks.
* Properties: a link diagram has finitely many vertices, lies in the interior of the surface, is
  closed in a Hausdorff surface and is determined by its graph and its marks at the vertices;
  every vertex has exactly two marks, and switching the mark at one vertex gives another link
  diagram.
* Marked diagrams with one marked corner at each vertex, as in the source, give link diagrams.
-/

namespace Skein.LinkDiagramOnSanity

open scoped Manifold ContDiff Topology
open Set SurfaceDiagram

/-! ### The other form of the definition -/

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Link with the local models of `Skein.SurfaceDiagram`.**  The pair `(K, m)` is a link
diagram on `F` exactly when `K` is compact, near each of its points `K` is a smooth arc
(`SurfaceDiagram.IsArcAt`) or a transverse crossing of two smooth arcs of which `m` marks a pair
of opposite corners (`SurfaceDiagram.IsCrossingAt`), and `m` is the empty germ at every point
that is not such a crossing. -/
theorem isLinkDiagram_iff {K : Set F} {m : (p : F) → Filter.Germ (𝓝 p) Prop} :
    IsLinkDiagram K m ↔ IsCompact K ∧ (∀ p ∈ K, IsArcAt K p ∨ IsCrossingAt K p (m p)) ∧
      ∀ p, ¬ IsCrossingAt K p (m p) →
        m p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  constructor
  · rintro ⟨hK, h⟩
    refine ⟨hK, fun p hp => ?_, fun p hc => ?_⟩
    · rcases h p with ⟨hn, -⟩ | ⟨e, he, hpe, he0, ⟨ha, -⟩ | ⟨hc, hm⟩⟩
      · exact absurd hp hn
      · exact Or.inl (isArcAt_iff.2 ⟨e, he, hpe, he0, ha⟩)
      · exact Or.inr (isCrossingAt_iff.2 ⟨e, he, hpe, he0, hc, hm⟩)
    · rcases h p with ⟨-, hm⟩ | ⟨e, he, hpe, he0, ⟨-, hm⟩ | ⟨hc', hm⟩⟩
      · exact hm
      · exact hm
      · exact absurd (isCrossingAt_iff.2 ⟨e, he, hpe, he0, hc', hm⟩) hc
  · rintro ⟨hK, h1, h2⟩
    refine ⟨hK, fun p => ?_⟩
    by_cases hc : IsCrossingAt K p (m p)
    · obtain ⟨e, he, hpe, he0, hc', hm⟩ := isCrossingAt_iff.1 hc
      exact Or.inr ⟨e, he, hpe, he0, Or.inr ⟨hc', hm⟩⟩
    · by_cases hp : p ∈ K
      · obtain ⟨e, he, hpe, he0, ha⟩ := isArcAt_iff.1 ((h1 p hp).resolve_right hc)
        exact Or.inr ⟨e, he, hpe, he0, Or.inl ⟨ha, h2 p hc⟩⟩
      · exact Or.inl ⟨hp, h2 p hc⟩

/-- A link diagram on `F` as a diagram of the surface `F` without marked points. -/
def toSurfaceDiagram {K : Set F} {m : (p : F) → Filter.Germ (𝓝 p) Prop}
    (h : IsLinkDiagram K m) : SurfaceDiagram (∅ : Set F) where
  carrier := K
  mark := m
  isCompact_carrier := h.1
  local_model p hp := ((isLinkDiagram_iff.1 h).2.1 p hp).imp id Or.inl
  mark_eq := (isLinkDiagram_iff.1 h).2.2
  end_mem p hp hb := by
    exfalso
    rcases (isLinkDiagram_iff.1 h).2.1 p hp with h' | h'
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt h') hb
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1
        (isInteriorPoint_of_isCrossingAt h') hb

/-- **Link with `Skein.SurfaceDiagram`.**  A diagram of a marked surface is a link diagram on the
surface exactly when none of its points lies on the boundary, that is, when it has no arcs but
closed curves only. -/
theorem isLinkDiagram_carrier_mark_iff {B : Set F} (D : SurfaceDiagram B) :
    IsLinkDiagram D.carrier D.mark ↔ ∀ p ∈ D.carrier, (𝓡∂ 2).IsInteriorPoint p := by
  constructor
  · intro h p hp
    rcases (isLinkDiagram_iff.1 h).2.1 p hp with h' | h'
    · exact isInteriorPoint_of_isArcAt h'
    · exact isInteriorPoint_of_isCrossingAt h'
  · intro h
    refine isLinkDiagram_iff.2 ⟨D.isCompact_carrier, fun p hp => ?_, D.mark_eq⟩
    rcases D.local_model p hp with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd (isBoundaryPoint_of_isEndAt h')
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (h p hp))

/-- **Link with `Skein.SurfaceDiagram`.**  The link diagrams on `F` are the diagrams of the
surface `F` without marked points: the pair `(K, m)` is a link diagram exactly when `K` is the
set of curves and `m` the marks of such a diagram. -/
theorem isLinkDiagram_iff_exists_surfaceDiagram {K : Set F}
    {m : (p : F) → Filter.Germ (𝓝 p) Prop} :
    IsLinkDiagram K m ↔ ∃ D : SurfaceDiagram (∅ : Set F), D.carrier = K ∧ D.mark = m := by
  constructor
  · exact fun h => ⟨toSurfaceDiagram h, rfl, rfl⟩
  · rintro ⟨D, rfl, rfl⟩
    exact (isLinkDiagram_carrier_mark_iff D).2
      fun p hp => SurfaceDiagramSanity.isInteriorPoint_of_mem_carrier D hp

/-- A link diagram on `F` lies in the interior of `F`. -/
theorem isInteriorPoint_of_mem {K : Set F} {m : (p : F) → Filter.Germ (𝓝 p) Prop}
    (h : IsLinkDiagram K m) {p : F} (hp : p ∈ K) : (𝓡∂ 2).IsInteriorPoint p :=
  (isLinkDiagram_carrier_mark_iff (toSurfaceDiagram h)).1 h p hp

end General

/-! ### Examples on the closed half-plane -/

section Examples

/-- The empty set, with no marks, is a link diagram. -/
theorem isLinkDiagram_empty :
    IsLinkDiagram (∅ : Set (EuclideanHalfSpace 2))
      (fun p => ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)) :=
  (isLinkDiagram_carrier_mark_iff (Circle.emptyDiagram ∅)).2 fun _ hp => hp.elim

/-- A loop without vertices is a link diagram: the round circle of radius `1` about the point
`(2, a)` of the half-plane, with no marks. -/
theorem isLinkDiagram_circle (a : ℝ) :
    IsLinkDiagram {z : EuclideanHalfSpace 2 | (z.1 0 - 2) ^ 2 + (z.1 1 - a) ^ 2 = 1}
      (fun p => ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)) :=
  (isLinkDiagram_carrier_mark_iff (Circle.circleDiagram ∅ a)).2 fun _ hp =>
    isInteriorPoint_of_isArcAt (Circle.isArcAt_circle hp)

/-- Two loops without vertices form a link diagram: the round circles of radius `1` about the
points `(2, 0)` and `(2, 3)`. -/
theorem isLinkDiagram_twoCircles :
    IsLinkDiagram ({z : EuclideanHalfSpace 2 | (z.1 0 - 2) ^ 2 + (z.1 1 - 0) ^ 2 = 1} ∪
        {z : EuclideanHalfSpace 2 | (z.1 0 - 2) ^ 2 + (z.1 1 - 3) ^ 2 = 1})
      (fun p => ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)) :=
  (isLinkDiagram_carrier_mark_iff (Circle.twoCircles ∅)).2 fun _ hp =>
    SurfaceDiagramSanity.isInteriorPoint_of_mem_carrier (Circle.twoCircles ∅) hp

/-- The figure-eight curve `x₁² = profile (x₀ - 7)`, with its double point `(7, 0)` as a vertex
of valence four, is a link diagram when the pair of corners inside its two lobes is marked. -/
theorem isLinkDiagram_inner :
    IsLinkDiagram FigureEight.curve (FigureEight.inner ∅).mark :=
  (isLinkDiagram_carrier_mark_iff (FigureEight.inner ∅)).2 fun _ hp =>
    SurfaceDiagramSanity.isInteriorPoint_of_mem_carrier (FigureEight.inner ∅) hp

/-- The figure-eight curve is also a link diagram when the other pair of opposite corners is
marked at its vertex, the corners above and below the double point. -/
theorem isLinkDiagram_outer :
    IsLinkDiagram FigureEight.curve (FigureEight.outer ∅).mark :=
  (isLinkDiagram_carrier_mark_iff (FigureEight.outer ∅)).2 fun _ hp =>
    SurfaceDiagramSanity.isInteriorPoint_of_mem_carrier (FigureEight.outer ∅) hp

/-- The double point `(7, 0)` is a vertex of the figure-eight diagrams, and the two marks there
are the pair of corners `|x₁| < |x₀ - 7|` and the pair of corners `|x₀ - 7| < |x₁|`. -/
theorem isCrossingAt_node_inner_outer :
    IsCrossingAt FigureEight.curve FigureEight.node
        ((fun q : EuclideanHalfSpace 2 => |q.1 1| < |q.1 0 - 7| : EuclideanHalfSpace 2 → Prop) :
          Filter.Germ (𝓝 FigureEight.node) Prop) ∧
      IsCrossingAt FigureEight.curve FigureEight.node
        ((fun q : EuclideanHalfSpace 2 => |q.1 0 - 7| < |q.1 1| : EuclideanHalfSpace 2 → Prop) :
          Filter.Germ (𝓝 FigureEight.node) Prop) := by
  rw [← FigureEight.mark_inner ∅, ← FigureEight.mark_outer ∅]
  have h1 : FigureEight.node ∈ (FigureEight.inner ∅).crossings := by
    rw [FigureEight.inner, FigureEight.crossings_figureEight]
    rfl
  have h2 : FigureEight.node ∈ (FigureEight.outer ∅).crossings := by
    rw [FigureEight.outer, FigureEight.crossings_figureEight]
    rfl
  exact ⟨h1, h2⟩

/-- A link diagram may have vertices: there is a link diagram on the half-plane with a crossing,
the figure-eight curve with the pair of corners inside its lobes marked. -/
theorem exists_isLinkDiagram_isCrossingAt :
    ∃ (K : Set (EuclideanHalfSpace 2))
      (m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop) (p : EuclideanHalfSpace 2),
      IsLinkDiagram K m ∧ IsCrossingAt K p (m p) := by
  refine ⟨FigureEight.curve, (FigureEight.inner ∅).mark, FigureEight.node, isLinkDiagram_inner, ?_⟩
  rw [FigureEight.mark_inner]
  exact isCrossingAt_node_inner_outer.1

end Examples

/-! ### Values -/

section Values

/-- The two marks of the vertex of the figure-eight curve are different. -/
theorem mark_inner_ne_mark_outer :
    (FigureEight.inner ∅).mark FigureEight.node ≠ (FigureEight.outer ∅).mark FigureEight.node := by
  intro h
  have heq : FigureEight.inner ∅ = FigureEight.outer ∅ := by
    refine SurfaceDiagramSanity.ext_carrier_mark _ _ rfl fun p hp => ?_
    rw [FigureEight.inner, FigureEight.crossings_figureEight] at hp
    obtain rfl : p = FigureEight.node := hp
    exact h
  refine FigureEight.not_isotopic_inner_outer (∅ : Set (EuclideanHalfSpace 2))
    (Set.empty_subset _) ?_
  rw [heq]
  exact IsotopicB.refl _

/-- **The figure-eight curve carries exactly two link diagrams**, one for each pair of opposite
corners at its vertex: the diagram `inner` and the diagram `outer`. -/
theorem isLinkDiagram_curve_iff {m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop} :
    IsLinkDiagram FigureEight.curve m ↔
      m = (FigureEight.inner ∅).mark ∨ m = (FigureEight.outer ∅).mark := by
  constructor
  · intro h
    have hI : IsCrossingAt FigureEight.curve FigureEight.node
        ((FigureEight.inner ∅).mark FigureEight.node) := by
      have h1 : FigureEight.node ∈ (FigureEight.inner ∅).crossings := by
        rw [FigureEight.inner, FigureEight.crossings_figureEight]
        rfl
      exact h1
    have hO : IsCrossingAt FigureEight.curve FigureEight.node
        ((FigureEight.outer ∅).mark FigureEight.node) := by
      have h1 : FigureEight.node ∈ (FigureEight.outer ∅).crossings := by
        rw [FigureEight.outer, FigureEight.crossings_figureEight]
        rfl
      exact h1
    have hm : IsCrossingAt FigureEight.curve FigureEight.node (m FigureEight.node) := by
      rcases (isLinkDiagram_iff.1 h).2.1 _ FigureEight.node_mem_curve with h' | h'
      · exact absurd hI (not_isCrossingAt_of_isArcAt h' _)
      · exact h'
    obtain ⟨N, hN⟩ := exists_germ_eq ((FigureEight.inner ∅).mark FigureEight.node)
    rw [hN] at hI
    have key := fun m' => SurfaceDiagramSanity.isCrossingAt_iff_of_isCrossingAt hI (m := m')
    have hO' : (FigureEight.outer ∅).mark FigureEight.node =
        ((fun q => q ∉ N ∧ q ∉ FigureEight.curve : EuclideanHalfSpace 2 → Prop) :
          Filter.Germ (𝓝 FigureEight.node) Prop) := by
      rcases (key _).1 hO with h' | h'
      · exact absurd (hN.trans h'.symm) mark_inner_ne_mark_outer
      · exact h'
    -- the diagram of `m` is one of the two
    have hcross : ∀ p ∈ (toSurfaceDiagram h).crossings, p = FigureEight.node := by
      intro p hp
      have h1 : IsCrossingAt (FigureEight.inner ∅).carrier p ((toSurfaceDiagram h).mark p) := hp
      have h2 := SurfaceDiagramSanity.mem_crossings_of_isCrossingAt (FigureEight.inner ∅) h1
      rw [FigureEight.inner, FigureEight.crossings_figureEight] at h2
      exact h2
    rcases (key _).1 hm with h' | h'
    · left
      have heq : toSurfaceDiagram h = FigureEight.inner ∅ := by
        refine SurfaceDiagramSanity.ext_carrier_mark _ _ rfl fun p hp => ?_
        obtain rfl := hcross p hp
        exact h'.trans hN.symm
      exact congrArg SurfaceDiagram.mark heq
    · right
      have heq : toSurfaceDiagram h = FigureEight.outer ∅ := by
        refine SurfaceDiagramSanity.ext_carrier_mark _ _ rfl fun p hp => ?_
        obtain rfl := hcross p hp
        exact h'.trans hO'.symm
      exact congrArg SurfaceDiagram.mark heq
  · rintro (rfl | rfl)
    · exact isLinkDiagram_inner
    · exact isLinkDiagram_outer

/-- The number of link diagrams on the figure-eight curve is two. -/
theorem ncard_isLinkDiagram_curve :
    {m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop |
      IsLinkDiagram FigureEight.curve m}.ncard = 2 := by
  have h : {m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop |
      IsLinkDiagram FigureEight.curve m} =
      {(FigureEight.inner ∅).mark, (FigureEight.outer ∅).mark} :=
    Set.ext fun m => isLinkDiagram_curve_iff
  rw [h, Set.ncard_pair]
  exact fun heq => mark_inner_ne_mark_outer (congrFun heq FigureEight.node)

/-- **A loop without vertices carries exactly one link diagram**: on the round circle about
`(2, a)` nothing can be marked. -/
theorem isLinkDiagram_circle_iff (a : ℝ)
    (m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop) :
    IsLinkDiagram {z : EuclideanHalfSpace 2 | (z.1 0 - 2) ^ 2 + (z.1 1 - a) ^ 2 = 1} m ↔
      m = fun p => ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop) := by
  constructor
  · intro h
    funext p
    refine (isLinkDiagram_iff.1 h).2.2 p fun hc => ?_
    exact not_isCrossingAt_of_isArcAt (Circle.isArcAt_circle (a := a) hc.mem) _ hc
  · rintro rfl
    exact isLinkDiagram_circle a

end Values

/-! ### Sets that are not link diagrams -/

section NonExamples

/-- A whole line in the half-plane is not a link diagram, whatever the marks: a graph is
compact. -/
theorem not_isLinkDiagram_line (m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop) :
    ¬ IsLinkDiagram {z : EuclideanHalfSpace 2 | z.1 0 = 1} m := fun h =>
  SurfaceDiagramSanity.carrier_ne_line (toSurfaceDiagram h) rfl

/-- An arc without its two ends is not a link diagram, whatever the marks: the part of the
parabola arc `x₀ = 1 - x₁²` in the open half-plane is not compact, although near each of its
points it is a smooth arc. -/
theorem not_isLinkDiagram_openArc (m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop) :
    ¬ IsLinkDiagram (Parabolas.arc 0 ∩ {z : EuclideanHalfSpace 2 | 0 < z.1 0}) m := by
  intro h
  have hf : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 := by fun_prop
  have hne : (Parabolas.arc 0 ∩ {z : EuclideanHalfSpace 2 | 0 < z.1 0}).Nonempty :=
    ⟨Parabolas.pt 1 0 zero_le_one, by show (1 : ℝ) = 1 - (0 - 0) ^ 2; norm_num,
      by show (0 : ℝ) < 1; norm_num⟩
  obtain ⟨x, hx, hmin⟩ := h.1.exists_isMinOn hne hf.continuousOn
  have hx1 : x.1 0 = 1 - (x.1 1 - 0) ^ 2 := hx.1
  have hx0 : 0 < x.1 0 := hx.2
  have hle : x.1 0 ≤ 1 := by nlinarith [sq_nonneg (x.1 1 - 0)]
  have hy : Parabolas.pt (x.1 0 / 2) (Real.sqrt (1 - x.1 0 / 2)) (by positivity) ∈
      Parabolas.arc 0 ∩ {z : EuclideanHalfSpace 2 | 0 < z.1 0} := by
    refine ⟨?_, by show 0 < x.1 0 / 2; positivity⟩
    show x.1 0 / 2 = 1 - (Real.sqrt (1 - x.1 0 / 2) - 0) ^ 2
    rw [sub_zero, Real.sq_sqrt (by linarith)]
    ring
  have h2 : x.1 0 ≤ x.1 0 / 2 := hmin hy
  linarith

/-- An arc with its two ends on the boundary is not a link diagram on the surface, whatever the
marks: its ends would be vertices of valence one.  The parabola arc `x₀ = 1 - x₁²` is a diagram
of the marked half-plane (`Parabolas.oneArc`), but not a link diagram. -/
theorem not_isLinkDiagram_oneArc (m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop) :
    ¬ IsLinkDiagram Parabolas.oneArc.carrier m := by
  intro h
  have hz : Parabolas.pt 0 1 le_rfl ∈ Parabolas.oneArc.carrier := by
    show (0 : ℝ) = 1 - (1 - 0) ^ 2
    norm_num
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (isInteriorPoint_of_mem h hz)
    ((isBoundaryPoint_halfSpace_iff _).2 rfl)

/-- A single point of the half-plane is not a link diagram, whatever the marks: near a point of
an edge the graph fills a line. -/
theorem not_isLinkDiagram_singleton (p : EuclideanHalfSpace 2)
    (m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop) : ¬ IsLinkDiagram {p} m := fun h =>
  SurfaceDiagramSanity.carrier_ne_singleton (toSurfaceDiagram h) p rfl

/-- A vertex of valence six is not allowed: no link diagram coincides near the point `(2, 0)`
with the union of the three lines `x₁ = 0`, `x₀ = 2` and `x₁ = x₀ - 2`. -/
theorem inter_ne_three_lines {K : Set (EuclideanHalfSpace 2)}
    {m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop} (h : IsLinkDiagram K m)
    {U : Set (EuclideanHalfSpace 2)} (hU : U ∈ 𝓝 (Parabolas.pt 2 0 zero_le_two)) :
    K ∩ U ≠ {z | z.1 1 = 0 ∨ z.1 0 = 2 ∨ z.1 1 = z.1 0 - 2} ∩ U :=
  SurfaceDiagramSanity.carrier_inter_ne_three_lines (toSurfaceDiagram h) hU

/-- The vertex of the figure-eight curve must carry a mark: the curve with the empty mark at
every point is not a link diagram. -/
theorem not_isLinkDiagram_curve_noMark :
    ¬ IsLinkDiagram FigureEight.curve
      (fun p => ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)) := by
  intro h
  rcases (isLinkDiagram_iff.1 h).2.1 _ FigureEight.node_mem_curve with h' | h'
  · exact not_isCrossingAt_of_isArcAt h' _ isCrossingAt_node_inner_outer.1
  · exact h'.ne_false rfl

/-- A single corner is not a mark: the figure-eight curve is not a link diagram when the mark at
its vertex is the corner `|x₁| < x₀ - 7` inside the right lobe alone, without the opposite
corner. -/
theorem not_isLinkDiagram_curve_of_corner
    {m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop}
    (hm : m FigureEight.node =
      ((fun q : EuclideanHalfSpace 2 => |q.1 1| < q.1 0 - 7 : EuclideanHalfSpace 2 → Prop) :
        Filter.Germ (𝓝 FigureEight.node) Prop)) :
    ¬ IsLinkDiagram FigureEight.curve m := by
  intro h
  have hc : IsCrossingAt FigureEight.curve FigureEight.node (m FigureEight.node) := by
    rcases (isLinkDiagram_iff.1 h).2.1 _ FigureEight.node_mem_curve with h' | h'
    · exact absurd isCrossingAt_node_inner_outer.1 (not_isCrossingAt_of_isArcAt h' _)
    · exact h'
  refine SurfaceDiagramSanity.not_isCrossingAt_quadrant
    (FigureEight.isSmoothChart_nodeChart 1 (one_mul 1))
    (FigureEight.node_mem_nodeChart_source 1 (one_mul 1))
    (FigureEight.nodeChart_node 1 (one_mul 1))
    (fun q hq => FigureEight.mem_curve_iff_nodeChart 1 (one_mul 1) hq) ?_
  rw [hm] at hc
  convert hc using 2
  funext q
  rw [FigureEight.nodeChart_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  refine propext ⟨fun h' => abs_lt.2 ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩,
    fun h' => ?_⟩
  have := abs_lt.1 h'
  exact ⟨by linarith [this.1, this.2], by linarith [this.1, this.2]⟩

end NonExamples

/-! ### Properties -/

section Properties

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {K : Set F} {m m' : (p : F) → Filter.Germ (𝓝 p) Prop}

/-- A link diagram has finitely many vertices. -/
theorem finite_vertices (h : IsLinkDiagram K m) : {p | IsCrossingAt K p (m p)}.Finite :=
  SurfaceDiagramSanity.crossings_finite (toSurfaceDiagram h)

/-- The vertices of a link diagram are the points of the graph near which it is not an arc. -/
theorem isCrossingAt_iff_not_isArcAt (h : IsLinkDiagram K m) {p : F} (hp : p ∈ K) :
    IsCrossingAt K p (m p) ↔ ¬ IsArcAt K p :=
  ⟨fun hc ha => not_isCrossingAt_of_isArcAt ha _ hc,
    fun ha => ((isLinkDiagram_iff.1 h).2.1 p hp).resolve_left ha⟩

/-- In a Hausdorff surface the graph of a link diagram is a closed set. -/
theorem isClosed_of_isLinkDiagram [T2Space F] (h : IsLinkDiagram K m) : IsClosed K :=
  h.1.isClosed

/-- A link diagram is determined by its graph and by its marks at the vertices. -/
theorem eq_of_isLinkDiagram (h : IsLinkDiagram K m) (h' : IsLinkDiagram K m')
    (hm : ∀ p, IsCrossingAt K p (m p) → m p = m' p) : m = m' :=
  congrArg SurfaceDiagram.mark (SurfaceDiagramSanity.ext_carrier_mark (toSurfaceDiagram h)
    (toSurfaceDiagram h') rfl fun p hp => hm p hp)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **One of the two pairs of opposite corners.**  At a vertex of a link diagram exactly two
germs can serve as the mark. -/
theorem ncard_marks_of_vertex {p : F} (hp : IsCrossingAt K p (m p)) :
    {μ | IsCrossingAt K p μ}.ncard = 2 :=
  SurfaceDiagramSanity.ncard_setOf_isCrossingAt hp

/-- **Switching a crossing.**  For every vertex `p` of a link diagram there is a link diagram
with the same graph and the same marks away from `p` whose mark at `p` is the other pair of
opposite corners. -/
theorem exists_switch (h : IsLinkDiagram K m) {p : F} (hp : IsCrossingAt K p (m p)) :
    ∃ m', IsLinkDiagram K m' ∧ (∀ q, q ≠ p → m' q = m q) ∧ m' p ≠ m p ∧
      IsCrossingAt K p (m' p) := by
  obtain ⟨N, hN⟩ := exists_germ_eq (m p)
  obtain ⟨D', hc, hq, -, hne⟩ := SurfaceDiagramSanity.exists_switch (toSurfaceDiagram h)
    (p := p) hp (N := N) hN
  have hc' : D'.carrier = K := hc
  have hD' : IsLinkDiagram K D'.mark := by
    rw [← hc']
    exact (isLinkDiagram_carrier_mark_iff D').2
      fun q hq => SurfaceDiagramSanity.isInteriorPoint_of_mem_carrier D' hq
  have hmp : D'.mark p ≠ m p := by
    intro heq
    refine hne (SurfaceDiagram.ext' hc (funext fun q => ?_))
    by_cases hqp : q = p
    · subst hqp
      exact heq
    · exact hq q hqp
  refine ⟨D'.mark, hD', hq, hmp, ?_⟩
  rcases (isLinkDiagram_iff.1 hD').2.1 p hp.mem with ha | hc2
  · exact absurd hp (not_isCrossingAt_of_isArcAt ha _)
  · exact hc2

open Diagram in
/-- **One marked corner at each vertex.**  The sources mark one corner at each vertex; the marked
corner together with the opposite one is the marked pair.  Let `D` be a marked diagram in the
sense of `Diagram.MarkedDiagram` on a Hausdorff surface `F`: finitely many immersed closed curves
whose only multiple points are transversal double points, with one marked corner at each.  Then
the union of the curves of `D` carries a link diagram whose vertices are the double points of `D`
and whose mark at each vertex is the pair of corners formed by the corner marked by `D` and its
opposite: around a double point `D i s = D j t` there are smooth local coordinates in which the
mark is the union of the open first and third quadrants and the positive half-axes are the
half-branches of the `i`-th and of the `j`-th curve that bound the corner marked by `D`. -/
theorem exists_isLinkDiagram_of_markedDiagram [T2Space F] {n : ℕ}
    (D : MarkedDiagram (𝓡∂ 2) F n) :
    ∃ μ : (p : F) → Filter.Germ (𝓝 p) Prop, IsLinkDiagram (⋃ k, range (D k)) μ ∧
      {x | IsCrossingAt (⋃ k, range (D k)) x (μ x)} =
        {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t} ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
          IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
          μ (D i s) =
            ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
            e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] := by
  obtain ⟨S, hS, hcr, hmark⟩ :=
    SurfaceDiagramSanity.exists_surfaceDiagram_of_markedDiagram D (∅ : Set F)
  refine ⟨S.mark, ?_, ?_, hmark⟩
  · rw [← hS]
    exact (isLinkDiagram_carrier_mark_iff S).2
      fun q hq => SurfaceDiagramSanity.isInteriorPoint_of_mem_carrier S hq
  · rw [← hS, ← hcr]
    rfl

end Properties

end Skein.LinkDiagramOnSanity
