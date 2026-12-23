/-
Tests for meridian discs of ribbon diagrams and meridians of ribbon graphs in manifolds.
-/
import Canon.RibbonGraph.Meridian
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.MeridianTwo
import Canon.Lemmas.RibbonGraph.RoundKnot
import Canon.Lemmas.RibbonGraph.RoundMeridian
import Canon.Lemmas.RibbonGraph.TwoCircles

/-!
# Tests for `RibbonGraphB.Diagram.IsMeridianDisc` and `RibbonGraphB.InManifold.IsMeridian`

The examples are the round annulus of the cube, `RibbonGraphB.Diagram.roundAnnulus X d`, and the
same annulus seen in the 3-sphere, `RibbonGraphB.roundGraph X d`: the unknot, directed as the
counterclockwise parametrization of the circle when `d = true` and against it when `d = false`.
The examples with two ribbons are the stacks of two round annuli: two horizontal circles of
radius `1/4` around the axis of the cube, at the heights `1/4` and `3/4`.

A meridian of an edge in a manifold is the boundary of any embedded disc that the graph crosses
once, at a point of that edge, in the positive sense.  The edges of a graph do not depend on how it
is drawn, and with two unlinked circles of the same colour no curve is a meridian of both.  For the unknot this fixes the class of every meridian
in the fundamental group of the complement: it winds once around the great circle, by the
right-hand rule.
-/

namespace RibbonGraphB.MeridianSanity

universe v u

open CategoryTheory MonoidalCategory Set Metric AlgebraicTopology
open scoped Manifold ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Meridian discs of a diagram -/

/-- Example. The vertical disc of radius `1/8` centred at the point `(1/4, 1/2, 1/2)` of the round
annulus is a meridian disc, with radii `(1/8, 0, 0)` and `(0, 0, 1/8)` when the annulus is
directed counterclockwise and `(1/8, 0, 0)` and `(0, 0, -1/8)` when it is directed clockwise. -/
theorem isMeridianDisc_roundAnnulus (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    (Diagram.roundAnnulus X d).IsMeridianDisc ρ (1 / 4, 1 / 2, 1 / 2) (1 / 8, 0, 0)
      (0, 0, outward d * (1 / 8)) :=
  Diagram.isMeridianDisc_roundAnnulus X d ρ

/-- Example. The same disc with both radii reversed, that is, turned by a half-turn in its plane,
is a meridian disc of the round annulus. -/
theorem isMeridianDisc_roundAnnulus_neg (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) :
    (Diagram.roundAnnulus X d).IsMeridianDisc ρ (1 / 4, 1 / 2, 1 / 2) (-(1 / 8, 0, 0))
      (-(0, 0, outward d * (1 / 8))) :=
  (Diagram.isMeridianDisc_roundAnnulus X d ρ).neg_neg

/-- Non-example. The same disc with the orientation that suits the other direction of the annulus
is not a meridian disc: the round annulus directed counterclockwise is not crossed positively by
the disc with radii `(1/8, 0, 0)` and `(0, 0, -1/8)`. -/
theorem not_isMeridianDisc_roundAnnulus_reversed (X : C)
    (ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons) :
    ¬ (Diagram.roundAnnulus X true).IsMeridianDisc ρ (1 / 4, 1 / 2, 1 / 2) (1 / 8, 0, 0)
      (0, 0, -(1 / 8)) := by
  have h := Diagram.isMeridianDisc_roundAnnulus X true ρ
  have e : ((0, 0, -(1 / 8)) : ℝ × ℝ × ℝ) = -(0, 0, outward true * (1 / 8)) := by
    simp [outward]
  rw [e]
  exact h.not_neg_right

/-- Non-example. A disc of the same plane, with the same centre, that reaches the opposite point
`(3/4, 1/2, 1/2)` of the round annulus is not a meridian disc: the annulus meets it twice. -/
theorem not_isMeridianDisc_roundAnnulus_large (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) (v : ℝ × ℝ × ℝ) :
    ¬ (Diagram.roundAnnulus X d).IsMeridianDisc ρ (1 / 4, 1 / 2, 1 / 2) (1 / 2, 0, 0) v := by
  rintro ⟨s, -, -, hdisc, -⟩
  have hmem : ((1 / 4, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + (1 : ℝ) • (1 / 2, 0, 0) + (0 : ℝ) • v ∈
      (Diagram.roundAnnulus X d).support := by
    rw [Diagram.roundAnnulus_support]
    refine ⟨0, ?_⟩
    rw [roundStrand_zero]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    norm_num
  have h := (hdisc 1 0 (by norm_num) hmem).1
  norm_num at h

/-- Non-example. A disc centred at the centre of the round annulus, a point which is not on the
annulus, is not a meridian disc. -/
theorem not_isMeridianDisc_roundAnnulus_centre (X : C) (d : Bool)
    (ρ : Fin (Diagram.roundAnnulus X d).graph.ribbons) (u v : ℝ × ℝ × ℝ) :
    ¬ (Diagram.roundAnnulus X d).IsMeridianDisc ρ (1 / 2, 1 / 2, 1 / 2) u v := by
  intro h
  have hmem := h.mem_support
  rw [Diagram.roundAnnulus_support] at hmem
  exact centre_notMem_range_roundStrand hmem

/-- Non-example with two ribbons. In a stack of two round annuli, the flat disc with centre
`(1/4, 1/2, 1/4)`, a point of the lower annulus, and radii `(1/8, 0, 0)` and `(0, 0, 5/8)` or
`(0, 0, -5/8)` is not a meridian disc of any ribbon: the upper annulus crosses it, at the point
`(1/4, 1/2, 3/4)`. -/
theorem not_isMeridianDisc_stack_roundAnnulus (X Y : C) (d e : Bool)
    {H : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hH : (Diagram.roundAnnulus X d).IsStack (Diagram.roundAnnulus Y e) H)
    (ρ : Fin H.graph.ribbons) (σ : Bool) :
    ¬ H.IsMeridianDisc ρ (1 / 4, 1 / 2, 1 / 4) (1 / 8, 0, 0) (0, 0, outward σ * (5 / 8)) :=
  Diagram.not_isMeridianDisc_of_isStack_roundAnnulus hH ρ σ

/-- Value. The disc of the preceding non-example meets the lower annulus of the stack, the one at
the height `1/4`, in its centre only: it is the upper annulus alone that keeps it from being a
meridian disc. -/
theorem eq_zero_of_mem_lower_stack_roundAnnulus (X Y : C) (d e : Bool)
    {H : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hH : (Diagram.roundAnnulus X d).IsStack (Diagram.roundAnnulus Y e) H) (σ : Bool) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (hmem : ((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) +
      y • (0, 0, outward σ * (5 / 8)) ∈ H.support)
    (hlow : (((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) +
      y • (0, 0, outward σ * (5 / 8))).2.2 = 1 / 4) : x = 0 ∧ y = 0 :=
  Diagram.eq_zero_of_mem_lower_of_isStack_roundAnnulus hH σ hxy hmem hlow

/-- Value. The boundary of the disc of the preceding non-example misses the stack of the two
annuli, so it is a closed curve in the complement of the diagram. -/
theorem notMem_support_stack_roundAnnulus (X Y : C) (d e : Bool)
    {H : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hH : (Diagram.roundAnnulus X d).IsStack (Diagram.roundAnnulus Y e) H) (σ : Bool) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 = 1) :
    ((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) + y • (0, 0, outward σ * (5 / 8)) ∉
      H.support :=
  Diagram.notMem_support_of_isStack_roundAnnulus hH σ hxy

variable {A B : Boundary C}

/-- Property. The centre of a meridian disc of a diagram is a point of the diagram. -/
theorem mem_support_of_isMeridianDisc {D : Diagram A B} {ρ : Fin D.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} (h : D.IsMeridianDisc ρ p u v) : p ∈ D.support :=
  h.mem_support

/-- Property. A meridian disc with its second radius reversed is not a meridian disc: its
intersection number with the directed ribbon is `-1`. -/
theorem not_isMeridianDisc_neg_right {D : Diagram A B} {ρ : Fin D.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} (h : D.IsMeridianDisc ρ p u v) : ¬ D.IsMeridianDisc ρ p u (-v) :=
  h.not_neg_right

/-- Property. A meridian disc with its two radii exchanged is not a meridian disc: its
intersection number with the directed ribbon is `-1`. -/
theorem not_isMeridianDisc_swap {D : Diagram A B} {ρ : Fin D.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} (h : D.IsMeridianDisc ρ p u v) : ¬ D.IsMeridianDisc ρ p v u :=
  h.not_swap

/-- Property. Every ribbon of every ribbon diagram has a meridian disc: a small flat disc across
the ribbon at its point of parameter `1/2`. -/
theorem exists_isMeridianDisc (D : Diagram A B) (ρ : Fin D.graph.ribbons) :
    ∃ p u v : ℝ × ℝ × ℝ, D.IsMeridianDisc ρ p u v := by
  obtain ⟨p, u, v, h, -⟩ := D.exists_isMeridianDisc ρ isOpen_univ (subset_univ _)
  exact ⟨p, u, v, h⟩

/-- Property. A meridian disc turned by a half-turn in its plane is a meridian disc. -/
theorem isMeridianDisc_neg_neg {D : Diagram A B} {ρ : Fin D.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} (h : D.IsMeridianDisc ρ p u v) : D.IsMeridianDisc ρ p (-u) (-v) :=
  h.neg_neg

/-! ### Edges -/

/-- Value. The unknot of the 3-sphere has one edge, the great circle, of colour `X`. -/
theorem isEdge_roundGraph_iff (X : C) (d : Bool)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (Y : C) :
    (roundGraph X d).IsEdge e Y ↔ e = Sphere3.greatCircle ∧ Y = X :=
  RibbonGraphB.isEdge_roundGraph_iff X d

/-! ### Meridians in a manifold -/

/-- Example. The edge of the round annulus in the 3-sphere, the unknot coloured by `X`, has a
meridian. -/
theorem exists_isMeridian_roundGraph (X : C) (d : Bool) :
    ∃ μ : C(Circle, ↥((roundGraph X d).support)ᶜ),
      (roundGraph X d).IsMeridian Sphere3.greatCircle μ :=
  RibbonGraphB.exists_isMeridian_roundGraph X d

/-- Example. The image in the 3-sphere of the boundary of the vertical disc of radius `1/8` centred
at the point `(1/4, 1/2, 1/2)` of the round annulus, run from the radius `-(1/8, 0, 0)` towards
the radius `-(0, 0, 1/8)` when the annulus is directed counterclockwise and towards
`-(0, 0, -1/8)` when it is directed clockwise, is a meridian of the annulus. -/
theorem exists_isMeridian_roundGraph_disc (X : C) (d : Bool) :
    ∃ μ : C(Circle, ↥((roundGraph X d).support)ᶜ),
      (roundGraph X d).IsMeridian Sphere3.greatCircle μ ∧
      ∀ z : Circle, (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        roundChart ((1 / 4, 1 / 2, 1 / 2) + (z : ℂ).re • (-(1 / 8, 0, 0)) +
          (z : ℂ).im • (-(0, 0, outward d * (1 / 8)))) := by
  obtain ⟨μ, hμ, hz⟩ := (roundDrawing X d).exists_isMeridian_of_isMeridianDisc
    (Diagram.isMeridianDisc_roundAnnulus X d (0 : Fin 1)).neg_neg fun _ _ _ => mem_univ _
  refine ⟨μ, ?_, hz⟩
  rw [← ((RibbonGraphB.isEdge_roundGraph_iff X d).1 ((roundDrawing X d).isEdge (0 : Fin 1))).1]
  exact hμ

/-- Example with two edges of the same colour. Two unlinked circles in the 3-sphere, both
coloured by `X`: each of the two edges has a meridian. -/
theorem exists_isMeridian_roundPair (X : C) (d : Bool) (r : Fin 2) :
    ∃ μ : C(Circle, ↥(((roundPairDrawing X d).graph).support)ᶜ),
      (roundPairDrawing X d).graph.IsEdge ((roundPairDrawing X d).edge r) X ∧
        (roundPairDrawing X d).graph.IsMeridian ((roundPairDrawing X d).edge r) μ := by
  obtain ⟨μ, hμ⟩ := (roundPairDrawing X d).exists_isMeridian r
  exact ⟨μ, (roundPairDrawing X d).isEdge r, hμ⟩

/-- Non-example: the colour does not name the edge. In the pair of unlinked circles of the same
colour a meridian of the first circle is not a meridian of the second. -/
theorem not_isMeridian_roundPair_other_edge (X : C) (d : Bool)
    (μ : C(Circle, ↥(((roundPairDrawing X d).graph).support)ᶜ))
    (hμ : (roundPairDrawing X d).graph.IsMeridian ((roundPairDrawing X d).edge (0 : Fin 2)) μ) :
    ¬ (roundPairDrawing X d).graph.IsMeridian ((roundPairDrawing X d).edge (1 : Fin 2)) μ :=
  not_isMeridian_other_edge_roundPair X d hμ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property: flat discs give meridians. A meridian disc of the diagram of a drawing, inside the
domain of the embedding, gives a meridian of the edge that the ribbon draws: the image of the
boundary of the disc. -/
theorem exists_isMeridian_of_isMeridianDisc (P : InManifold.Drawing C o)
    {ρ : Fin P.diagram.graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (h : P.diagram.IsMeridianDisc ρ p u v)
    (hnhd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ P.nhd) :
    ∃ μ : C(Circle, ↥(P.graph.support)ᶜ),
      P.graph.IsMeridian (P.edge ρ) μ ∧
        ∀ z : Circle, (μ z : M) = P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v) :=
  P.exists_isMeridian_of_isMeridianDisc h hnhd

/-- Property. Every ribbon of every ribbon graph in a manifold has a meridian: every coloured
point of the graph lies on an edge of its colour, and this edge has a meridian. -/
theorem exists_isMeridian (T : InManifold C o)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} (hz : z ∈ T.strands) :
    ∃ (e : Set M) (μ : C(Circle, ↥(T.support)ᶜ)),
      z.1 ∈ e ∧ T.IsEdge e z.2.2.2 ∧ T.IsMeridian e μ :=
  T.exists_isMeridian_of_mem_strands hz

/-- Property. A meridian is a simple closed curve, and what it is a meridian of is an edge of the
graph, whose points are points of the graph and which has one colour. -/
theorem injective_of_isMeridian (T : InManifold C o) {e : Set M} {μ : C(Circle, ↥(T.support)ᶜ)}
    (h : T.IsMeridian e μ) :
    Function.Injective μ ∧ (∃! X, T.IsEdge e X) ∧ e ⊆ T.support ∧ e.Nonempty := by
  obtain ⟨X, hX⟩ := h.exists_isEdge
  exact ⟨h.injective, ⟨X, hX, fun Y hY => hY.colour_eq hX⟩, hX.subset_support, hX.nonempty⟩

/-- Property: the edges do not depend on the drawing. In a Hausdorff manifold the edges of a graph
are the images of the cores of the ribbons of any drawing of it, with their colours. -/
theorem isEdge_graph_iff [T2Space M] (P : InManifold.Drawing C o) (e : Set M) (X : C) :
    P.graph.IsEdge e X ↔ ∃ ρ, P.edge ρ = e ∧ P.diagram.colouring.ribbon ρ = X :=
  P.isEdge_iff

/-- Property. Every coloured point of a graph lies on an edge, every point of an edge is a
coloured point of its colour, and two edges of a drawing have no point in common. -/
theorem edge_partition (P : InManifold.Drawing C o) :
    (∀ z ∈ P.graph.strands, ∃ ρ, z.1 ∈ P.edge ρ ∧ z.2.2.2 = P.diagram.colouring.ribbon ρ) ∧
      (∀ ρ, ∀ x ∈ P.edge ρ,
        ∃ z ∈ P.graph.strands, z.1 = x ∧ z.2.2.2 = P.diagram.colouring.ribbon ρ) ∧
      ∀ ρ σ, ∀ x ∈ P.edge ρ, x ∈ P.edge σ → ρ = σ :=
  ⟨fun _ hz => P.exists_mem_edge_of_mem_strands hz,
    fun ρ _ hx => (P.isEdge ρ).exists_mem_strands hx, fun _ _ _ h h' => P.eq_of_mem_edge h h'⟩

/-- Property. A meridian of one edge does not link the other edges: it is homotopic to a constant
curve in the complement of each of them. -/
theorem nullhomotopic_of_isMeridian (P : InManifold.Drawing C o)
    {ρ σ : Fin P.diagram.graph.ribbons} (hρσ : ρ ≠ σ) {μ : C(Circle, ↥(P.graph.support)ᶜ)}
    (h : P.graph.IsMeridian (P.edge σ) μ) :
    ((⟨Set.inclusion (compl_subset_compl.2 (P.isEdge ρ).subset_support),
      continuous_inclusion (compl_subset_compl.2 (P.isEdge ρ).subset_support)⟩ :
        C(↥(P.graph.support)ᶜ, ↥(P.edge ρ)ᶜ)).comp μ).Nullhomotopic :=
  P.nullhomotopic_of_isMeridian hρσ h

/-- Value. Every meridian of the round annulus in the 3-sphere winds once around it, in the
positive sense when the annulus is directed counterclockwise and in the negative sense when it is
directed clockwise: in the fundamental group of the complement of the great circle, identified
with the integers, the class of a meridian is `1` or `-1`, by the right-hand rule.  This holds
for the boundary of every embedded disc that the annulus crosses once, not only for flat
discs. -/
theorem winding_of_isMeridian (X : C) (d : Bool) (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ) :
    Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) =
      Multiplicative.ofAdd (if d then (1 : ℤ) else -1) :=
  groupEquivOfEq_circleLoop_of_isMeridian X d e μ hμ

/-- Value. The strand of the round annulus in the 3-sphere runs once along the great circle
`t ↦ (cos t, sin t, 0, 0)`, the knot `Knot.SphereTube.greatCircle`, in the direction of the knot:
its point of parameter `s` is the point of parameter `2π s` of the knot. -/
theorem roundChart_roundStrand (s : ℝ) :
    roundChart (roundStrand s) = Knot.SphereTube.greatCircle 0 (2 * Real.pi * s) :=
  roundChart_roundStrand_eq_greatCircle s

/-- Link with the meridians of knots. A loop in the complement of the great circle that runs
along a meridian of the round annulus is a meridian of the great circle in the sense of knot
theory, `Knot.Link.IsMeridian`, exactly when the annulus is directed counterclockwise, that is,
in the direction of the great circle: the two notions orient the meridian by the same rule. -/
theorem isMeridian_greatCircle_iff_of_isMeridian (X : C) (d : Bool)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ)
    {x : Knot.SphereTube.greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s, ((γ s : Knot.SphereTube.greatCircle.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = FundamentalGroup.circleLoop μ s) :
    Knot.SphereTube.greatCircle.IsMeridian 0
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ↔ d = true :=
  RibbonGraphB.isMeridian_greatCircle_iff_of_isMeridian X d e μ hμ γ hγ

/-- Non-example. The empty ribbon graph of a manifold has no meridian: a meridian bounds a disc
that a ribbon of the graph crosses. -/
theorem not_isMeridian_void (o : Manifold.Orientation I M) (e : Set M)
    (μ : C(Circle, ↥((InManifold.void o : InManifold C o).support)ᶜ)) :
    ¬ (InManifold.void o : InManifold C o).IsMeridian e μ :=
  InManifold.not_isMeridian_of_strands_eq_empty rfl e μ

/-- Non-example. A constant closed curve is not a meridian of the round annulus. -/
theorem not_isMeridian_const (X : C) (d : Bool)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (c : ↥((roundGraph X d).support)ᶜ) :
    ¬ (roundGraph X d).IsMeridian e (ContinuousMap.const Circle c) :=
  RibbonGraphB.not_isMeridian_const X d e c

/-- Non-example. A meridian of the round annulus run backwards is not a meridian: the orientation
of a meridian is part of the notion. -/
theorem not_isMeridian_of_inv (X : C) (d : Bool)
    (e e' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ μ' : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ)
    (hμ' : ∀ z, μ' z = μ z⁻¹) : ¬ (roundGraph X d).IsMeridian e' μ' :=
  RibbonGraphB.not_isMeridian_of_inv X d e e' μ μ' hμ hμ'

/-- Property. The meridians of the round annulus are homologous: every class of the first
cohomology of the complement, with any coefficients, takes the same value on any two meridians. -/
theorem evalLoop_eq_of_isMeridian (X : C) (d : Bool) {G : Type*} [AddCommGroup G]
    (w : singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ G 1)
    (e e' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ μ' : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ)
    (hμ' : (roundGraph X d).IsMeridian e' μ') :
    singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w =
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ') w :=
  evalLoop_circleLoop_eq_of_isMeridian X d w e e' μ μ' hμ hμ'

/-- Value. The class of the first cohomology of the complement of the round annulus which takes
the value `a` on a loop winding once around the great circle takes the value `a` on every meridian
of the annulus directed counterclockwise, and `-a` on every meridian of the annulus directed
clockwise. -/
theorem evalLoop_roundClass_of_isMeridian (X : C) (d : Bool) {G : Type*} [AddCommGroup G] (a : G)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (μ : C(Circle, ↥((roundGraph X d).support)ᶜ))
    (hμ : (roundGraph X d).IsMeridian e μ) :
    singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) (roundClass X d G a) =
      (if d then (1 : ℤ) else -1) • a :=
  RibbonGraphB.evalLoop_roundClass_of_isMeridian X d a e μ hμ

/-- Property. A meridian of the round annulus is a smooth closed curve: as a function of the angle
it is infinitely differentiable, the disc that it bounds being smoothly embedded. -/
theorem contMDiff_of_isMeridian (X : C) (d : Bool)
    (e : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (μ : C(Circle, ↥((roundGraph X d).support)ᶜ)) (hμ : (roundGraph X d).IsMeridian e μ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ =>
      (μ (Circle.exp t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨N, β, -, hsub, hsm, -, -, -, -, hval⟩ := hμ
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun t : ℝ => (Real.cos t, Real.sin t, (0 : ℝ)) :=
    (Real.contDiff_cos.prodMk (Real.contDiff_sin.prodMk contDiff_const)).contMDiff
  have hN : ∀ t : ℝ, (Real.cos t, Real.sin t, (0 : ℝ)) ∈ N := fun t => by
    have h := hsub (Circle.exp t : ℂ) (by simp)
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h
  refine ContMDiff.congr (hsm.comp_contMDiff hc hN) fun t => ?_
  rw [hval]
  simp [Function.comp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end RibbonGraphB.MeridianSanity
