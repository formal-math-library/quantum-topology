/-
Tests for ribbon graphs in an oriented 3-manifold.
-/
import Canon.RibbonGraph.InManifold
import Canon.Lemmas.CGP.ClosedGraphEmbedding
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.Lemmas.RibbonGraph.Dumbbell
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.RoughSpaceShear
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.RibbonGraph.Theta
import Canon.Lemmas.Skein.RelativeRibbon.Closed
import Canon.Lemmas.Skein.RelativeRibbon.Slab

/-!
# Tests for `RibbonGraphB.InManifold` and `RibbonGraphB.InManifold.support`

A ribbon graph of a manifold is a figure of the manifold: its points, its ribbons as coloured
points with a tangent vector and a framing vector, and its coupons as coloured squares.  The
first example is the unknot of the 3-sphere: the round annulus of the cube,
`RibbonGraphB.Diagram.roundAnnulus X d`, read through the chart `RibbonGraphB.roundChart` of the
3-sphere, the inverse stereographic projection after a similarity.  Its points are those of a
great circle, its tangent vectors are the positive multiples of the velocity of the great circle
in the direction `d`, and its colour is `X`; the two directions give two graphs with the same
points.  The same graph is drawn by the chart restricted to the open cube: a graph does not
remember how it is drawn.  An example with coupons is the graph with two vertices and one edge:
two coupons joined by a ribbon, `RibbonGraphB.Diagram.dumbbell`, read through the inverse
stereographic projection.  An example with trivalent vertices is the theta graph: two coupons
joined by three ribbons, `RibbonGraphB.Diagram.theta`, each coupon with three legs.

In space `ℝ³`, with its standard orientation, every closed diagram of the cube is a ribbon
graph, drawn by the identity; the round annulus is the unknot of space.  A graph of the cube with
one incoming and one outgoing end, a (1,1)-ribbon graph, has free ends; its closure is a ribbon
graph of space with a ribbon of the colour of the ends, and the closure of the vertical strand is
an unknot.

A point, an open ball and a set of points without ribbons are not ribbon graphs, and an
embedding that reverses the orientation draws none.

Graphs whose ribbons begin or end on the boundary of the manifold are the terms of
`RibbonSkein.RelativeGraph`: a ribbon graph is such a graph without ends, in a manifold with or
without boundary, and a (1,1)-ribbon graph of the cube is one of the slab `ℝ² × [0, 1]`, with
an end on each plane.

The coupons of two graphs are compared up to a change of parametrisation of the unit square
that keeps the two bases and their direction (`RibbonGraphB.IsSameCoupon`): a reparametrised
square is the same coupon, a square turned upside down or seen from behind is not.
-/

namespace RibbonGraphB.InManifoldSanity

universe v u

open CategoryTheory MonoidalCategory Set Metric Module
open scoped Manifold ContDiff Topology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Examples -/

/-- Example. The round annulus of the cube, read through the chart `RibbonGraphB.roundChart`, is
a ribbon graph of the 3-sphere with its standard orientation: its set of points is the great
circle on which the last two coordinates vanish, and its ribbons and coupons are the image of the
figure of the annulus. -/
theorem exists_inManifold_roundAnnulus (X : C) (d : Bool) :
    ∃ T : InManifold C (Manifold.sphereOrientation 3),
      T.support = Sphere3.greatCircle ∧
        T.figure = Figure.image (𝓡 3) roundChart (Diagram.roundAnnulus X d).figure :=
  ⟨roundGraph X d, roundGraph_support X d, rfl⟩

/-- Example: two drawings, one graph. The round annulus drawn by the chart
`RibbonGraphB.roundChart` on the whole of space and the round annulus drawn by the restriction
of this chart to the open cube are two drawings, with different domains, of the same ribbon
graph of the 3-sphere. -/
theorem exists_inManifold_roundAnnulus_cube (X : C) (d : Bool) :
    ∃ P P' : InManifold.Drawing C (Manifold.sphereOrientation 3),
      P.diagram = Diagram.roundAnnulus X d ∧ P'.diagram = Diagram.roundAnnulus X d ∧
        P.chart = roundChart ∧ P'.chart = roundChart ∧ P.nhd = univ ∧ P'.nhd = openCube ∧
        P.graph = P'.graph :=
  ⟨roundDrawing X d, roundDrawingCube X d, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Value. The coloured points of the unknot `RibbonGraphB.roundGraph X d`: each is a point
`(cos 2πs, sin 2πs, 0, 0)` of the great circle, with the colour `X` and with a tangent vector
which, read in `ℝ⁴`, is a positive multiple of the velocity `(-sin 2πs, cos 2πs, 0, 0)` of the
great circle when `d` is the direction of the parametrization, and a negative multiple
otherwise. -/
theorem roundGraph_strands (X : C) (d : Bool)
    {z : Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ (roundGraph X d).strands) :
    ∃ s κ : ℝ, 0 < κ ∧
      (z.1 : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] ∧
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          z.1 z.2.1 =
        (κ * outward d) • (!₂[-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s), 0, 0] :
          EuclideanSpace ℝ (Fin 4)) ∧
      z.2.2.2 = X :=
  exists_coords_of_mem_strands_roundGraph X d hz

/-- Value. The unknot has a coloured point. -/
theorem roundGraph_strands_nonempty (X : C) (d : Bool) : (roundGraph X d).strands.Nonempty :=
  ⟨_, (roundDrawing X d).mem_strands_graph_iff.2
    ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩⟩

/-- Property. The direction is part of a ribbon graph: the unknot directed as its
parametrization and the unknot directed against it are two ribbon graphs of the 3-sphere, with
the same points, whatever their colours. -/
theorem roundGraph_true_ne_false (X Y : C) :
    (roundGraph X true).support = (roundGraph Y false).support ∧
      roundGraph X true ≠ roundGraph Y false := by
  refine ⟨(roundGraph_support X true).trans (roundGraph_support Y false).symm, fun h => ?_⟩
  obtain ⟨z, hz⟩ := roundGraph_strands_nonempty X true
  have hz' : z ∈ (roundGraph Y false).strands := h ▸ hz
  obtain ⟨s, κ, hκ, h0, hτ, -⟩ := roundGraph_strands X true hz
  obtain ⟨s', κ', hκ', h0', hτ', -⟩ := roundGraph_strands Y false hz'
  rw [h0'] at h0
  have hc : Real.cos (2 * Real.pi * s') = Real.cos (2 * Real.pi * s) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h0
  have hs : Real.sin (2 * Real.pi * s') = Real.sin (2 * Real.pi * s) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h0
  rw [hτ', hc, hs] at hτ
  have e0 : κ' * outward false * -Real.sin (2 * Real.pi * s) =
      κ * outward true * -Real.sin (2 * Real.pi * s) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hτ
  have e1 : κ' * outward false * Real.cos (2 * Real.pi * s) =
      κ * outward true * Real.cos (2 * Real.pi * s) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hτ
  simp only [outward, Bool.false_eq_true, if_false, if_true] at e0 e1
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e2 : (κ + κ') * Real.sin (2 * Real.pi * s) = 0 := by linarith
  have e3 : (κ + κ') * Real.cos (2 * Real.pi * s) = 0 := by linarith
  have hne : κ + κ' ≠ 0 := by positivity
  rcases mul_eq_zero.1 e2 with h1 | h1
  · exact hne h1
  · rcases mul_eq_zero.1 e3 with h2 | h2
    · exact hne h2
    · rw [h1, h2] at hsq
      norm_num at hsq

/-- Property. The colour is part of a ribbon graph: two unknots with the same direction are the
same ribbon graph only if they have the same colour. -/
theorem roundGraph_colour_injective (X Y : C) (d : Bool) (h : roundGraph X d = roundGraph Y d) :
    X = Y := by
  obtain ⟨z, hz⟩ := roundGraph_strands_nonempty X d
  have hz' : z ∈ (roundGraph Y d).strands := h ▸ hz
  obtain ⟨s, κ, -, -, -, hX⟩ := roundGraph_strands X d hz
  obtain ⟨s', κ', -, -, -, hY⟩ := roundGraph_strands Y d hz'
  exact hX.symm.trans hY

/-- Example, with coupons. A graph with two vertices and one edge, seen as a ribbon graph with a
coupon at each vertex: two coupons joined by a ribbon, drawn in the cube and read through the
inverse stereographic projection, form a ribbon graph of the 3-sphere.  The corner
`(1 / 2, 1 / 4, 1 / 6)` of the lower coupon and the middle `(1 / 2, 1 / 2, 1 / 2)` of the ribbon
give points of the graph, and the origin of space does not: the points of the graph are those
of its ribbons and those of its coupons. -/
theorem exists_inManifold_dumbbell (ε : Bool) (col : (dumbbellGraph ε).Colouring C) :
    ∃ T : InManifold C (Manifold.sphereOrientation 3),
      T.figure = Figure.image (𝓡 3) (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2])
        (Diagram.dumbbell Boundary.empty_pts Boundary.empty_pts ε col).figure ∧
        (Diagram.dumbbell (C := C) Boundary.empty_pts Boundary.empty_pts ε col).graph.coupons = 2 ∧
        Knot.stereoInv !₂[1 / 2, 1 / 4, 1 / 6] ∈ T.support ∧
        Knot.stereoInv !₂[1 / 2, 1 / 2, 1 / 2] ∈ T.support ∧
        Knot.stereoInv !₂[0, 0, 0] ∉ T.support := by
  refine ⟨sphereGraph (Diagram.dumbbell Boundary.empty_pts Boundary.empty_pts ε col), rfl, rfl,
    ?_, ?_, ?_⟩
  · rw [sphereGraph_support]
    refine ⟨((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 6 : ℝ)), Or.inr (mem_iUnion.2 ⟨(0 : Fin 2),
      ((0 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩), rfl⟩
    show Diagram.dumbbellPlaque 0 ((0 : ℝ), (0 : ℝ)) = _
    rw [Diagram.dumbbellPlaque_apply]
    norm_num
  · rw [sphereGraph_support]
    refine ⟨((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)), Or.inl (mem_iUnion.2 ⟨(0 : Fin 1),
      (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩), rfl⟩
    show Diagram.dumbbellStrand (1 / 2) = _
    rw [Diagram.dumbbellStrand_apply]
    norm_num
  · rw [sphereGraph_support]
    rintro ⟨p, hp, h⟩
    have h0 : p = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      (sphereDrawing (Diagram.dumbbell Boundary.empty_pts Boundary.empty_pts ε col)).injOn_chart
        (mem_univ _) (mem_univ _) h
    have h1 : p.1 = 1 / 2 := by
      rcases hp with hp | hp
      · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hp
        rfl
      · obtain ⟨c, q, -, rfl⟩ := mem_iUnion.1 hp
        rfl
    rw [h0] at h1
    norm_num at h1

/-- Example, a trivalent graph. The theta graph, seen as a ribbon graph with a coupon at each of
its two trivalent vertices: two coupons joined by three ribbons, drawn in the cube and read
through the inverse stereographic projection, form a ribbon graph of the 3-sphere.  Each coupon
has three legs.  The middles `(1 / 2, 3 / 8, 1 / 2)`, `(1 / 2, 1 / 2, 1 / 2)` and
`(1 / 2, 5 / 8, 1 / 2)` of the three ribbons give points of the graph, and the point
`(1 / 2, 7 / 16, 1 / 2)` between two of them does not. -/
theorem exists_inManifold_theta (ε : Fin 3 → Bool) (col : (thetaGraph ε).Colouring C) :
    ∃ T : InManifold C (Manifold.sphereOrientation 3),
      T.figure = Figure.image (𝓡 3) (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2])
        (Diagram.theta Boundary.empty_pts Boundary.empty_pts ε col).figure ∧
        (thetaGraph ε).ribbons = 3 ∧ (thetaGraph ε).coupons = 2 ∧
        (∀ c, ((thetaGraph ε).legs c false).length + ((thetaGraph ε).legs c true).length = 3) ∧
        Knot.stereoInv !₂[1 / 2, 3 / 8, 1 / 2] ∈ T.support ∧
        Knot.stereoInv !₂[1 / 2, 1 / 2, 1 / 2] ∈ T.support ∧
        Knot.stereoInv !₂[1 / 2, 5 / 8, 1 / 2] ∈ T.support ∧
        Knot.stereoInv !₂[1 / 2, 7 / 16, 1 / 2] ∉ T.support := by
  have hmid : ∀ r : Fin 3, Diagram.thetaStrand r (1 / 2) = (1 / 2, Diagram.thetaY r, 1 / 2) := by
    intro r
    rw [Diagram.thetaStrand_apply]
    norm_num
  have hmem : ∀ (r : Fin 3) (y : ℝ), Diagram.thetaY r = y →
      Knot.stereoInv !₂[1 / 2, y, 1 / 2] ∈
        (sphereGraph (Diagram.theta (C := C) Boundary.empty_pts Boundary.empty_pts ε col)).support := by
    intro r y hy
    rw [sphereGraph_support]
    refine ⟨((1 / 2 : ℝ), y, (1 / 2 : ℝ)), Or.inl (mem_iUnion.2 ⟨r, (1 / 2 : ℝ),
      ⟨by norm_num, by norm_num⟩, ?_⟩), rfl⟩
    exact (hmid r).trans (by rw [hy])
  refine ⟨sphereGraph (Diagram.theta Boundary.empty_pts Boundary.empty_pts ε col), rfl, rfl, rfl,
    thetaGraph_length_legs ε, hmem 0 _ (by simp [Diagram.thetaY]), hmem 1 _ (by simp [Diagram.thetaY]),
    hmem 2 _ (by simp [Diagram.thetaY]), ?_⟩
  have key₁ : ∀ (r : Fin 3) (s : ℝ),
      Diagram.thetaStrand r s ≠ ((1 / 2 : ℝ), (7 / 16 : ℝ), (1 / 2 : ℝ)) := by
    intro r s hs
    rw [Diagram.thetaStrand_apply] at hs
    have h2 : Diagram.thetaY r = 7 / 16 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hs
    fin_cases r <;> simp [Diagram.thetaY] at h2 <;> norm_num at h2
  have key₂ : ∀ (c : Fin 2) (q : ℝ × ℝ), q ∈ unitSquare →
      Diagram.dumbbellPlaque c q ≠ ((1 / 2 : ℝ), (7 / 16 : ℝ), (1 / 2 : ℝ)) := by
    intro c q hq hq'
    rw [Diagram.dumbbellPlaque_apply] at hq'
    have h2 : (if c = 0 then (1 / 6 : ℝ) else 2 / 3) + 1 / 6 * q.2 = 1 / 2 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hq'
    have hq2 : 0 ≤ q.2 ∧ q.2 ≤ 1 := hq.2
    split_ifs at h2 <;> linarith [hq2.1, hq2.2]
  rw [sphereGraph_support]
  rintro ⟨p, hp, h⟩
  have h0 : p = ((1 / 2 : ℝ), (7 / 16 : ℝ), (1 / 2 : ℝ)) :=
    (sphereDrawing (Diagram.theta Boundary.empty_pts Boundary.empty_pts ε col)).injOn_chart
      (mem_univ _) (mem_univ _) h
  subst h0
  rcases hp with hp | hp
  · obtain ⟨r, hr⟩ := mem_iUnion.1 hp
    obtain ⟨s, -, hs⟩ := hr
    exact key₁ r s hs
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, hq'⟩ := hc
    exact key₂ c q hq hq'

/-! ### Graphs of space -/

/-- Example. Every closed coloured ribbon diagram of the cube is a ribbon graph of space `ℝ³`
with its standard orientation, drawn by the identity: its points are the points of the diagram,
its coloured points with their tangent and framing vectors are those of the diagram, and its
coupons are the squares of the diagram with their colours, each with all its
parametrisations. -/
theorem exists_inManifold_space (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation),
      T.support = D.support ∧
      T.strands = (fun z => (⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩ : Σ x : ℝ × ℝ × ℝ,
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)) '' D.figure.1 ∧
      ∀ w, w ∈ T.coupons ↔ ∃ w₀ ∈ D.figure.2, w.2 = w₀.2 ∧ IsSameCoupon w₀.1 w.1 := by
  let P : InManifold.Drawing C
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) :=
    InManifold.Drawing.mk D univ id isOpen_univ (subset_univ _) contMDiffOn_id (injOn_id _)
      fun p _ => Manifold.Orientation.preservesAt_id _ p
  refine ⟨P.graph, ?_, ?_, fun w => Iff.rfl⟩
  · rw [InManifold.support_eq_carrier]
    exact image_id _
  · show (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id D.figure).1 = _
    simp only [Figure.image, id_eq, mfderiv_id]
    rfl

/-- Example. The unknot of space: the round annulus coloured by `X`, the horizontal circle of
radius `1/4` around the centre of the cube, is a ribbon graph of `ℝ³`.  Its points are the
points of the circle; its point of parameter `0` carries the velocity of the circle there, taken
in the direction of the annulus, and the vertical framing vector; and all its coloured points
have the colour `X`. -/
theorem exists_inManifold_space_roundAnnulus (X : C) (d : Bool) :
    ∃ T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation),
      T.support = range roundStrand ∧
      (⟨roundStrand 0, outward d • deriv roundStrand 0, (0, 0, 1), X⟩ : Σ x : ℝ × ℝ × ℝ,
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) ∈ T.strands ∧
      ∀ z ∈ T.strands, z.2.2.2 = X := by
  obtain ⟨T, hs, hst, -⟩ := exists_inManifold_space (Diagram.roundAnnulus X d)
  refine ⟨T, hs.trans (Diagram.roundAnnulus_support X d), ?_, ?_⟩
  · rw [hst]
    refine ⟨_, ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
    simp [Diagram.roundAnnulus, annulusGraph]
  · rw [hst]
    rintro z ⟨z₀, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    rfl

/-- Example. The closure of a graph with ends.  A (1,1)-ribbon graph of the cube, an expression
`T` in elementary graphs with one incoming and one outgoing end of colour `V` that is drawn by a
ribbon diagram, has two free ends; its closure `T.closure`, which joins them by an arc, is a
ribbon graph of `ℝ³`, drawn by the identity.  The ribbons of this graph are the framed coloured
points of the figure of the closure, its coupons are the squares of that figure, up to a change
of parametrisation, and it has a ribbon of colour `V`: the edge that is cut to get `T` back. -/
theorem exists_inManifold_space_closure {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (hT : T.IsDrawn) :
    ∃ G : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation),
      G.strands = (fun z => (⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩ : Σ x : ℝ × ℝ × ℝ,
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)) ''
          T.closure.figure.1 ∧
      (∀ w, w ∈ G.coupons ↔ ∃ w₀ ∈ T.closure.figure.2, w.2 = w₀.2 ∧ IsSameCoupon w₀.1 w.1) ∧
      ∃ z ∈ G.strands, z.2.2.2 = V := by
  obtain ⟨D, hD⟩ : ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
    D.figure = T.closure.figure := hT.closure
  obtain ⟨G, -, hst, hc⟩ := exists_inManifold_space D
  rw [hD] at hst hc
  obtain ⟨z, hz, hV⟩ := RibbonDiagramB.strandColours_subset_colours_figure T.closure
    (RibbonDiagramB.mem_strandColours_closure T)
  exact ⟨G, hst, hc, _, hst ▸ mem_image_of_mem _ hz, hV⟩

/-- Example. The unknot of space as a closure: the closure of the vertical strand of colour `X`,
the (1,1)-ribbon graph without crossing and without coupon, is a ribbon graph of `ℝ³` that has a
ribbon, no coupon, and no colour but `X`. -/
theorem exists_inManifold_space_closure_id (X : C) :
    ∃ G : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation),
      G.strands = (fun z => (⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩ : Σ x : ℝ × ℝ × ℝ,
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)) ''
          (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true)) :
            RibbonDiagramB C _ _).closure.figure.1 ∧
      G.strands.Nonempty ∧ G.coupons = ∅ ∧ ∀ z ∈ G.strands, z.2.2.2 = X := by
  obtain ⟨G, hst, hc, z, hz, -⟩ := exists_inManifold_space_closure
    (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true)) : RibbonDiagramB C _ _)
    (RibbonDiagramB.isDrawn_id _)
  refine ⟨G, hst, ⟨z, hz⟩, ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨w₀, hw₀, -⟩ := (hc w).1 hw
    rw [RibbonDiagramB.figure_closure_snd _ (RibbonDiagramB.figure_id_snd _)] at hw₀
    exact hw₀
  · rw [hst]
    rintro _ ⟨z₀, hz₀, rfl⟩
    exact RibbonDiagramB.colours_figure_closure_id_subset X ⟨z₀, hz₀, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Example. Every oriented manifold, of any dimension and also without points, contains the
empty ribbon graph, which has no point, no ribbon and no coupon. -/
theorem exists_inManifold_support_eq_empty (o : Manifold.Orientation I M) :
    ∃ T : InManifold C o, T.support = ∅ ∧ T.strands = ∅ ∧ T.coupons = ∅ :=
  ⟨InManifold.void o, InManifold.void_support o, rfl, rfl⟩

/-- Property. There is one empty ribbon graph: a ribbon graph without points is the empty ribbon
graph. -/
theorem eq_void_of_support_eq_empty (T : InManifold C o) (h : T.support = ∅) :
    T = InManifold.void o :=
  InManifold.eq_of_support_eq_empty h (InManifold.void_support o)

/-- Property. In a manifold with a point the empty ribbon graph is drawn, like every other
ribbon graph: by the empty diagram, whatever the point that gives the embedding its values. -/
theorem graph_void_drawing (o : Manifold.Orientation I M) (x : M) :
    (InManifold.Drawing.void o x : InManifold.Drawing C o).graph = InManifold.void o :=
  InManifold.Drawing.void_graph o x

/-- Property. The manifold without points has no drawing, the embedding of a drawing being a map
of the whole of space, and it has exactly one ribbon graph: the empty one. -/
theorem eq_void_of_isEmpty [IsEmpty M] (T : InManifold C o) :
    IsEmpty (InManifold.Drawing C o) ∧ T = InManifold.void o :=
  ⟨⟨fun P => isEmptyElim (P.chart 0)⟩,
    InManifold.eq_of_support_eq_empty (eq_empty_of_isEmpty _) (InManifold.void_support o)⟩

/-! ### Non-examples -/

/-- Non-example. A point is not a ribbon graph: the set of points of a ribbon graph is never a
single point. -/
theorem support_ne_singleton (T : InManifold C o) (x : M) : T.support ≠ {x} :=
  T.support_ne_singleton x

/-- Non-example. An open ball of space is not a ribbon graph: no ribbon graph of space has the
open unit ball as its set of points, which is not compact. -/
theorem not_exists_inManifold_support_eq_ball :
    ¬ ∃ T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation),
      T.support = ball (0 : ℝ × ℝ × ℝ) 1 := by
  rintro ⟨T, hT⟩
  have hc : IsClosed (ball (0 : ℝ × ℝ × ℝ) 1) := hT ▸ T.isCompact_support.isClosed
  have h1 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ closure (ball (0 : ℝ × ℝ × ℝ) 1) := by
    rw [closure_ball (0 : ℝ × ℝ × ℝ) one_ne_zero, mem_closedBall_zero_iff]
    simp [Prod.norm_def]
  rw [hc.closure_eq, mem_ball_zero_iff] at h1
  simp [Prod.norm_def] at h1

/-- Non-example. A set of points without ribbons and coupons is not a ribbon graph: a ribbon
graph that has a point has a ribbon or a coupon. -/
theorem not_exists_inManifold_strands_eq_empty :
    ¬ ∃ T : InManifold C o, T.support.Nonempty ∧ T.strands = ∅ ∧ T.coupons = ∅ := by
  rintro ⟨T, ⟨x, hx⟩, hs, hc⟩
  rw [T.support_eq_figure, hs, hc] at hx
  simp at hx

/-- Non-example. The chart `RibbonGraphB.roundChart` draws no ribbon graph in the 3-sphere with
the opposite of its standard orientation, on any nonempty domain: the embedding of a drawing
preserves orientation. -/
theorem not_exists_drawing_neg_sphereOrientation :
    ¬ ∃ P : InManifold.Drawing C (-Manifold.sphereOrientation 3),
      P.chart = roundChart ∧ P.nhd.Nonempty := by
  rintro ⟨P, hc, p, hp⟩
  have h := P.preservesAt_chart p hp
  rw [hc] at h
  exact (preserves_roundChart p).not_neg h

/-- Non-example. The embedding of a drawing is smooth: the shear `(x, y, z) ↦ (x + y |y|, y, z)`
of space, an injective map of class `C¹` that preserves orientation, draws no ribbon graph with
all of space as domain. -/
theorem not_exists_drawing_roughSpaceShear :
    ¬ ∃ P : InManifold.Drawing C
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation),
        P.chart = roughSpaceShear ∧ P.nhd = univ := by
  rintro ⟨⟨⟨D, U, f⟩, -, -, hf, -⟩, (rfl : f = roughSpaceShear), (rfl : U = univ)⟩
  exact not_contDiff_roughSpaceShear
    (contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 hf))

/-- Non-example. An embedding does not draw ribbon graphs both for an orientation of the manifold
and for the opposite orientation: two such drawings have disjoint domains. -/
theorem disjoint_nhd_of_chart_eq (P : InManifold.Drawing C o) (P' : InManifold.Drawing C (-o))
    (h : P.chart = P'.chart) : Disjoint P.nhd P'.nhd :=
  P.disjoint_nhd_of_chart_eq P' h

/-! ### Properties -/

/-- Property. A ribbon graph is its figure: two ribbon graphs with the same ribbons and the same
coupons are equal, and in particular have the same points. -/
theorem ext_figure {T T' : InManifold C o} (h : T.figure = T'.figure) : T = T' :=
  InManifold.ext_figure h

/-- Property. The points of a ribbon graph are the points of its ribbons and the points of its
coupons. -/
theorem support_eq_figure (T : InManifold C o) :
    T.support = Sigma.fst '' T.strands ∪ ⋃ w ∈ T.coupons, range w.1 :=
  T.support_eq_figure

/-- Property. The points of a ribbon graph form the set `carrier` that the graph records: all
drawings of a graph have the same image. -/
theorem support_eq_carrier (T : InManifold C o) : T.support = T.carrier :=
  T.support_eq_carrier

/-- Value. The points of the graph of a drawing are the images, under the embedding, of the
points of the diagram: of the cores of its ribbons and of the squares of its coupons. -/
theorem support_graph (P : InManifold.Drawing C o) :
    P.graph.support = P.chart ''
      ((⋃ r, P.diagram.strand r '' Icc 0 1) ∪ ⋃ c, P.diagram.plaque c '' unitSquare) :=
  P.support_graph

/-- Property. Every ribbon graph of a manifold with a point is drawn: it is the graph of a
drawing, the image of a closed ribbon diagram of the cube under an orientation-preserving
embedding of a neighbourhood. -/
theorem exists_graph_eq [Nonempty M] (T : InManifold C o) : ∃ P : InManifold.Drawing C o,
    T.support = P.chart '' P.diagram.support ∧
      T.figure = Figure.image I P.chart P.diagram.figure := by
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  exact ⟨P, P.support_graph, rfl⟩

/-- Property. With a tangent vector of a ribbon come its positive multiples, and with a framing
vector its positive multiples and their sums with multiples of the tangent vector. -/
theorem smul_mem_strands (T : InManifold C o) {x : M} {τ n : TangentSpace I x} {X : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (⟨x, a • τ, b • n + c • a • τ, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈
      T.strands :=
  T.add_framing_mem_strands (T.smul_tangent_mem_strands h ha) hb c

/-- Property. At a point of a ribbon the tangent vector and the framing vector are linearly
independent: the tangent vector does not vanish and the framing is transverse to the ribbon. -/
theorem linearIndependent_of_mem_strands (T : InManifold C o) {x : M} {τ n : TangentSpace I x}
    {X : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    LinearIndependent ℝ ![τ, n] :=
  T.linearIndependent_of_mem_strands h

/-- Property. A point of a ribbon has one colour and one direction: two coloured points of a
ribbon graph at the same point of the manifold have the same colour, and their tangent vectors
are positive multiples of each other.  In particular the opposite of a tangent vector of a
ribbon is not one. -/
theorem eq_of_mem_strands (T : InManifold C o) {x : M} {τ n τ' n' : TangentSpace I x}
    {X X' : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)
    (h' : (⟨x, τ', n', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    X = X' ∧ (∃ t : ℝ, 0 < t ∧ τ' = t • τ) ∧ τ' ≠ -τ := by
  obtain ⟨hX, t, ht, hτ⟩ := T.eq_of_mem_strands h h'
  refine ⟨hX, ⟨t, ht, hτ⟩, fun hneg => ?_⟩
  have h0 : τ ≠ 0 := (T.linearIndependent_of_mem_strands h).ne_zero 0
  have h1 : (t + 1) • τ = 0 := by
    rw [add_smul, one_smul, ← hτ, hneg, neg_add_cancel]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · linarith
  · exact h0 h2

/-- Property. A coupon of a ribbon graph is an embedded square, continuous and injective, and it
comes with all its parametrisations: a square that is the same coupon, with the same colour, is
also a coupon of the graph. -/
theorem coupons_saturated (T : InManifold C o) {w w' : unitSquare → M} {f : Arrow C}
    (h : (w, f) ∈ T.coupons) :
    Function.Injective w ∧ Continuous w ∧ (IsSameCoupon w w' → (w', f) ∈ T.coupons) :=
  ⟨(T.injective_of_mem_coupons h).1, (T.injective_of_mem_coupons h).2,
    T.mem_coupons_of_isSameCoupon h⟩

/-- Property. The set of points of a ribbon graph is compact. -/
theorem isCompact_support (T : InManifold C o) : IsCompact T.support :=
  T.isCompact_support

/-- Property. In a Hausdorff manifold the set of points of a ribbon graph is closed: the
complement of the graph is an open subset of the manifold. -/
theorem isClosed_support [T2Space M] (T : InManifold C o) : IsClosed T.support :=
  T.isCompact_support.isClosed

/-- Property. A manifold in which a ribbon graph has at least one point has dimension three. -/
theorem finrank_eq_three_of_support_nonempty (T : InManifold C o) (h : T.support.Nonempty) :
    finrank ℝ E = 3 :=
  T.finrank_eq_three h

/-- Property. The points of a ribbon graph are interior points of the manifold: a ribbon graph
in this sense is closed, without free ends, and does not meet the boundary. -/
theorem isInteriorPoint_of_mem_support (T : InManifold C o) {x : M} (hx : x ∈ T.support) :
    I.IsInteriorPoint x := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  rw [InManifold.Drawing.support_graph] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hpn : p ∈ P.nhd := P.support_subset_nhd hp
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p :=
    ((P.contMDiffOn_chart p hpn).contMDiffAt (P.isOpen_nhd.mem_nhds hpn)).mdifferentiableAt
      (by simp)
  obtain ⟨B, hB, -⟩ := P.preservesAt_chart p hpn
  refine hd.isInteriorPoint_of_surjective_mfderiv (fun w => ?_)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))
  obtain ⟨v, hv⟩ := B.surjective w
  exact ⟨v, (hB v).symm.trans hv⟩

/-- Property. Through the embedding of a drawing, the points of the graph are exactly the points
of the diagram: a point of the domain of the embedding goes to a point of the graph only if it
is a point of the diagram. -/
theorem chart_mem_support_iff (P : InManifold.Drawing C o) {q : ℝ × ℝ × ℝ} (hq : q ∈ P.nhd) :
    P.chart q ∈ P.graph.support ↔ q ∈ P.diagram.support :=
  P.chart_mem_support_iff hq

/-- Property. The embedding of a drawing is defined on a neighbourhood of the diagram. -/
theorem nhd_mem_nhdsSet (P : InManifold.Drawing C o) : P.nhd ∈ 𝓝ˢ P.diagram.support :=
  P.nhd_mem_nhdsSet

/-- Property. Restricting the embedding of a drawing to a smaller open set that contains the
diagram gives a drawing of the same ribbon graph. -/
theorem restrict_graph (P : InManifold.Drawing C o) (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (hsub : P.diagram.support ⊆ U) (hUP : U ⊆ P.nhd) :
    (P.restrict U hU hsub hUP).nhd = U ∧ (P.restrict U hU hsub hUP).graph = P.graph :=
  ⟨rfl, P.restrict_graph U hU hsub hUP⟩

/-- Property. In a manifold without boundary the embedding of a drawing has an open image: the
graph has a neighbourhood in the manifold that is a copy of a neighbourhood of the diagram. -/
theorem isOpen_image_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {o : Manifold.Orientation 𝓘(ℝ, F) N} (P : InManifold.Drawing C o) :
    IsOpen (P.chart '' P.nhd) :=
  P.isOpen_image_chart

/-- Property. Each ribbon of a drawing is drawn as a smooth curve of the manifold. -/
theorem contMDiffOn_chart_strand (P : InManifold.Drawing C o) (r : Fin P.diagram.graph.ribbons) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s => P.chart (P.diagram.strand r s)) (Icc 0 1) :=
  P.contMDiffOn_chart.comp (P.diagram.strand_contDiff r).contMDiff.contMDiffOn fun _ hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))

/-! ### Maps that carry a graph onto a graph -/

section Carries

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- Property. The identity carries every ribbon graph onto itself. -/
theorem carries_id (T : InManifold C o) : InManifold.Carries id T T :=
  T.carries_id

/-- Property. Squares are compared as coupons, and a coupon of a ribbon graph comes with all its
parametrisations: a map carries a ribbon graph onto another exactly when the ribbons of the
second are the images of the ribbons of the first and the coupons of the second are the squares
`φ ∘ w`, for `w` a coupon of the first, each with the colour of `w`. -/
theorem carries_iff_coupons_eq {φ : M → M'} (T : InManifold C o) (T' : InManifold C o') :
    T.Carries φ T' ↔
      T'.strands = (fun z => ⟨φ z.1, mfderiv I I' φ z.1 z.2.1, mfderiv I I' φ z.1 z.2.2.1,
        z.2.2.2⟩) '' T.strands ∧
      T'.coupons = (fun w => (φ ∘ w.1, w.2)) '' T.coupons :=
  InManifold.carries_iff

/-- Property. A map that carries a ribbon graph of a manifold onto a ribbon graph of another
manifold maps the points of the first onto the points of the second. -/
theorem image_support_of_carries {φ : M → M'} (T : InManifold C o) (T' : InManifold C o')
    (h : T.Carries φ T') : φ '' T.support = T'.support :=
  h.image_support

/-- Property. A map carries a ribbon graph onto at most one ribbon graph. -/
theorem eq_of_carries {φ : M → M'} (T : InManifold C o) (T' T'' : InManifold C o')
    (h : T.Carries φ T') (h' : T.Carries φ T'') : T' = T'' :=
  InManifold.ext_figure (Prod.ext (h.1.trans h'.1.symm)
    ((InManifold.carries_iff.1 h).2.trans (InManifold.carries_iff.1 h').2.symm))

/-- Property. The image of a ribbon graph under an orientation-preserving diffeomorphism is a
ribbon graph, onto which the diffeomorphism carries it; its points are the images of the
points. -/
theorem exists_carries_of_diffeomorph (T : InManifold C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) :
    ∃ T' : InManifold C o', T.Carries ψ T' ∧ T'.support = ψ '' T.support :=
  ⟨T.mapDiffeomorph ψ hψ, T.carries_mapDiffeomorph ψ hψ, T.mapDiffeomorph_support ψ hψ⟩

/-- Property. If a diffeomorphism carries a ribbon graph onto another, its inverse carries the
second onto the first. -/
theorem carries_symm {ψ : M ≃ₘ^∞⟮I, I'⟯ M'} (T : InManifold C o) (T' : InManifold C o')
    (h : T.Carries ψ T') : T'.Carries ψ.symm T :=
  h.symm

end Carries

/-! ### Coupons up to a change of parametrisation -/

/-- The change of parametrisation `(x, y) ↦ (x², y)` of the unit square: it carries each side
onto itself and moves the points of the interior and of the two bases. -/
noncomputable def squareFirst : unitSquare ≃ₜ unitSquare where
  toFun q := ⟨((q : ℝ × ℝ).1 ^ 2, (q : ℝ × ℝ).2),
    ⟨⟨sq_nonneg _, pow_le_one₀ q.2.1.1 q.2.1.2⟩, q.2.2⟩⟩
  invFun q := ⟨(Real.sqrt (q : ℝ × ℝ).1, (q : ℝ × ℝ).2),
    ⟨⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 q.2.1.2⟩, q.2.2⟩⟩
  left_inv q := Subtype.ext (Prod.ext (Real.sqrt_sq q.2.1.1) rfl)
  right_inv q := Subtype.ext (Prod.ext (Real.sq_sqrt q.2.1.1) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The half-turn of the unit square, which exchanges its bottom and top bases. -/
def halfTurn (q : unitSquare) : unitSquare :=
  ⟨(1 - (q : ℝ × ℝ).1, 1 - (q : ℝ × ℝ).2), by
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩⟩ := q
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩⟩

/-- Example. A parametrised square and the same square run through the change of
parametrisation `(x, y) ↦ (x², y)` are the same coupon. -/
theorem isSameCoupon_squareFirst {X : Type*} (w : unitSquare → X) :
    IsSameCoupon w (fun q => w (squareFirst q)) := by
  refine ⟨squareFirst, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun q q' _ _ hle => ?_⟩
  exact pow_le_pow_left₀ q.2.1.1 hle 2

/-- Property. The two parametrised squares of the last example are different when the square is
embedded, at the point `(1 / 2, 0)` of the bottom base: being the same coupon is coarser than
being the same parametrised square. -/
theorem comp_squareFirst_ne {X : Type*} {w : unitSquare → X} (hw : Function.Injective w) :
    (fun q => w (squareFirst q)) ≠ w := by
  intro h
  have hm : ((1 / 2 : ℝ), (0 : ℝ)) ∈ unitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 := congrArg (fun q : unitSquare => (q : ℝ × ℝ).1) (hw (congrFun h ⟨_, hm⟩))
  simp [squareFirst] at h1
  norm_num at h1

/-- Non-example. An embedded square turned upside down is not the same coupon: its bottom base
is the top base of the other. -/
theorem not_isSameCoupon_halfTurn {X : Type*} {w : unitSquare → X}
    (hw : Function.Injective w) :
    ¬ IsSameCoupon w (fun q => w (halfTurn q)) := by
  rintro ⟨ρ, hρ, hb, -⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 : ρ ⟨_, h0⟩ = halfTurn ⟨_, h0⟩ := (hw (hρ ⟨_, h0⟩)).symm
  have h2 := (hb ⟨_, h0⟩).1.2 rfl
  rw [h1] at h2
  simp [halfTurn] at h2

/-- Property. Being the same coupon is reflexive, symmetric and transitive, for squares in any
set; two squares that are the same coupon have the same points, and their images under any map
are the same coupon. -/
theorem isSameCoupon_refl_symm_range {X Y : Type*} {w w' w'' : unitSquare → X} (f : X → Y) :
    IsSameCoupon w w ∧ (IsSameCoupon w w' → IsSameCoupon w' w) ∧
      (IsSameCoupon w w' → IsSameCoupon w' w'' → IsSameCoupon w w'') ∧
      (IsSameCoupon w w' → range w' = range w) ∧
      (IsSameCoupon w w' → IsSameCoupon (f ∘ w) (f ∘ w')) :=
  ⟨IsSameCoupon.refl w, IsSameCoupon.symm, IsSameCoupon.trans, IsSameCoupon.range_eq,
    fun h => h.comp_left f⟩

/-- Property. Two squares that are the same coupon have the same bottom base and the same top
base. -/
theorem image_bases_of_isSameCoupon {X : Type*} {w w' : unitSquare → X} (h : IsSameCoupon w w') :
    w' '' {q | (q : ℝ × ℝ).2 = 0} = w '' {q | (q : ℝ × ℝ).2 = 0} ∧
      w' '' {q | (q : ℝ × ℝ).2 = 1} = w '' {q | (q : ℝ × ℝ).2 = 1} := by
  obtain ⟨ρ, hρ, hb, -⟩ := h
  have key {s : Set unitSquare} (hs : ∀ q, ρ q ∈ s ↔ q ∈ s) : w' '' s = w '' s := by
    rw [show w' = w ∘ ρ from funext hρ, image_comp,
      show ρ '' s = s from (congrArg _ (ext hs).symm).trans (image_preimage_eq s ρ.surjective)]
  exact ⟨key fun q => (hb q).1, key fun q => (hb q).2⟩

/-- The mirror `(x, y) ↦ (1 - x, y)` of the unit square, which keeps each of its two bases and
reverses its direction. -/
def mirror (q : unitSquare) : unitSquare :=
  ⟨(1 - (q : ℝ × ℝ).1, (q : ℝ × ℝ).2), by
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩⟩ := q
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hy⟩⟩

/-- Non-example. An embedded square seen from behind is not the same coupon: its two bases are
the bases of the other, run from right to left. -/
theorem not_isSameCoupon_mirror {X : Type*} {w : unitSquare → X} (hw : Function.Injective w) :
    ¬ IsSameCoupon w (fun q => w (mirror q)) := by
  rintro ⟨ρ, hρ, -, hd⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have e0 : ρ ⟨_, h0⟩ = mirror ⟨_, h0⟩ := (hw (hρ ⟨_, h0⟩)).symm
  have e1 : ρ ⟨_, h1⟩ = mirror ⟨_, h1⟩ := (hw (hρ ⟨_, h1⟩)).symm
  have h := hd ⟨_, h0⟩ ⟨_, h1⟩ rfl (Or.inl rfl) zero_le_one
  rw [e0, e1] at h
  simp [mirror] at h
  norm_num at h

/-- Property. Two coupons of a ribbon graph that have a point in common are the same coupon,
with the same colour: the coupons of a graph are disjoint squares, each known up to its
parametrisations. -/
theorem isSameCoupon_of_mem_coupons (T : InManifold C o) {w w' : unitSquare → M}
    {f f' : Arrow C} (h : (w, f) ∈ T.coupons) (h' : (w', f') ∈ T.coupons)
    (hmeet : (range w ∩ range w').Nonempty) : IsSameCoupon w w' ∧ f = f' := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨w₀, ⟨c, rfl⟩, hf, hs⟩ := h
  obtain ⟨w₁, ⟨c', rfl⟩, hf', hs'⟩ := h'
  obtain ⟨x, ⟨q, rfl⟩, ⟨q', hq'⟩⟩ := hmeet
  obtain ⟨ρ, hρ, -, -⟩ := id hs
  obtain ⟨ρ', hρ', -, -⟩ := id hs'
  have hmem : ∀ (c : Fin P.diagram.graph.coupons) (q : unitSquare),
      P.diagram.plaque c (q : ℝ × ℝ) ∈ P.nhd := fun c q =>
    P.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩))
  have e : P.chart (P.diagram.plaque c' (ρ' q' : ℝ × ℝ)) =
      P.chart (P.diagram.plaque c (ρ q : ℝ × ℝ)) :=
    (hρ' q').symm.trans (hq'.trans (hρ q))
  have hc : c' = c :=
    (P.diagram.plaque_injective c' c _ _ (ρ' q').2 (ρ q).2
      (P.injOn_chart (hmem _ _) (hmem _ _) e)).1
  subst hc
  exact ⟨hs.symm.trans hs', hf.trans hf'.symm⟩

/-- Non-example. A coupon of a ribbon graph seen from behind is not a coupon of the graph: the
square run through the mirror `(x, y) ↦ (1 - x, y)`, with the same colour, has the same points
and the same two bases, run from right to left. -/
theorem not_mem_coupons_mirror (T : InManifold C o) {w : unitSquare → M} {f : Arrow C}
    (h : (w, f) ∈ T.coupons) : ((fun q => w (mirror q)), f) ∉ T.coupons := fun h' =>
  not_isSameCoupon_mirror (T.injective_of_mem_coupons h).1
    (isSameCoupon_of_mem_coupons T h h' ⟨w (mirror (mirror ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one⟩⟩⟩)), ⟨_, rfl⟩, ⟨_, rfl⟩⟩).1

/-! ### Graphs with ends on the boundary of the manifold

The ribbon graphs of an oriented manifold whose ribbons may begin and end on the boundary are
the terms of `RibbonSkein.RelativeGraph`: figures of the manifold of the same kind, drawn by a
ribbon diagram of the cube with ends and an embedding of a part of the slab `ℝ² × [0, 1]`.
Those without ends are the ribbon graphs of this file.  A ribbon diagram of the cube with ends,
such as a (1,1)-ribbon graph, is one of them in the slab. -/

section BoundaryEnds

/-- Link with the graphs with ends on the boundary. In an oriented manifold, with or without
boundary, a ribbon graph is a graph with ends on the boundary (`RibbonSkein.RelativeGraph`)
that has no end, with the same ribbons and coupons, whatever the part `Bin` of the boundary
that is taken as incoming. -/
theorem exists_relativeGraph_of_inManifold (Bin : Set M) (T : InManifold C o) :
    ∃ G : RibbonSkein.RelativeGraph C o Bin ∅ ∅, G.figure = T.figure := by
  obtain ⟨carrier, strands, coupons, ⟨rfl, rfl, rfl⟩ | ⟨P, hc, hf⟩⟩ := T
  · exact ⟨⟨(∅, ∅), Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
  · have hDc : P.diagram.support ⊆ openCube :=
      support_subset_openCube_of_pts_eq_empty P.diagram rfl rfl
    have hsub : P.nhd ∩ openCube ∩ closedSlab ⊆ P.nhd := fun p hp => hp.1.1
    have hopen : IsOpen (P.nhd ∩ openCube) := P.isOpen_nhd.inter isOpen_openCube_space
    have hint : ∀ p ∈ P.nhd, P.chart p ∉ I.boundary M := fun p hp => by
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p :=
        ((P.contMDiffOn_chart p hp).contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
          (by simp)
      obtain ⟨B, hB, -⟩ := P.preservesAt_chart p hp
      have hi : I.IsInteriorPoint (P.chart p) :=
        hd.isInteriorPoint_of_surjective_mfderiv (fun w => by
          obtain ⟨v, hv⟩ := B.surjective w
          exact ⟨v, (hB v).symm.trans hv⟩)
          (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))
      exact fun hb => (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi hb
    refine ⟨⟨(strands, coupons), Or.inr ⟨Boundary.empty, Boundary.empty, P.diagram,
      P.nhd ∩ openCube, P.chart,
      ⟨hopen, P.contMDiffOn_chart.mono hsub, P.injOn_chart.mono hsub, fun p hp => ?_,
        fun p hp _ => P.preservesAt_chart p hp.1.1, fun p hp => ?_⟩,
      subset_inter P.support_subset_nhd hDc, fun a ha => absurd ha (notMem_empty a),
      fun a ha => absurd ha (notMem_empty a), (image_empty _).symm, (image_empty _).symm, ?_⟩⟩,
      rfl⟩
    · rw [mfderivWithin_of_mem_nhds (inter_closedSlab_mem_nhds hopen hp.1 hp.1.2)]
      obtain ⟨A, hA, -⟩ := P.preservesAt_chart p hp.1.1
      have hfun : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p) = ⇑A := funext fun v => (hA v).symm
      rw [hfun]
      exact A.bijective
    · have h0 : p.2.2 ∈ Ioo (0 : ℝ) 1 := hp.1.2.2
      have hb := hint p hp.1.1
      exact ⟨⟨fun h => absurd h.1 hb, fun h => absurd h h0.1.ne'⟩,
        ⟨fun h => absurd h.1 hb, fun h => absurd h h0.2.ne⟩⟩
    · rw [← hf]
      exact (Figure.imageWithin_eq_image P.chart fun z hz =>
        inter_closedSlab_mem_nhds hopen
          ⟨P.support_subset_nhd (P.diagram.fst_mem_support_of_mem_figure hz),
            hDc (P.diagram.fst_mem_support_of_mem_figure hz)⟩
          (hDc (P.diagram.fst_mem_support_of_mem_figure hz))).symm

/-- Link with the graphs with ends on the boundary, conversely. A graph with ends on the
boundary that has no end is a ribbon graph, with the same ribbons and coupons. -/
theorem exists_inManifold_of_relativeGraph {Bin : Set M}
    (G : RibbonSkein.RelativeGraph C o Bin ∅ ∅) : ∃ T : InManifold C o, T.figure = G.figure :=
  ⟨G.toClosed, rfl⟩

/-- Example with ends: the (1,1)-ribbon graph.  An expression `T` in elementary graphs with one
incoming and one outgoing end of colour `V`, drawn by a ribbon diagram of the cube, is a ribbon
graph with ends of the slab `ℝ² × [0, 1]`: its figure is that of `T`, and its two ends are the
point of the bottom plane and the point of the top plane over the centre of the square, framed
by the first coordinate direction and labelled by `V`.  Its closure is a ribbon graph of space
(`exists_inManifold_space_closure`). -/
theorem exists_relativeGraph_slab {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (hT : T.IsDrawn) :
    ∃ G : RibbonSkein.RelativeGraph C slabOrientation slabBottom
        {⟨slabClamp (1 / 2, 1 / 2, 0), ((1, 0, 0) : ℝ × ℝ × ℝ), V⟩}
        {⟨slabClamp (1 / 2, 1 / 2, 1), ((1, 0, 0) : ℝ × ℝ × ℝ), V⟩},
      G.figure = Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab) T.figure := by
  obtain ⟨D, hD⟩ : ∃ D : Diagram (RibbonDiagramB.point (V, true) : Boundary C)
    (RibbonDiagramB.point (V, true)), D.figure = T.figure := hT
  have hA : ∀ a ∈ (RibbonDiagramB.point (V, true) : Boundary C).pts, a.2.2.2 = true := by
    rintro _ rfl
    rfl
  have key : ∀ X Y : Set (Σ x : SlabSpace, TangentSpace slabModel x × C),
      slabLabels false (RibbonDiagramB.point (V, true)) = X →
      slabLabels true (RibbonDiagramB.point (V, true)) = Y →
      ∃ G : RibbonSkein.RelativeGraph C slabOrientation slabBottom X Y,
        G.figure = Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab) D.figure := by
    rintro _ _ rfl rfl
    exact ⟨RibbonSkein.slabGraph D hA hA, rfl⟩
  rw [← hD]
  exact key _ _ image_singleton image_singleton

end BoundaryEnds

/-! ### Graphs in bordisms

The ribbon graphs of a bordism that end at the marked points of its boundary are the terms of
`CGP.CobordismGraph`.  In a bordism without marked points the two notions have the same
graphs. -/

section Ends

variable {r : ℕ} [NeZero r] {S S' : CGP.DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- Link with the graphs that end on the boundary. A ribbon graph of the oriented manifold of a
bordism between two decorated surfaces without marked points is a ribbon graph of the bordism
(`CGP.CobordismGraph`): there is one with the same points and, up to the parametrisations of the
coupons, the same ribbons and coupons. -/
theorem exists_cobordismGraph_of_inManifold (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) W.orientation) :
    ∃ T' : CGP.CobordismGraph (S := S) (S' := S') W,
      T'.support = T.support ∧ T'.figure.IsSame T.figure :=
  CGP.CobordismGraph.exists_of_inManifold hS hS' T

/-- Link with the graphs that end on the boundary, for drawings. A drawing of a ribbon graph in
the oriented manifold of a bordism between two decorated surfaces without marked points draws a
ribbon graph of the bordism (`CGP.CobordismGraph`), with the same figure of its diagram, the same
domain of its embedding, the same embedding and the same points. -/
theorem exists_cobordismGraph_of_drawing (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (P : InManifold.Drawing (QuantumGroup.UnrolledSl2.WeightModuleB r) W.orientation) :
    ∃ T' : CGP.CobordismGraph (S := S) (S' := S') W,
      T'.support = P.graph.support ∧ T'.diagram.figure = P.diagram.figure ∧ T'.nhd = P.nhd ∧
        ∀ h, T'.chart h = P.chart :=
  CGP.CobordismGraph.exists_of_drawing_chart hS hS' P

/-- Link with the graphs that end on the boundary, conversely. A ribbon graph of a bordism
between two decorated surfaces without marked points (`CGP.CobordismGraph`) has no free end, and
it is a ribbon graph of the oriented manifold of the bordism: there is one with the same points
and, up to the parametrisations of the coupons, the same ribbons and coupons.  This includes the
empty bordism, whose only graph in either sense is the empty one. -/
theorem exists_inManifold_of_cobordismGraph (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : CGP.CobordismGraph (S := S) (S' := S') W) :
    (T.bottom = Boundary.empty ∧ T.top = Boundary.empty) ∧
      ∃ T' : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) W.orientation,
        T'.support = T.support ∧ T.figure.IsSame T'.figure :=
  ⟨⟨CGP.CobordismGraph.bottom_eq_empty hS T, CGP.CobordismGraph.top_eq_empty hS' T⟩,
    CGP.CobordismGraph.exists_inManifold hS hS' T⟩

end Ends

end RibbonGraphB.InManifoldSanity
