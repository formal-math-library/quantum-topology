/-
Tests and examples for the skein module of a ribbon category.
-/
import Canon.Skein.Module.RibbonCoefficients
import Canon.Lemmas.RibbonGraph.BentLeg
import Canon.Lemmas.Skein.RibbonSkein.Components
import Canon.Lemmas.Skein.RibbonSkein.CouponForm
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.Lemmas.Skein.RibbonSkein.Framing
import Canon.Lemmas.Skein.RibbonSkein.Instance
import Canon.Lemmas.Skein.RibbonSkein.IsotopyOrientation
import Canon.Lemmas.Skein.RibbonSkein.Kauffman
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.Lemmas.Skein.RibbonSkein.Sphere
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.SkeinRelations
import Canon.Lemmas.RibbonGraph.FoldedCube
import Canon.Lemmas.RibbonGraph.RoughSpaceShear
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.VecTrace

/-!
# Tests for the skein module of a ribbon category

* Ribbon graphs.  In space `ℝ × ℝ × ℝ`, with its standard orientation, the unknot coloured by an
  object and a coupon without legs coloured by an endomorphism of the unit object are ribbon graphs;
  every graph of a manifold with a point is the image of a closed diagram of the cube under an
  orientation-preserving embedding, and every graph is compact and lies in the interior of the
  manifold; a point is not a graph; ribbons are framed, with one colour and one direction at each
  point, and coupons are embedded squares; every oriented manifold has the empty graph, the one
  graph without points, and a manifold without points or of a dimension other than three has no
  other.  Ribbon graphs need not lie in a ball: two unknots in two disjoint copies of space form a
  ribbon graph contained in no coordinate cube.
* Isotopy.  It is an equivalence relation containing the ambient isotopies, whose image
  condition is the notion `RibbonGraphB.InManifold.Carries`; a graph of space is
  isotopic to its translates, which are other graphs; isotopic graphs have ribbons and coupons
  of the same colours, and one has a point exactly when the other has one, so the unknot and a
  coupon are not isotopic to the empty graph, and unknots or coupons of different colours are
  not isotopic.  Isotopy is wider than ambient isotopy: the closure of a coupon with a straight
  leg is isotopic, through ribbon graphs, to the one with a bent leg, and no diffeomorphism of
  space carries one onto the other.  An ambient isotopy moves every point within its path
  component, so isotopy is finer than diffeomorphism: in two disjoint copies of space the unknot
  of one copy is not isotopic to its image under the exchange of the copies.  Every stage of an
  ambient isotopy of space keeps the orientation, so that no ambient isotopy ends at the
  reflection of space in the origin.  An ambient isotopy carries framings and directions: the stationary
  family joins a graph to itself only, and not two annuli on one circle that differ in framing
  or direction.
* Oriented coordinate cubes.  The identity and the translations of space are such cubes; a
  mirror image is not; there are none outside dimension three, and none for the reversed
  orientation.  The folded cube `(x, y, z) ↦ (eˣ cos 4πy, eˣ sin 4πy, z)`, a smooth map of space
  that keeps the orientation at every point, is not one: it is not injective on the closed cube.
* Instances of the skein relation.  For a ribbon structure, closed expressions drawn in the unit
  cube of space form an instance as soon as their evaluations have the linear combination zero:
  the unknot against the empty graph, and the empty graph alone with a coefficient that kills
  the identity of the unit object, but with no other.  The graphs of an instance have the same
  points outside the cube and the points of their diagrams inside it, so the empty graph and a
  coupon do not form an instance with two empty diagrams, whatever the coefficients.  The
  pieces of an instance form an element of the skein relations between the two rows, and
  conversely.  The twist of an instance is a ribbon structure: for any other automorphism of
  the identity functor there is no instance.  The cube of an instance is embedded: in the folded
  cube there is no instance, whatever the graphs, the coefficients and the diagrams.  Outside the
  cube the graphs have the same framings and directions as well: the two framings, or the two
  directions, of an annulus form no instance in a cube far from it.
* The module.  The classes of the graphs span it, isotopic graphs have the same class, every
  instance of the relation holds, and the module is universal for these properties.  In space
  the class of a coupon without legs is additive and homogeneous in its colour, the coupon
  coloured by the identity is the empty graph, two coupons one above the other are the coupon
  of the composite, and the unknot coloured by `X` is `d` times the empty graph when its
  evaluation is `d` times the identity: for a vector space `d` is its dimension.  Outside
  dimension three, and for the manifold without points, the module is free of rank one on the
  empty graph.  When the twist is not a ribbon structure there are no relations, the module is
  free on the isotopy classes, and the unknot is not a multiple of the empty graph.
* Local relations.  In an oriented coordinate cube of any oriented manifold, graphs drawn by
  stacks `A ≫ D i ≫ B` of three expressions form an instance of the skein relation in the slab
  where the middle pieces are drawn, their ribbons crossing its bottom and its top; so every
  linear relation between the evaluations of the `D i` holds between the classes of the graphs.
  In particular a full twist of the ribbons of a row multiplies the class by the scalar of the
  twist, a crossing followed by its inverse can be removed, and a piece of a graph may be
  replaced by the coupon of its evaluation.
* Numbers.  For the pointed category of the bicharacter `2^(xy)` on `ℤ/4` over `ℤ/5` the unknot
  of degree `1` is `4` times the empty graph and a full twist is the factor `3`.  For a pointed
  category over `ℤ/2` the class of the empty graph is not zero, in any oriented manifold: a
  linear form on the skein module takes the value `1` on it.  For the trivial bicharacter on
  `ℤ` over `ℚ` the automorphism with the scalars `2 ^ n` is a twist and not a ribbon structure,
  and for it the unknot of degree `1` is not a multiple of the empty graph.
* Quantum `sl₂`.  For the category generated by the fundamental module at `q = s ^ 2`, the
  relations of the Kauffman bracket skein module with `A = s` hold in the skein module of every
  oriented manifold, between graphs that differ in a cube: a crossing is `s` times the parallel
  strands plus `s⁻¹` times the cap followed by the cup, and a small loop is the factor
  `-s² - s⁻²`; a full twist of a strand is the factor `s³`.
* The 3-sphere.  The inverse stereographic projection is an oriented coordinate cube of this
  closed oriented 3-manifold; the unknot drawn through it is not isotopic to the empty graph,
  and in the skein module it is `d` times the empty graph, `d` the evaluation of the unknot:
  the dimension, for a vector space.
* Diffeomorphisms.  An orientation-preserving diffeomorphism induces a linear equivalence of
  skein modules which carries the class of a graph to the class of its image.
-/

namespace RibbonSkein.RibbonCoefficientsSanity

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-! ### Abbreviations -/

/-- The expression without strands: the empty diagram. -/
noncomputable abbrev emptyDiagram :
    RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  RibbonDiagramB.id FreeMonoidalCategory.unit

/-- The closure of a strand of colour `X` directed upwards: a diagram of the unknot. -/
noncomputable abbrev unknotDiagram (X : V) :
    RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure

/-- A coupon without legs, coloured by an endomorphism of the unit object. -/
noncomputable abbrev couponDiagram (f : 𝟙_ V ⟶ 𝟙_ V) :
    RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit f

/-- The empty ribbon graph of space. -/
noncomputable abbrev emptyGraph : InManifold V spaceManifoldOrientation :=
  drawnGraph emptyDiagram (RibbonDiagramB.isDrawn_id _)

/-- The unknot of space coloured by `X`. -/
noncomputable abbrev unknot (X : V) : InManifold V spaceManifoldOrientation :=
  drawnGraph (unknotDiagram X) (RibbonDiagramB.isDrawn_closure_id X)

/-- The ribbon graph of space which is one coupon without legs, coloured by `f`. -/
noncomputable abbrev couponGraph (f : 𝟙_ V ⟶ 𝟙_ V) :
    InManifold V spaceManifoldOrientation :=
  drawnGraph (couponDiagram f) (isDrawn_coupon_unit f)

/-! ### Ribbon graphs -/

/-- Example. The empty graph of space has no point. -/
theorem support_emptyGraph :
    (emptyGraph : InManifold V spaceManifoldOrientation).support = ∅ :=
  support_drawnGraph_id_unit

/-- Example. The coupon without legs coloured by `f` is a ribbon graph of space: its points are
those of the rectangle `{1 / 2} × [1 / 4, 3 / 4] × [1 / 3, 2 / 3]`. -/
theorem support_couponGraph (f : 𝟙_ V ⟶ 𝟙_ V) :
    (couponGraph f).support = {p : ℝ × ℝ × ℝ | p.1 = 1 / 2 ∧ p.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      p.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)} :=
  support_drawnGraph_coupon_unit f

/-- Example. The coupon without legs coloured by `f` has no ribbon, and its coupons all have the
colour `f`. -/
theorem couponColours_couponGraph (f : 𝟙_ V ⟶ 𝟙_ V) :
    ManifoldFigure.colours (couponGraph f).figure = ∅ ∧
      ManifoldFigure.couponColours (couponGraph f).figure = {Arrow.mk f} := by
  rw [figure_drawnGraph, ManifoldFigure.colours_image, ManifoldFigure.couponColours_image,
    figure_coupon_unit]
  refine ⟨eq_empty_of_forall_notMem ?_, ?_⟩
  · rintro X ⟨z, hz, -⟩
    exact hz
  · ext a
    simp only [mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
    exact eq_comm

/-- Example. The unknot of space coloured by `X` is a ribbon graph with a point, all of whose
ribbons have the colour `X`. -/
theorem colours_unknot (X : V) : ManifoldFigure.colours (unknot X).figure = {X} := by
  rw [figure_drawnGraph, ManifoldFigure.colours_image]
  refine Subset.antisymm (RibbonDiagramB.colours_figure_closure_id_subset X) ?_
  rintro _ rfl
  exact RibbonDiagramB.strandColours_subset_colours_figure _
    (RibbonDiagramB.mem_strandColours_closure _)

/-- Example. The unknot has a point. -/
theorem support_unknot_nonempty (X : V) : (unknot X).support.Nonempty := by
  have h : X ∈ ManifoldFigure.colours (unknot X).figure := by
    rw [colours_unknot]
    rfl
  obtain ⟨z, hz, -⟩ := h
  rw [EmbeddedRibbonGraph.support_eq_points]
  exact ⟨z.1, Or.inl ⟨z, hz, rfl⟩⟩

/-- Example. A ribbon graph that lies in no ball.  In the disjoint union of two copies of space
two unknots, one in each copy, form one ribbon graph: it has a point in each copy, and its set
of points is contained in no image of the cube under an oriented coordinate cube. -/
theorem exists_not_support_subset_cube (X Y : V) :
    ∃ T : InManifold V (spaceManifoldOrientation.sum spaceManifoldOrientation),
      (∃ a, Sum.inl a ∈ T.support) ∧ (∃ b, Sum.inr b ∈ T.support) ∧
        ∀ β, IsOrientedCube (spaceManifoldOrientation.sum spaceManifoldOrientation) β →
          ¬ T.support ⊆ β '' Icc 0 1 := by
  have hX := support_unknot_nonempty X
  have hY := support_unknot_nonempty Y
  rw [support_drawnGraph] at hX hY
  refine ⟨twoCopiesGraph (unknotDiagram X) (unknotDiagram Y), ?_, ?_, fun β hβ =>
    not_support_twoCopiesGraph_subset_image _ _ hX hY hβ⟩
  · obtain ⟨a, ha⟩ := hX
    refine ⟨squeeze false a, ?_⟩
    rw [support_twoCopiesGraph]
    exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ ha))
  · obtain ⟨b, hb⟩ := hY
    refine ⟨squeeze true b, ?_⟩
    rw [support_twoCopiesGraph]
    exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ hb))

/-- Test. In a manifold whose dimension is not three every ribbon graph is empty. -/
theorem support_eq_empty_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (T : InManifold V o) : T.support = ∅ :=
  skeinModule.support_eq_empty_of_finrank_ne h T

/-- Example. The empty ribbon graph, which every oriented manifold has, has no point, no ribbon
and no coupon. -/
theorem exists_support_eq_empty (o : Manifold.Orientation I M) :
    ∃ T : InManifold V o, T.support = ∅ ∧ T.figure = (∅, ∅) :=
  ⟨InManifold.void o, InManifold.void_support o, rfl⟩

/-- Test. The manifold without points has exactly one ribbon graph, the empty one. -/
theorem eq_void_of_isEmpty [IsEmpty M] (T : InManifold V o) : T = InManifold.void o :=
  InManifold.eq_of_support_eq_empty (eq_empty_of_isEmpty _) (InManifold.void_support o)

/-- Test. There is one ribbon graph without points: two graphs without points are equal. -/
theorem eq_of_support_eq_empty {T T' : InManifold V o} (h : T.support = ∅)
    (h' : T'.support = ∅) : T = T' :=
  InManifold.eq_of_support_eq_empty h h'

/-- Test. Every ribbon graph of a manifold with a point is drawn: it is the image of a closed
ribbon diagram of the cube under an orientation-preserving embedding of a neighbourhood of the
diagram. -/
theorem exists_drawing_graph_eq [Nonempty M] (T : InManifold V o) :
    ∃ P : InManifold.Drawing V o, P.graph = T :=
  InManifold.exists_graph_eq T

/-- Test. The set of points of a ribbon graph is compact. -/
theorem isCompact_support (T : InManifold V o) : IsCompact T.support :=
  InManifold.isCompact_support T

/-- Test. The points of a ribbon graph are interior points of the manifold: a ribbon graph does
not meet the boundary. -/
theorem isInteriorPoint_of_mem_support (T : InManifold V o) {x : M}
    (hx : x ∈ T.support) : I.IsInteriorPoint x := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨P, rfl⟩ := InManifold.exists_graph_eq T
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

/-- Non-example. A point is not a ribbon graph: no ribbon graph has a single point as its set of
points. -/
theorem support_ne_singleton (T : InManifold V o) (x : M) : T.support ≠ {x} :=
  InManifold.support_ne_singleton T x

/-- Test. The ribbons of a ribbon graph are framed: at a point of a ribbon the tangent vector
and the framing vector are linearly independent. -/
theorem linearIndependent_of_mem_strands (T : InManifold V o) {x : M}
    {τ n : TangentSpace I x} {X : V}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) ∈ T.strands) :
    LinearIndependent ℝ ![τ, n] :=
  InManifold.linearIndependent_of_mem_strands T h

/-- Test. The ribbons of a ribbon graph are coloured and directed: a point of a ribbon has one
colour and one direction. -/
theorem colour_eq_of_mem_strands (T : InManifold V o) {x : M}
    {τ n τ' n' : TangentSpace I x} {X X' : V}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) ∈ T.strands)
    (h' : (⟨x, τ', n', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) ∈ T.strands) :
    X = X' ∧ ∃ t : ℝ, 0 < t ∧ τ' = t • τ :=
  InManifold.eq_of_mem_strands T h h'

/-- Test. The coupons of a ribbon graph are embedded squares: continuous and injective maps of
the unit square. -/
theorem injective_of_mem_coupons (T : InManifold V o) {w : unitSquare → M}
    {f : Arrow V} (h : (w, f) ∈ T.coupons) : Function.Injective w ∧ Continuous w :=
  InManifold.injective_of_mem_coupons T h

/-! ### Isotopy -/

/-- Test. Isotopy of ribbon graphs is an equivalence relation. -/
theorem isotopic_equivalence :
    Equivalence (EmbeddedRibbonGraph.Isotopic : InManifold V o → _ → Prop) :=
  ⟨EmbeddedRibbonGraph.Isotopic.refl, EmbeddedRibbonGraph.Isotopic.symm,
    EmbeddedRibbonGraph.Isotopic.trans⟩

/-- Test. Ribbon graphs related by an ambient isotopy are isotopic. -/
theorem isotopic_of_isAmbientIsotopy {Φ : ℝ → M → M} {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.IsAmbientIsotopy Φ T T') : EmbeddedRibbonGraph.Isotopic T T' :=
  h.isotopic

/-- Test. An ambient isotopy ends at a diffeomorphism which maps the points of the first graph
onto the points of the second. -/
theorem isAmbientIsotopy_image_support {Φ : ℝ → M → M} {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.IsAmbientIsotopy Φ T T') :
    (∃ e : M ≃ₘ^∞⟮I, I⟯ M, ⇑e = Φ 1) ∧ Φ 1 '' T.support = T'.support :=
  ⟨h.2.2.1 1, h.2.2.2.image_support⟩

/-- Test. A map whose image of a ribbon graph is a second ribbon graph, the condition
`RibbonGraphB.InManifold.IsImage` of the ambient isotopies, is a map that carries the first
graph onto the second in the sense of `RibbonGraphB.InManifold.Carries`, and conversely. -/
theorem isImage_iff_carries {φ : M → M} {T T' : InManifold V o} :
    InManifold.IsImage φ T T' ↔ InManifold.Carries φ T T' :=
  ⟨InManifold.IsImage.carries, InManifold.Carries.isImage⟩

/-- Test. Ribbon graphs are isotopic when a smooth family of diffeomorphisms of the manifold
which starts at the identity carries, at time `1`, the first graph onto the second in the sense
of `RibbonGraphB.InManifold.Carries`. -/
theorem isotopic_of_carries {Φ : ℝ → M → M} {T T' : InManifold V o}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hdiff : ∀ t, ∃ e : M ≃ₘ^∞⟮I, I⟯ M, ⇑e = Φ t) (hC : InManifold.Carries (Φ 1) T T') :
    EmbeddedRibbonGraph.Isotopic T T' :=
  (EmbeddedRibbonGraph.isAmbientIsotopy_of_carries hΦ h0 hdiff hC).isotopic

/-- Test. Of two isotopic ribbon graphs one has no point exactly when the other has none. -/
theorem isotopic_support_eq_empty_iff {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.Isotopic T T') : T.support = ∅ ↔ T'.support = ∅ :=
  h.support_eq_empty_iff

/-- Example. Bending the leg of the closure of a coupon is a deformation inside one drawing. -/
theorem isDrawnIsotopy_straight_bent (X : V) (f : X ⟶ X) :
    EmbeddedRibbonGraph.IsDrawnIsotopy (BentLeg.straight X f) (BentLeg.bent X f) :=
  EmbeddedRibbonGraph.isDrawnIsotopy_iff.2 ⟨spaceDrawing (BentLeg.diagram X f 0 (left_mem_Icc.2 zero_le_one)),
    spaceDrawing (BentLeg.diagram X f 1 (right_mem_Icc.2 zero_le_one)), BentLeg.family X f, rfl,
    rfl, BentLeg.family_diagram X f 0 _, BentLeg.family_diagram X f 1 _,
    fun _ _ => subset_univ _, rfl, rfl⟩

/-- Example. The closure of a coupon coloured by an endomorphism `f` with a straight leg is
isotopic to the closure with a bent leg: the leg is bent through ribbon graphs. -/
theorem isotopic_straight_bent (X : V) (f : X ⟶ X) :
    EmbeddedRibbonGraph.Isotopic (BentLeg.straight X f) (BentLeg.bent X f) :=
  (isDrawnIsotopy_straight_bent X f).isotopic

/-- Non-example. Isotopy is wider than ambient isotopy: no diffeomorphism of space carries the
graph with the straight leg onto the one with the bent leg, as diffeomorphisms keep the order of
contact of a leg with its coupon. -/
theorem not_carries_straight_bent (X : V) (f : X ⟶ X)
    (e : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) :
    ¬ InManifold.Carries e (BentLeg.straight X f) (BentLeg.bent X f) :=
  BentLeg.not_carries X f e

/-- Non-example. In particular no ambient isotopy joins the two. -/
theorem not_isAmbientIsotopy_straight_bent (X : V) (f : X ⟶ X)
    (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    ¬ EmbeddedRibbonGraph.IsAmbientIsotopy Φ (BentLeg.straight X f) (BentLeg.bent X f) :=
  fun h => by
    obtain ⟨e, he⟩ := h.2.2.1 1
    exact BentLeg.not_carries X f e (he ▸ h.carries)

/-- Test. Isotopic ribbon graphs have ribbons of the same colours. -/
theorem isotopic_colours_eq {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.Isotopic T T') :
    ManifoldFigure.colours T.figure = ManifoldFigure.colours T'.figure :=
  h.colours_eq

/-- Test. Isotopic ribbon graphs have coupons of the same colours. -/
theorem isotopic_couponColours_eq {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.Isotopic T T') :
    ManifoldFigure.couponColours T.figure = ManifoldFigure.couponColours T'.figure :=
  h.couponColours_eq

/-- Example. A ribbon graph of space is isotopic to each of its translates: the translations by
the vectors `t • v`, `0 ≤ t ≤ 1`, form an ambient isotopy. -/
theorem isotopic_translate (T : InManifold V spaceManifoldOrientation)
    (v : ℝ × ℝ × ℝ) :
    EmbeddedRibbonGraph.Isotopic T
      (InManifold.mapDiffeomorph T (spaceTranslation v) (preserves_spaceTranslation v)) :=
  EmbeddedRibbonGraph.isotopic_spaceTranslation T v

/-- Example. The translate of a coupon by a vector with a non-zero first coordinate is another
ribbon graph, isotopic to the coupon. -/
theorem translate_couponGraph_ne (f : 𝟙_ V ⟶ 𝟙_ V) {v : ℝ × ℝ × ℝ} (hv : v.1 ≠ 0) :
    InManifold.mapDiffeomorph (couponGraph f) (spaceTranslation v)
      (preserves_spaceTranslation v) ≠ couponGraph f := by
  intro h
  have h1 := congrArg InManifold.support h
  rw [InManifold.mapDiffeomorph_support, support_couponGraph] at h1
  have h2 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) + v ∈
      {p : ℝ × ℝ × ℝ | p.1 = 1 / 2 ∧ p.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
        p.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)} := by
    rw [← h1]
    refine ⟨_, ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> norm_num
  have h3 : (1 / 2 : ℝ) + v.1 = 1 / 2 := h2.1
  exact hv (by linarith)

/-- Non-example. The unknot is not isotopic to the empty graph. -/
theorem not_isotopic_unknot_emptyGraph (X : V) :
    ¬ EmbeddedRibbonGraph.Isotopic (unknot X) emptyGraph := by
  intro h
  have h1 := h.support_eq_empty_iff.2 support_emptyGraph
  exact (support_unknot_nonempty X).ne_empty h1

/-- Non-example. Unknots of different colours are not isotopic. -/
theorem not_isotopic_unknot_of_ne {X Y : V} (hXY : X ≠ Y) :
    ¬ EmbeddedRibbonGraph.Isotopic (unknot X) (unknot Y) := by
  intro h
  have h1 := h.colours_eq
  rw [colours_unknot, colours_unknot] at h1
  exact hXY (singleton_injective h1)

/-- Non-example. A coupon is not isotopic to the empty graph. -/
theorem not_isotopic_couponGraph_emptyGraph (f : 𝟙_ V ⟶ 𝟙_ V) :
    ¬ EmbeddedRibbonGraph.Isotopic (couponGraph f) emptyGraph := by
  intro h
  have h1 := h.support_eq_empty_iff.2 support_emptyGraph
  have h2 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ (couponGraph f).support := by
    rw [support_couponGraph]
    refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  rw [h1] at h2
  exact h2

/-- Non-example. Coupons of different colours are not isotopic. -/
theorem not_isotopic_couponGraph_of_ne {f g : 𝟙_ V ⟶ 𝟙_ V} (hfg : f ≠ g) :
    ¬ EmbeddedRibbonGraph.Isotopic (couponGraph f) (couponGraph g) := by
  intro h
  have h1 := h.couponColours_eq
  rw [(couponColours_couponGraph f).2, (couponColours_couponGraph g).2] at h1
  exact hfg (Arrow.mk_injective _ _ (singleton_injective h1))

/-- Test. Two ribbon graphs without points are isotopic. -/
theorem isotopic_of_support_eq_empty {T T' : InManifold V o} (h : T.support = ∅)
    (h' : T'.support = ∅) : EmbeddedRibbonGraph.Isotopic T T' :=
  EmbeddedRibbonGraph.isotopic_of_support_eq_empty h h'

/-- Test. An ambient isotopy moves every point of the manifold along a path: a point and its
image at time `1` lie in one path component. -/
theorem isAmbientIsotopy_joined {Φ : ℝ → M → M} {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.IsAmbientIsotopy Φ T T') (x : M) : Joined x (Φ 1 x) :=
  h.joined x

/-- Test. Isotopic ribbon graphs meet the same path components of the manifold: every point of
one is joined by a path to a point of the other. -/
theorem isotopic_exists_joined {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.Isotopic T T') {x : M} (hx : x ∈ T.support) :
    ∃ y ∈ T'.support, Joined x y :=
  h.exists_joined.1 x hx

/-- Non-example. Isotopy is finer than diffeomorphism.  In the disjoint union of two copies of
space the exchange of the two copies is an orientation-preserving diffeomorphism; the unknot of
the first copy is not isotopic to its image, which lies in the second copy: no path joins the
two copies. -/
theorem not_isotopic_unknot_sumComm (X : V) :
    ¬ EmbeddedRibbonGraph.Isotopic (InManifold.sumInl (unknot X) spaceManifoldOrientation)
      (InManifold.mapDiffeomorph (InManifold.sumInl (unknot X) spaceManifoldOrientation)
        (Diffeomorph.sumComm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ))
        (Manifold.Orientation.preserves_sumSwap spaceManifoldOrientation
          spaceManifoldOrientation)) :=
  EmbeddedRibbonGraph.not_isotopic_sumInl_sumComm _ (support_unknot_nonempty X)

/-- Test. Every stage of an ambient isotopy of space keeps the orientation: the differential of
`Φ t` has positive determinant at every point, for every time `t` and not only at the end. -/
theorem isAmbientIsotopy_det_fderiv_pos {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {T T' : InManifold V spaceManifoldOrientation}
    (h : EmbeddedRibbonGraph.IsAmbientIsotopy Φ T T') (t : ℝ) (x : ℝ × ℝ × ℝ) :
    0 < (fderiv ℝ (Φ t) x).det :=
  h.det_fderiv_pos t x

/-- Non-example. An ambient isotopy of space does not end at the reflection of space in the
origin, which reverses the orientation: the straight path `x ↦ (1 - 2 t) x` from the identity to
this reflection is no ambient isotopy, its stage at `t = 1 / 2` being no diffeomorphism. -/
theorem isAmbientIsotopy_apply_one_ne_neg {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {T T' : InManifold V spaceManifoldOrientation}
    (h : EmbeddedRibbonGraph.IsAmbientIsotopy Φ T T') : Φ 1 ≠ fun x => -x :=
  h.apply_one_ne_neg

/-- Test. The stationary family is an ambient isotopy from a graph to itself only: the image of
a graph under a map keeps each framing and each direction, not only the points and colours. -/
theorem isAmbientIsotopy_stationary_iff {T T' : InManifold V o} :
    EmbeddedRibbonGraph.IsAmbientIsotopy (fun _ => id) T T' ↔ T = T' :=
  EmbeddedRibbonGraph.isAmbientIsotopy_stationary_iff

/-- Non-example. Two annuli on one circle of space, of one colour and one direction, framed
towards the viewer and away from the viewer, are different ribbon graphs, and the stationary
family is no ambient isotopy between them. -/
theorem not_isAmbientIsotopy_stationary_framing (X : V) (ε : Bool) :
    ¬ EmbeddedRibbonGraph.IsAmbientIsotopy (fun _ => id)
      (spaceGraph (Diagram.loop (A := Boundary.empty) (B := Boundary.empty) rfl rfl X ε))
      (spaceGraph (Diagram.loopBack (A := Boundary.empty) (B := Boundary.empty) rfl rfl X ε)) := by
  rw [EmbeddedRibbonGraph.isAmbientIsotopy_stationary_iff]
  refine (spaceGraph_ne_of_figure_ne fun h => ?_).symm
  exact Diagram.loopBack_figure_ne rfl rfl X ε
    (Prod.ext h (Diagram.loopBack_figure_snd rfl rfl X ε))

/-- Non-example. Two annuli on one circle of space, of one colour and one framing, run in
opposite directions, and the stationary family is no ambient isotopy between them. -/
theorem not_isAmbientIsotopy_stationary_direction (X : V) :
    ¬ EmbeddedRibbonGraph.IsAmbientIsotopy (fun _ => id)
      (spaceGraph (Diagram.loop (A := Boundary.empty) (B := Boundary.empty) rfl rfl X true))
      (spaceGraph (Diagram.loop (A := Boundary.empty) (B := Boundary.empty) rfl rfl X false)) := by
  rw [EmbeddedRibbonGraph.isAmbientIsotopy_stationary_iff]
  refine spaceGraph_ne_of_figure_ne fun h => ?_
  refine Diagram.loop_figure_ne_of_dir rfl rfl X (Prod.ext h ?_)
  ext w
  constructor <;> rintro ⟨c, -⟩ <;> exact c.elim0

/-! ### Oriented coordinate cubes -/

/-- Example. The identity of space parametrises an oriented coordinate cube of space. -/
theorem isOrientedCube_id_space :
    IsOrientedCube spaceManifoldOrientation (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :=
  isOrientedCube_id

/-- Example. Every translation of space parametrises an oriented coordinate cube of space. -/
theorem isOrientedCube_translation (v : ℝ × ℝ × ℝ) :
    IsOrientedCube spaceManifoldOrientation (spaceTranslation v) :=
  ⟨(spaceTranslation v).contMDiff, preserves_spaceTranslation v,
    (spaceTranslation v).injective.injOn⟩

/-- Non-example. The reflection of space in a plane does not parametrise an oriented coordinate
cube: it reverses the orientation. -/
theorem not_isOrientedCube_reflection :
    ¬ IsOrientedCube spaceManifoldOrientation spaceReflection := fun h =>
  not_preservesAt_spaceReflection 0 (h.2.1 0)

/-- Test. A manifold with an oriented coordinate cube has dimension three. -/
theorem finrank_eq_three_of_isOrientedCube {β : ℝ × ℝ × ℝ → M} (h : IsOrientedCube o β) :
    Module.finrank ℝ E = 3 :=
  IsOrientedCube.finrank_eq h

/-- Non-example. A map that parametrises an oriented coordinate cube for an orientation does not
parametrise one for the reversed orientation. -/
theorem not_isOrientedCube_neg {β : ℝ × ℝ × ℝ → M} (h : IsOrientedCube o β) :
    ¬ IsOrientedCube (-o) β := fun h' => (h.2.1 0).not_neg (h'.2.1 0)

/-- Non-example. The folded cube `(x, y, z) ↦ (eˣ cos 4πy, eˣ sin 4πy, z)` is a smooth map of
space that preserves the orientation at every point, but it does not parametrise an oriented
coordinate cube: it winds the closed cube twice around the third axis and is not injective on
it. -/
theorem not_isOrientedCube_foldedCube :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ foldedCube ∧
      spaceManifoldOrientation.Preserves spaceManifoldOrientation foldedCube ∧
      ¬ IsOrientedCube spaceManifoldOrientation foldedCube :=
  ⟨contMDiff_foldedCube, preserves_foldedCube, fun h => not_injOn_foldedCube h.2.2⟩

/-- Non-example. The shear `(x, y, z) ↦ (x + y |y|, y, z)` is injective and preserves the orientation
of space at every point, but it is only continuously differentiable and parametrises no oriented
coordinate cube. -/
theorem not_isOrientedCube_roughSpaceShear :
    ¬ IsOrientedCube spaceManifoldOrientation roughSpaceShear := fun h =>
  not_contDiff_roughSpaceShear (contMDiff_iff_contDiff.1 h.1)

/-- Test. In space, with the identity as coordinate cube, the graph drawn in the cube by an
expression without free ends is the graph drawn in space by the expression. -/
theorem cubeGraph_id_space
    (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hD : D.IsDrawn) :
    cubeGraph isOrientedCube_id D = drawnGraph D hD :=
  cubeGraph_id D hD

/-! ### Instances of the skein relation -/

section Relation

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

/-- Example. For a ribbon structure `θ`, closed expressions drawn in the unit cube of space give
ribbon graphs of space which form an instance of the skein relation in that cube as soon as
their evaluations, with the coefficients, have the sum zero. -/
theorem isRelationInstance_closed (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : ∀ i, (D i).IsDrawn) (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    IsRelationInstance θ spaceManifoldOrientation c (fun i => drawnGraph (D i) (hD i)) id D :=
  isRelationInstance_drawnGraph hθ c D hD h

/-- Example. Two closed expressions drawn in the unit cube of space, with coefficients `a` and
`b` such that `a • F(D) + b • F(D') = 0`, form an instance of the skein relation. -/
theorem isRelationInstance_pair (hθ : TensorCat.IsRibbon θ)
    {D D' : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : D.IsDrawn) (hD' : D'.IsDrawn) (a b : k)
    (h : a • RibbonDiagramB.eval θ D + b • RibbonDiagramB.eval θ D' = 0) :
    IsRelationInstance θ spaceManifoldOrientation ![a, b] ![drawnGraph D hD, drawnGraph D' hD'] id
      ![D, D'] := by
  refine isRelationInstance_of_figure_eq hθ isOrientedCube_id (fun i => ?_) (fun i => ?_) ?_
  · refine Fin.cases hD (fun j => ?_) i
    exact Fin.cases hD' (fun l => l.elim0) j
  · refine Fin.cases (figure_drawnGraph D hD) (fun j => ?_) i
    exact Fin.cases (figure_drawnGraph D' hD') (fun l => l.elim0) j
  · rw [Fin.sum_univ_two]
    exact h

/-- Example: the unknot. If the evaluation of the unknot coloured by `X` is `d` times the
identity of the unit object, the unknot with the coefficient `1` and the empty graph with the
coefficient `-d` form an instance of the skein relation in the unit cube of space. -/
theorem isRelationInstance_unknot (hθ : TensorCat.IsRibbon θ) (X : V) (d : k)
    (h : RibbonDiagramB.eval θ (unknotDiagram X) = d • 𝟙 (𝟙_ V)) :
    IsRelationInstance θ spaceManifoldOrientation ![1, -d] ![unknot X, emptyGraph] id
      ![unknotDiagram X, emptyDiagram] := by
  refine isRelationInstance_pair hθ _ _ 1 (-d) ?_
  rw [one_smul, h, neg_smul]
  exact add_neg_cancel _

/-- Test. For a ribbon structure `θ`, the empty graph alone, with the coefficient `a` and the
empty diagram, is an instance of the skein relation in the unit cube of space exactly when `a`
kills the identity of the unit object. -/
theorem isRelationInstance_emptyGraph_iff (hθ : TensorCat.IsRibbon θ) (a : k) :
    IsRelationInstance θ spaceManifoldOrientation (![a] : Fin 1 → k) ![emptyGraph] id
        ![emptyDiagram] ↔ a • (𝟙 (𝟙_ V) : 𝟙_ V ⟶ 𝟙_ V) = 0 := by
  constructor
  · intro h
    have h1 := h.sum_smul_eval
    rw [Fin.sum_univ_one] at h1
    exact h1
  · intro h
    refine isRelationInstance_of_figure_eq hθ isOrientedCube_id (fun i => ?_) (fun i => ?_) ?_
    · exact Fin.cases (RibbonDiagramB.isDrawn_id _) (fun l => l.elim0) i
    · exact Fin.cases (figure_drawnGraph emptyDiagram (RibbonDiagramB.isDrawn_id _))
        (fun l => l.elim0) i
    · rw [Fin.sum_univ_one]
      exact h

/-- Test. The graphs of an instance of the skein relation have the same points outside the
cube. -/
theorem isRelationInstance_support_diff {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) (i j : Fin n) :
    (T i).support \ β '' Icc 0 1 = (T j).support \ β '' Icc 0 1 :=
  h.support_diff_eq i j

/-- Test. Inside the cube, the points of a graph of an instance of the skein relation are the
images of points drawn by its diagram, and the images of all the points drawn by the diagram are
points of the graph. -/
theorem isRelationInstance_support_inter {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) (i : Fin n) :
    (T i).support ∩ β '' Icc 0 1 ⊆
        β '' (Prod.fst '' (D i).figure.1 ∪ ⋃ w ∈ (D i).figure.2, range w.1) ∧
      β '' (Prod.fst '' (D i).figure.1 ∪ ⋃ w ∈ (D i).figure.2, range w.1) ⊆ (T i).support :=
  ⟨h.support_inter_subset i, h.image_subset i⟩

/-- Non-example. The empty graph and a coupon do not form an instance of the skein relation in
the unit cube of space with two empty diagrams, whatever the coefficients: the coupon lies in
the cube and the empty diagram does not draw it. -/
theorem not_isRelationInstance_emptyGraph_couponGraph (c : Fin 2 → k) (f : 𝟙_ V ⟶ 𝟙_ V) :
    ¬ IsRelationInstance θ spaceManifoldOrientation c ![emptyGraph, couponGraph f] id
      ![emptyDiagram, emptyDiagram] := by
  intro h
  have h1 := h.support_inter_subset 1
  have h2 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
      (couponGraph f).support ∩ id '' Icc (0 : ℝ × ℝ × ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [support_couponGraph]
      refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
    · rw [image_id]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num
  have h3 := h1 h2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h3
  rw [show (emptyDiagram : RibbonDiagramB V _ _).figure = (∅, ∅) from figure_id_unit] at h3
  simp at h3

/-- Non-example. Graphs which differ in a framing outside the cube form no instance: the annuli
on one circle of space framed towards the viewer and away from the viewer, which have the same
points, directions and colours, and a cube far from the circle. -/
theorem not_isRelationInstance_framing_outside (X : V) (ε : Bool) (c : Fin 2 → k)
    {A B : FreeMonoidalCategory (V × Bool)} (D : Fin 2 → RibbonDiagramB V A B) :
    ¬ IsRelationInstance θ spaceManifoldOrientation c
      (fun i => spaceGraph (![Diagram.loop (A := Boundary.empty) (B := Boundary.empty) rfl rfl X ε,
        Diagram.loopBack rfl rfl X ε] i))
      (spaceTranslation (10, 0, 0)) D := fun h =>
  not_isAmbientIsotopy_stationary_framing X ε
    (isAmbientIsotopy_stationary_iff.2 (h.spaceGraph_eq_of_far 0 1))

/-- Non-example. Graphs which differ in a direction outside the cube form no instance: the two
directions of an annulus, and a cube far from it. -/
theorem not_isRelationInstance_direction_outside (X : V) (c : Fin 2 → k)
    {A B : FreeMonoidalCategory (V × Bool)} (D : Fin 2 → RibbonDiagramB V A B) :
    ¬ IsRelationInstance θ spaceManifoldOrientation c
      (fun i => spaceGraph (![Diagram.loop (A := Boundary.empty) (B := Boundary.empty) rfl rfl X
        true, Diagram.loop rfl rfl X false] i))
      (spaceTranslation (10, 0, 0)) D := fun h =>
  not_isAmbientIsotopy_stationary_direction X
    (isAmbientIsotopy_stationary_iff.2 (h.spaceGraph_eq_of_far 0 1))

/-- Non-example. There is no instance of the skein relation in a manifold whose dimension is
not three. -/
theorem not_isRelationInstance_of_finrank_ne (hE : Module.finrank ℝ E ≠ 3) {n : ℕ}
    (c : Fin n → k) (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
    {X Y : FreeMonoidalCategory (V × Bool)} (D : Fin n → RibbonDiagramB V X Y) :
    ¬ IsRelationInstance θ o c T β D := fun h => hE h.finrank_eq

/-- Non-example. An instance of the skein relation for an orientation is not one for the
reversed orientation, for graphs of the reversed manifold, in the same cube. -/
theorem not_isRelationInstance_neg {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) (T' : Fin n → InManifold V (-o)) :
    ¬ IsRelationInstance θ (-o) c T' β D := fun h' =>
  not_isOrientedCube_neg h.isOrientedCube h'.isOrientedCube

/-- Test. The cube of an instance of the skein relation is embedded: its parametrisation is
injective on the closed cube `[0, 1]³`. -/
theorem injOn_of_isRelationInstance {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) : InjOn β (Icc 0 1) :=
  h.isOrientedCube.2.2

/-- Non-example. The folded cube, the map `(x, y, z) ↦ (eˣ cos 4πy, eˣ sin 4πy, z)` of space, is
smooth and keeps the orientation at every point, but it is immersed and not embedded: it is not
injective on the closed cube, where `(0, 0, 0)` and `(0, 1 / 2, 0)` have the same image.  There
is no instance of the skein relation in it, whatever the graphs, the coefficients and the
diagrams, even for no graph at all. -/
theorem not_isRelationInstance_foldedCube {n : ℕ} (c : Fin n → k)
    (T : Fin n → InManifold V spaceManifoldOrientation)
    {X Y : FreeMonoidalCategory (V × Bool)} (D : Fin n → RibbonDiagramB V X Y)
    {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hβ : ∀ x y z : ℝ, β (x, y, z) =
      (Real.exp x * Real.cos (4 * Real.pi * y), Real.exp x * Real.sin (4 * Real.pi * y), z)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ β ∧
      spaceManifoldOrientation.Preserves spaceManifoldOrientation β ∧
      ¬ InjOn β (Icc 0 1) ∧
      ¬ IsRelationInstance θ spaceManifoldOrientation c T β D := by
  obtain rfl : β = foldedCube := funext fun ⟨x, y, z⟩ => hβ x y z
  exact ⟨contMDiff_foldedCube, preserves_foldedCube, not_injOn_foldedCube, fun h =>
    not_injOn_foldedCube h.isOrientedCube.2.2⟩

/-- Test. The pieces of an instance of the skein relation, with its coefficients, form an
element of the skein relations between the two rows of signed colours
(`RibbonDiagramB.skeinRelations`). -/
theorem isRelationInstance_mem_skeinRelations {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) :
    ∑ i, Finsupp.single (RibbonDiagramB.GraphClass.mk (D i)) (c i) ∈
      RibbonDiagramB.skeinRelations k h.isRibbon X Y :=
  RibbonDiagramB.sum_single_mem_skeinRelations Finset.univ c D h.sum_smul_eval

/-- Test. For a ribbon structure `θ`, closed expressions drawn in the unit cube of space whose
classes, with the coefficients, form an element of the skein relations between the empty rows
(`RibbonDiagramB.skeinRelations`) give an instance of the skein relation. -/
theorem isRelationInstance_of_mem_skeinRelations (hθ : TensorCat.IsRibbon θ) {n : ℕ}
    (c : Fin n → k)
    (D : Fin n → RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : ∀ i, (D i).IsDrawn)
    (h : ∑ i, Finsupp.single (RibbonDiagramB.GraphClass.mk (D i)) (c i) ∈
      RibbonDiagramB.skeinRelations k hθ FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    IsRelationInstance θ spaceManifoldOrientation c (fun i => drawnGraph (D i) (hD i)) id D :=
  isRelationInstance_drawnGraph hθ c D hD
    ((RibbonDiagramB.sum_single_mem_skeinRelations_iff hθ Finset.univ c D).1 h)

/-- Test. The twist of an instance of the skein relation is a ribbon structure: the category
with the twist is a ribbon category. -/
theorem isRibbon_of_isRelationInstance {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) : TensorCat.IsRibbon θ :=
  h.isRibbon

end Relation

/-! ### The module -/

section Module

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

/-- Test. Isotopic ribbon graphs have the same class in the skein module. -/
theorem mk_eq_mk_of_isotopic {T T' : InManifold V o}
    (h : EmbeddedRibbonGraph.Isotopic T T') : skeinModule.mk k θ T = skeinModule.mk k θ T' :=
  skeinModule.mk_eq_of_isotopic h

/-- Test. Every instance of the skein relation holds in the skein module. -/
theorem sum_smul_mk_eq_zero_of_isRelationInstance {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) : ∑ i, c i • skeinModule.mk k θ (T i) = 0 :=
  skeinModule.sum_smul_mk_eq_zero h

/-- Test. The relations hold up to isotopy: graphs which are isotopic to the graphs of an
instance of the skein relation satisfy the relation in the skein module.  So the relation holds
for graphs whose pieces in the ball are not in standard position, as soon as an isotopy brings
them there. -/
theorem sum_smul_mk_eq_zero_of_isotopic {n : ℕ} {c : Fin n → k}
    {T T' : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (hiso : ∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T' i))
    (h : IsRelationInstance θ o c T' β D) : ∑ i, c i • skeinModule.mk k θ (T i) = 0 := by
  rw [← skeinModule.sum_smul_mk_eq_zero h]
  exact Finset.sum_congr rfl fun i _ => by rw [skeinModule.mk_eq_of_isotopic (hiso i)]

/-- Test. The relations are relations between isotopy classes: the combination of the classes
of graphs which are isotopic to the graphs of an instance of the skein relation is itself one of
the skein relations, whatever the position of their pieces in the ball. -/
theorem sum_single_mem_relations_of_isotopic {n : ℕ} {c : Fin n → k}
    {T T' : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (hiso : ∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T' i))
    (h : IsRelationInstance θ o c T' β D) :
    ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i) ∈ relations (k := k) θ o :=
  ⟨n, c, T', β, X, Y, D, h, Finset.sum_congr rfl fun i _ => by
    rw [EmbeddedRibbonGraph.Class.mk_eq_mk_iff.2 (hiso i)]⟩

/-- Test. The combination of the classes of an instance of the skein relation is one of the
generators of the submodule by which the free module is divided. -/
theorem sum_single_mem_relations {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) :
    ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i) ∈ relations (k := k) θ o :=
  ⟨n, c, T, β, X, Y, D, h, rfl⟩

/-- Test. The classes of the ribbon graphs span the skein module. -/
theorem span_range_mk_eq_top :
    Submodule.span k (range (skeinModule.mk k θ : InManifold V o → skeinModule k θ o)) =
      ⊤ :=
  skeinModule.span_range_mk

/-- Test. The skein module is universal: a function on ribbon graphs with values in a
`k`-module which takes the same value on isotopic graphs and satisfies every instance of the
skein relation comes from exactly one linear map on the skein module. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module k N]
    (f : InManifold V o → N)
    (hiso : ∀ T T', EmbeddedRibbonGraph.Isotopic T T' → f T = f T')
    (hrel : ∀ (n : ℕ) (c : Fin n → k) (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
      (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
      IsRelationInstance θ o c T β D → ∑ i, c i • f (T i) = 0) :
    ∃! φ : skeinModule k θ o →ₗ[k] N, ∀ T, φ (skeinModule.mk k θ T) = f T :=
  ⟨skeinModule.lift k θ f hiso hrel, skeinModule.lift_mk f hiso hrel, fun _ hψ =>
    skeinModule.hom_ext fun T => (hψ T).trans (skeinModule.lift_mk f hiso hrel T).symm⟩

/-- Value. In the skein module of space the class of a coupon without legs is additive in its
colour. -/
theorem mk_couponGraph_add (hθ : TensorCat.IsRibbon θ) (f g : 𝟙_ V ⟶ 𝟙_ V) :
    skeinModule.mk k θ (couponGraph (f + g)) =
      skeinModule.mk k θ (couponGraph f) + skeinModule.mk k θ (couponGraph g) :=
  mk_drawnGraph_eq_add hθ _ _ _ rfl

/-- Value. In the skein module of space the class of a coupon without legs is homogeneous in its
colour. -/
theorem mk_couponGraph_smul (hθ : TensorCat.IsRibbon θ) (a : k) (f : 𝟙_ V ⟶ 𝟙_ V) :
    skeinModule.mk k θ (couponGraph (a • f)) = a • skeinModule.mk k θ (couponGraph f) :=
  mk_drawnGraph_eq_smul hθ _ _ a rfl

/-- Value. In the skein module of space the coupon coloured by the identity of the unit object
is the empty graph. -/
theorem mk_couponGraph_id (hθ : TensorCat.IsRibbon θ) :
    skeinModule.mk k θ (couponGraph (𝟙 (𝟙_ V))) = skeinModule.mk k θ (emptyGraph (V := V)) := by
  have h := mk_drawnGraph_eq_smul (k := k) hθ (isDrawn_coupon_unit (𝟙 (𝟙_ V)))
    (RibbonDiagramB.isDrawn_id (FreeMonoidalCategory.unit : FreeMonoidalCategory (V × Bool))) 1
    (by rw [one_smul]; rfl)
  rwa [one_smul] at h

/-- Value. In the skein module of space two coupons without legs, one above the other, are the
coupon coloured by the composite. -/
theorem mk_coupon_comp (hθ : TensorCat.IsRibbon θ) (f g : 𝟙_ V ⟶ 𝟙_ V) :
    skeinModule.mk k θ (drawnGraph ((couponDiagram f).comp (couponDiagram g))
        ((isDrawn_coupon_unit f).comp (isDrawn_coupon_unit g))) =
      skeinModule.mk k θ (couponGraph (f ≫ g)) := by
  have h := mk_drawnGraph_eq_smul (k := k) hθ
    ((isDrawn_coupon_unit f).comp (isDrawn_coupon_unit g)) (isDrawn_coupon_unit (f ≫ g)) 1
    (by rw [one_smul]; rfl)
  rwa [one_smul] at h

omit [Preadditive V] in
/-- Value. The evaluation of the unknot coloured by `X` is the trace of the twist of `X`: the
coevaluation, the twist on the first factor, the braiding and the evaluation. -/
theorem eval_unknotDiagram (X : V) :
    RibbonDiagramB.eval θ (unknotDiagram X) =
      η_ X Xᘁ ≫ ((θ.hom.app X) ▷ Xᘁ) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  rw [RibbonDiagramB.eval_closure, RibbonDiagramB.eval_id]
  congr 2
  exact congrArg (· ▷ Xᘁ) (Category.id_comp _)

/-- Value. In the skein module of space the unknot coloured by `X` is `d` times the empty graph,
when the evaluation of the unknot is `d` times the identity of the unit object. -/
theorem mk_unknot (hθ : TensorCat.IsRibbon θ) (X : V) (d : k)
    (h : RibbonDiagramB.eval θ (unknotDiagram X) = d • 𝟙 (𝟙_ V)) :
    skeinModule.mk k θ (unknot X) = d • skeinModule.mk k θ (emptyGraph (V := V)) :=
  mk_drawnGraph_eq_smul hθ _ _ d h

/-- Value. For finite-dimensional vector spaces over a field `K`, with the trivial twist, the
unknot of space coloured by a vector space `W` is `dim W` times the empty graph. -/
theorem mk_unknot_fgModuleCat (K : Type) [Field K] (W : FGModuleCat K) :
    skeinModule.mk K (Iso.refl (𝟭 (FGModuleCat K))) (unknot W) =
      (Module.finrank K W : K) •
        skeinModule.mk K (Iso.refl (𝟭 (FGModuleCat K))) (emptyGraph (V := FGModuleCat K)) := by
  refine mk_unknot TensorCat.isRibbon_refl_of_symmetric W _ ?_
  rw [eval_unknotDiagram]
  have h := TensorCat.fgModuleCat_loop_braiding K W (𝟙 W)
  rw [show LinearMap.trace K W (𝟙 W : W ⟶ W).hom.hom = (Module.finrank K W : K) from
    LinearMap.trace_id K W] at h
  exact h

/-- Value. In the skein module of space a ribbon graph and its translates have the same
class. -/
theorem mk_translate (T : InManifold V spaceManifoldOrientation) (v : ℝ × ℝ × ℝ) :
    skeinModule.mk k θ (InManifold.mapDiffeomorph T (spaceTranslation v)
      (preserves_spaceTranslation v)) = skeinModule.mk k θ T :=
  (skeinModule.mk_eq_of_isotopic (isotopic_translate T v)).symm

/-- Value. Outside dimension three the skein module is free of rank one: a linear equivalence
with `k` sends the class of every ribbon graph, all of which are empty, to `1`. -/
theorem exists_linearEquiv_of_finrank_ne (hE : Module.finrank ℝ E ≠ 3) :
    ∃ e : skeinModule k θ o ≃ₗ[k] k, ∀ T, e (skeinModule.mk k θ T) = 1 :=
  ⟨skeinModule.equivOfFinrankNe k θ hE, skeinModule.equivOfFinrankNe_mk hE⟩

/-- Value. The skein module of the manifold without points, of any dimension, is free of rank
one: a linear equivalence with `k` sends the class of the empty graph to `1`. -/
theorem exists_linearEquiv_of_isEmpty [IsEmpty M] (o : Manifold.Orientation I M) :
    ∃ e : skeinModule k θ o ≃ₗ[k] k,
      e (skeinModule.mk k θ (InManifold.void o : InManifold V o)) = 1 :=
  ⟨skeinModule.equivOfIsEmpty k θ o, skeinModule.equivOfIsEmpty_mk _⟩

/-- Test. When `θ` is not a ribbon structure there are no skein relations. -/
theorem relations_eq_empty (hθ : ¬ TensorCat.IsRibbon θ) : relations (k := k) θ o = ∅ :=
  relations_eq_empty_of_not_isRibbon hθ

/-- Test. When `θ` is not a ribbon structure the skein module is free on the isotopy classes of
ribbon graphs: the quotient map from the free module on these classes is injective. -/
theorem toSkein_injective (hθ : ¬ TensorCat.IsRibbon θ) :
    Function.Injective (skeinModule.toSkein k θ o) :=
  skeinModule.toSkein_injective_of_not_isRibbon hθ

/-- Non-example. When `θ` is not a ribbon structure, the unknot of space is not a multiple of
the empty graph in the skein module over a ring with `1 ≠ 0`: no relation joins the two
classes. -/
theorem mk_unknot_ne_smul [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ) (X : V) (d : k) :
    skeinModule.mk k θ (unknot X) ≠ d • skeinModule.mk k θ (emptyGraph (V := V)) := by
  intro h
  have h1 : skeinModule.toSkein k θ spaceManifoldOrientation
      (Finsupp.single (EmbeddedRibbonGraph.Class.mk (unknot X)) 1) =
      skeinModule.toSkein k θ spaceManifoldOrientation
        (Finsupp.single (EmbeddedRibbonGraph.Class.mk (emptyGraph (V := V))) d) := by
    rw [skeinModule.toSkein_single, h, ← skeinModule.toSkein_single, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 := DFunLike.congr_fun (skeinModule.toSkein_injective_of_not_isRibbon hθ h1)
    (EmbeddedRibbonGraph.Class.mk (unknot X))
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne fun hc =>
    not_isotopic_unknot_emptyGraph X (EmbeddedRibbonGraph.Class.mk_eq_mk_iff.1 hc)] at h2
  exact one_ne_zero h2

end Module

/-! ### Local relations in a manifold -/

section Local

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V} {β : ℝ × ℝ × ℝ → M}

/-- Example. Graphs whose ribbons cross the boundary of the cube.  In an oriented coordinate
cube `β` of any oriented manifold, the graphs drawn by the stacks `A ≫ D i ≫ B` of three
expressions, the middle ones from a row `X` to a row `Y`, form an instance of the skein
relation in the slab of the cube where the `D i` are drawn, as soon as the evaluations of the
`D i` have the linear combination zero: outside the slab the graphs are the figures of `A` and
`B`, and their ribbons cross its bottom and its top in the points of `X` and `Y`. -/
theorem isRelationInstance_cubeGraph (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (hβ : IsOrientedCube o β) {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) (D : Fin n → RibbonDiagramB V X Y)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    IsRelationInstance θ o c (fun i => cubeGraph hβ (A.comp ((D i).comp B))) (β ∘ slab) D :=
  isRelationInstance_cubeGraph_comp hθ c hβ A B D h

/-- Value. The relations of the skein module are local: the classes of the graphs drawn in an
oriented coordinate cube of the manifold by the stacks `A ≫ D i ≫ B` satisfy every linear
relation between the evaluations of the middle pieces `D i`. -/
theorem sum_smul_mk_cubeGraph (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (hβ : IsOrientedCube o β) {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) (D : Fin n → RibbonDiagramB V X Y)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • skeinModule.mk k θ (cubeGraph hβ (A.comp ((D i).comp B))) = 0 :=
  sum_smul_mk_cubeGraph_comp hθ c hβ A B D h

/-- Value. The framing relation: if the twist acts on the object of the row `X` as the
multiplication by `a`, a full twist of the ribbons of `X` inside a graph, in any oriented
manifold, multiplies its class by `a`. -/
theorem mk_cubeGraph_twist (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V X FreeMonoidalCategory.unit) (a : k)
    (h : θ.hom.app (RibbonDiagramB.obj X) = a • 𝟙 (RibbonDiagramB.obj X)) :
    skeinModule.mk k θ (cubeGraph hβ (A.comp ((RibbonDiagramB.twist X).comp B))) =
      a • skeinModule.mk k θ (cubeGraph hβ (A.comp ((RibbonDiagramB.id X).comp B))) :=
  mk_cubeGraph_comp_twist hθ hβ A B a h

/-- Value. The second Reidemeister move: a crossing followed by the inverse crossing can be
removed from a graph, in any oriented manifold, without changing its class. -/
theorem mk_cubeGraph_crossing_crossingInv (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit (X.tensor Y))
    (B : RibbonDiagramB V (X.tensor Y) FreeMonoidalCategory.unit) :
    skeinModule.mk k θ (cubeGraph hβ
        (A.comp (((RibbonDiagramB.crossing X Y).comp (RibbonDiagramB.crossingInv X Y)).comp B))) =
      skeinModule.mk k θ (cubeGraph hβ (A.comp ((RibbonDiagramB.id (X.tensor Y)).comp B))) :=
  mk_cubeGraph_comp_crossing_crossingInv hθ hβ A B

/-- Value. A piece of a graph is the coupon of its evaluation: inside a graph, in any oriented
manifold, the piece drawn by an expression `D` may be replaced by the coupon coloured by the
Reshetikhin–Turaev evaluation of `D`, with the same legs, without changing the class. -/
theorem mk_cubeGraph_coupon (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (A : RibbonDiagramB V FreeMonoidalCategory.unit X)
    (B : RibbonDiagramB V Y FreeMonoidalCategory.unit) (D : RibbonDiagramB V X Y) :
    skeinModule.mk k θ (cubeGraph hβ (A.comp (D.comp B))) =
      skeinModule.mk k θ (cubeGraph hβ
        (A.comp ((RibbonDiagramB.coupon X Y (RibbonDiagramB.eval θ D)).comp B))) :=
  mk_cubeGraph_comp_coupon hθ hβ A B D

end Local

/-! ### Numbers: pointed categories -/

section Pointed

open TensorCat TensorCat.Pointed ModifiedTrace.Example

/-- Value. For the pointed braided category of the bicharacter `b(x, y) = 2^(xy)` on `ℤ/4` with
values in `(ℤ/5)ˣ`, with its ribbon structure `signTwist`: in the skein module of space the
unknot coloured by the object of degree `1` is `4` times the empty graph. -/
theorem mk_unknot_signTwist :
    skeinModule.mk (ZMod 5) signTwist (unknot (ob 1)) =
      (4 : ZMod 5) • skeinModule.mk (ZMod 5) signTwist (emptyGraph (V := Pointed b45)) :=
  mk_unknot isRibbon_signTwist (ob 1) 4 (hom_ext (by decide))

/-- Value. For the same category, in any oriented manifold, a full twist of a ribbon coloured
by the object of degree `1` multiplies the class of a graph by `3`. -/
theorem mk_cubeGraph_twist_signTwist {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    (A : RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit
      (FreeMonoidalCategory.of (ob 1, true)))
    (B : RibbonDiagramB (Pointed b45) (FreeMonoidalCategory.of (ob 1, true))
      FreeMonoidalCategory.unit) :
    skeinModule.mk (ZMod 5) signTwist (cubeGraph hβ
        (A.comp ((RibbonDiagramB.twist (FreeMonoidalCategory.of (ob 1, true))).comp B))) =
      (3 : ZMod 5) • skeinModule.mk (ZMod 5) signTwist (cubeGraph hβ
        (A.comp ((RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true))).comp B))) :=
  mk_cubeGraph_comp_twist isRibbon_signTwist hβ A B 3 (hom_ext (by decide))

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}
  {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}

/-- Value. The skein module is not zero in general: for the pointed category of a bicharacter
with values in `ℤ/2`, in any oriented manifold and for any twist, a linear form on the skein
module over `ℤ/2` takes the value `1` on the class of the empty graph. -/
theorem exists_linearMap_mk_void_eq_one (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    (o : Manifold.Orientation I M) :
    ∃ φ : skeinModule (ZMod 2) θ o →ₗ[ZMod 2] ZMod 2,
      φ (skeinModule.mk (ZMod 2) θ (InManifold.void o : InManifold (Pointed b) o)) =
        1 :=
  ⟨couponForm θ o, couponForm_mk_void⟩

/-- Value. For the same categories the skein module over `ℤ/2` is not zero, in any oriented
manifold and for any twist. -/
theorem nontrivial_skeinModule_pointed (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    (o : Manifold.Orientation I M) : Nontrivial (skeinModule (ZMod 2) θ o) :=
  nontrivial_skeinModule

/-- Value. For the same categories and a ribbon structure `θ`, in the skein module of space over
`ℤ/2`, the class of the coupon without legs coloured by the identity of the unit object is not
zero, and the class of the coupon coloured by the zero morphism is zero. -/
theorem mk_couponGraph_pointed (hθ : TensorCat.IsRibbon θ) :
    skeinModule.mk (ZMod 2) θ (couponGraph (𝟙 (𝟙_ (Pointed b)))) ≠ 0 ∧
      skeinModule.mk (ZMod 2) θ (couponGraph (0 : 𝟙_ (Pointed b) ⟶ 𝟙_ (Pointed b))) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [mk_couponGraph_id hθ]
    exact mk_ne_zero_of_isUnital (isUnital_of_support_eq_empty support_emptyGraph)
  · have h := mk_couponGraph_smul (k := ZMod 2) hθ 0 (𝟙 (𝟙_ (Pointed b)))
    rwa [zero_smul, zero_smul] at h

/-- The automorphism of the identity functor of the pointed category of the trivial bicharacter
on `ℤ` with values in `ℚ` whose scalar on the object of degree `n` is `2 ^ n`. -/
def powTwist : 𝟭 (Pointed (trivialBicharacter (R := ℚ) ℤ)) ≅
    𝟭 (Pointed (trivialBicharacter (R := ℚ) ℤ)) :=
  autOfUnits fun n => Units.mk0 (2 : ℚ) two_ne_zero ^ n

/-- Non-example. The automorphism with the scalars `2 ^ n` is a twist, but it is not a ribbon
structure: its scalars on the objects of degrees `1` and `-1` differ. -/
theorem isTwist_powTwist : TensorCat.IsTwist powTwist ∧ ¬ TensorCat.IsRibbon powTwist := by
  have h1 : TensorCat.IsTwist powTwist := by
    refine (isTwist_autOfUnits_iff _).2 fun x y => ?_
    show Units.mk0 (2 : ℚ) two_ne_zero ^ (x + y) = 1 * 1 * (_ ^ x * _ ^ y)
    rw [one_mul, one_mul, zpow_add]
  refine ⟨h1, fun h => ?_⟩
  have h2 := congrArg Units.val (((isRibbon_autOfUnits_iff _).1 h).2 1)
  norm_num at h2

/-- Non-example. For this twist, which is not a ribbon structure, the unknot of space coloured
by the object of degree `1` is not a multiple of the empty graph in the skein module over
`ℚ`. -/
theorem mk_unknot_powTwist_ne (d : ℚ) :
    skeinModule.mk ℚ powTwist (unknot ⟨1⟩) ≠
      d • skeinModule.mk ℚ powTwist (emptyGraph (V := Pointed (trivialBicharacter (R := ℚ) ℤ))) :=
  mk_unknot_ne_smul isTwist_powTwist.2 _ d

end Pointed

/-! ### Quantum `sl₂`: the Kauffman bracket relations -/

section Kauffman

open QuantumSl2

variable {k : Type u} [Field k] (s : kˣ) {β : ℝ × ℝ × ℝ → M}

/-- Value. The Kauffman bracket skein relation with `A = s`, in every oriented manifold.  For
the category generated by the fundamental module of quantum `sl₂` at `q = s ^ 2`, with its
twist, a graph with a crossing of two strands coloured by the fundamental module is `s` times
the graph with the two parallel strands plus `s⁻¹` times the graph with the cap followed by the
cup, the coupons coloured by the invariant form and the invariant vector. -/
theorem mk_cubeGraph_crossing_fundamental (hβ : IsOrientedCube o β)
    (A : RibbonDiagramB (FundamentalCat (s ^ 2)) FreeMonoidalCategory.unit
      ((fundamentalStrand s).tensor (fundamentalStrand s)))
    (B : RibbonDiagramB (FundamentalCat (s ^ 2))
      ((fundamentalStrand s).tensor (fundamentalStrand s)) FreeMonoidalCategory.unit) :
    skeinModule.mk k (FundamentalCat.twist s) (cubeGraph hβ
        (A.comp ((RibbonDiagramB.crossing (fundamentalStrand s) (fundamentalStrand s)).comp B))) =
      (s : k) • skeinModule.mk k (FundamentalCat.twist s) (cubeGraph hβ
          (A.comp ((RibbonDiagramB.id ((fundamentalStrand s).tensor (fundamentalStrand s))).comp
            B))) +
        (s : k)⁻¹ • skeinModule.mk k (FundamentalCat.twist s) (cubeGraph hβ
          (A.comp ((fundamentalCapCup s).comp B))) :=
  mk_cubeGraph_comp_crossing_fundamental s hβ A B

/-- Value. The loop value of the Kauffman bracket with `A = s`: a small loop coloured by the
fundamental module, the cup followed by the cap, may be removed from a graph, in every oriented
manifold, at the cost of the factor `-s² - s⁻²`. -/
theorem mk_cubeGraph_loop_fundamental (hβ : IsOrientedCube o β)
    (A B : RibbonDiagramB (FundamentalCat (s ^ 2)) FreeMonoidalCategory.unit
      FreeMonoidalCategory.unit) :
    skeinModule.mk k (FundamentalCat.twist s) (cubeGraph hβ
        (A.comp ((fundamentalLoop s).comp B))) =
      (-((s ^ 2 : kˣ) : k) - ((s ^ 2 : kˣ) : k)⁻¹) •
        skeinModule.mk k (FundamentalCat.twist s) (cubeGraph hβ
          (A.comp ((RibbonDiagramB.id FreeMonoidalCategory.unit).comp B))) :=
  mk_cubeGraph_comp_loop_fundamental s hβ A B

/-- Value. A full twist of a strand coloured by the fundamental module of quantum `sl₂` at
`q = s ^ 2` multiplies the class of a graph by `s³`, in every oriented manifold. -/
theorem mk_cubeGraph_twist_fundamental (hβ : IsOrientedCube o β)
    (A : RibbonDiagramB (FundamentalCat (s ^ 2)) FreeMonoidalCategory.unit (fundamentalStrand s))
    (B : RibbonDiagramB (FundamentalCat (s ^ 2)) (fundamentalStrand s)
      FreeMonoidalCategory.unit) :
    skeinModule.mk k (FundamentalCat.twist s) (cubeGraph hβ
        (A.comp ((RibbonDiagramB.twist (fundamentalStrand s)).comp B))) =
      (s : k) ^ 3 • skeinModule.mk k (FundamentalCat.twist s) (cubeGraph hβ
        (A.comp ((RibbonDiagramB.id (fundamentalStrand s)).comp B))) :=
  mk_cubeGraph_comp_twist_fundamental s hβ A B

end Kauffman

/-! ### The 3-sphere -/

section Sphere

/-- The ribbon graph of the 3-sphere drawn by a closed expression, through the inverse
stereographic projection. -/
noncomputable abbrev sphereGraph
    (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    InManifold V (Manifold.sphereOrientation 3) :=
  cubeGraph isOrientedCube_stereoInv D

/-- Example. The 3-sphere, a closed oriented 3-manifold, has an oriented coordinate cube: the
inverse stereographic projection read on `ℝ × ℝ × ℝ`. -/
theorem isOrientedCube_sphere :
    IsOrientedCube (Manifold.sphereOrientation 3)
      (fun p : ℝ × ℝ × ℝ => Knot.stereoInv (Skein.ofCoords3 p)) :=
  isOrientedCube_stereoInv

/-- Example. The unknot of the 3-sphere coloured by `X` is a ribbon graph with a point, all of
whose ribbons have the colour `X`, and it is not isotopic to the empty graph of the sphere. -/
theorem colours_sphereGraph_unknot (X : V) :
    ManifoldFigure.colours
        (sphereGraph (unknotDiagram X)).figure = {X} ∧
      ¬ EmbeddedRibbonGraph.Isotopic
        (sphereGraph (unknotDiagram X))
        (sphereGraph (emptyDiagram (V := V))) := by
  have h1 : ManifoldFigure.colours
      (sphereGraph (unknotDiagram X)).figure = {X} := by
    rw [figure_cubeGraph, ManifoldFigure.colours_image]
    refine Subset.antisymm (RibbonDiagramB.colours_figure_closure_id_subset X) ?_
    rintro _ rfl
    exact RibbonDiagramB.strandColours_subset_colours_figure _
      (RibbonDiagramB.mem_strandColours_closure _)
  refine ⟨h1, fun h => ?_⟩
  have h2 := h.colours_eq
  rw [h1, figure_cubeGraph, ManifoldFigure.colours_image, figure_id_unit] at h2
  have h3 : X ∈ ({X} : Set V) := rfl
  rw [h2] at h3
  obtain ⟨z, hz, -⟩ := h3
  exact hz

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

/-- Value. In the skein module of the 3-sphere the unknot coloured by `X` is `d` times the empty
graph, when the evaluation of the unknot is `d` times the identity of the unit object. -/
theorem mk_sphereGraph_unknot (hθ : TensorCat.IsRibbon θ) (X : V) (d : k)
    (h : RibbonDiagramB.eval θ (unknotDiagram X) = d • 𝟙 (𝟙_ V)) :
    skeinModule.mk k θ (sphereGraph (unknotDiagram X)) =
      d • skeinModule.mk k θ
        (sphereGraph (emptyDiagram (V := V))) :=
  mk_eq_smul_of_figure_eq hθ isOrientedCube_stereoInv (RibbonDiagramB.isDrawn_closure_id X)
    (RibbonDiagramB.isDrawn_id _) (figure_cubeGraph _ _) (figure_cubeGraph _ _) d h

/-- Value. For finite-dimensional vector spaces over a field `K`, with the trivial twist, the
unknot of the 3-sphere coloured by a vector space `W` is `dim W` times the empty graph. -/
theorem mk_sphereGraph_unknot_fgModuleCat (K : Type) [Field K] (W : FGModuleCat K) :
    skeinModule.mk K (Iso.refl (𝟭 (FGModuleCat K)))
        (sphereGraph (unknotDiagram W)) =
      (Module.finrank K W : K) • skeinModule.mk K (Iso.refl (𝟭 (FGModuleCat K)))
        (sphereGraph (emptyDiagram (V := FGModuleCat K))) := by
  refine mk_sphereGraph_unknot TensorCat.isRibbon_refl_of_symmetric W _ ?_
  rw [eval_unknotDiagram]
  have h := TensorCat.fgModuleCat_loop_braiding K W (𝟙 W)
  rw [show LinearMap.trace K W (𝟙 W : W ⟶ W).hom.hom = (Module.finrank K W : K) from
    LinearMap.trace_id K W] at h
  exact h

/-- Value. In the skein module of the 3-sphere the class of a coupon without legs is additive
in its colour. -/
theorem mk_sphereGraph_coupon_add (hθ : TensorCat.IsRibbon θ) (f g : 𝟙_ V ⟶ 𝟙_ V) :
    skeinModule.mk k θ (sphereGraph (couponDiagram (f + g))) =
      skeinModule.mk k θ (sphereGraph (couponDiagram f)) +
        skeinModule.mk k θ (sphereGraph (couponDiagram g)) :=
  mk_eq_add_of_figure_eq hθ isOrientedCube_stereoInv (isDrawn_coupon_unit (f + g))
    (isDrawn_coupon_unit f) (isDrawn_coupon_unit g) (figure_cubeGraph _ _)
    (figure_cubeGraph _ _) (figure_cubeGraph _ _) rfl

end Sphere

/-! ### Diffeomorphisms -/

section Diffeomorph

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- Test. The ball of a relation is any embedded oriented ball: an orientation-preserving
diffeomorphism carries an instance of the skein relation in a cube `β` to an instance of the
skein relation in the image cube `ψ ∘ β`, between the images of the graphs and with the same
diagrams. -/
theorem isRelationInstance_mapDiffeomorph {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ o c T β D) (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsRelationInstance θ o' c (fun i => InManifold.mapDiffeomorph (T i) ψ hψ) (ψ ∘ β) D :=
  h.mapDiffeomorph ψ hψ

/-- Value. The skein module is an invariant of the oriented manifold: an orientation-preserving
diffeomorphism `ψ` of oriented manifolds gives a linear equivalence of their skein modules
which sends the class of every ribbon graph to the class of its image under `ψ`. -/
theorem exists_linearEquiv_of_diffeomorph (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    ∃ e : skeinModule k θ o ≃ₗ[k] skeinModule k θ o',
      ∀ T, e (skeinModule.mk k θ T) = skeinModule.mk k θ (InManifold.mapDiffeomorph T ψ hψ) :=
  ⟨skeinModule.equivDiffeomorph k θ ψ hψ, skeinModule.equivDiffeomorph_mk ψ hψ⟩

end Diffeomorph

end RibbonSkein.RibbonCoefficientsSanity
