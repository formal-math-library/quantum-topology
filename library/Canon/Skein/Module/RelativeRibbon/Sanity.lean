/-
Tests and examples for the relative skein module of a ribbon category.
-/
import Canon.Skein.Module.RelativeRibbon
import Canon.Lemmas.RibbonGraph.BentLeg
import Canon.Lemmas.Skein.RelativeRibbon.Basic
import Canon.Lemmas.Skein.RelativeRibbon.Closed
import Canon.Lemmas.Skein.RelativeRibbon.CouponForm
import Canon.Lemmas.Skein.RelativeRibbon.Joined
import Canon.Lemmas.Skein.RelativeRibbon.Slab
import Canon.Lemmas.Skein.RelativeRibbon.SlabRelation
import Canon.Lemmas.Skein.RibbonSkein.Isotopy
import Canon.Lemmas.Skein.RibbonSkein.Space
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.TensorCat.PointedExamples

/-!
# Tests for the relative skein module of a ribbon category

* Ends.  In a ribbon graph compatible with labelled points `X` of the incoming part of the
  boundary and `Y` of the outgoing part, the labelled points lie on their parts of the boundary
  and are finitely many; each is a point of a ribbon which has the label as colour and the
  framing vector of the point as framing there; conversely every point of a ribbon on the
  boundary is a labelled point whose label is the colour of the ribbon; a point carries one
  label.  Ribbons run into the manifold on the incoming part and out of it on the outgoing part:
  a graph without coupons and without outgoing ends has no incoming ends, and conversely.  When
  a labelled point is not on its part of the boundary there is no compatible graph and the
  module is zero.  In a manifold whose dimension is not three only the empty graph is left.
* The slab.  The slab `ℝ² × [0, 1]` is an oriented 3-manifold whose boundary consists of the
  bottom plane, its incoming part, and the top plane.  The vertical ribbons over the points of a
  boundary of the square form a compatible graph, with explicit labelled points; every
  expression in elementary graphs whose ends are all directed upwards draws one, for instance a
  coupon with one leg below and one leg above.  A labelled point of the incoming part on the top
  plane admits no compatible graph.
* Isotopy.  It is an equivalence relation containing the ambient isotopies which fix the
  boundary; the constant isotopy is one; isotopic graphs have ribbons and coupons of the same
  colours, and in a Hausdorff manifold join the same points of the boundary; a straight leg may
  be bent.
* Without boundary.  A graph compatible with no labelled points is a ribbon graph without ends;
  in a manifold without boundary the compatible graphs, their isotopies, their relations and the
  module are those of the skein module, so that in space the unknot coloured by `X` is `d` times
  the empty graph
  when its evaluation is `d` times the identity, and is not isotopic to the empty graph; a graph
  of space is isotopic to its translates.
* The module.  The classes of the graphs span it, isotopic graphs have the same class, every
  instance of the skein relation in a cube holds; when the twist is not a ribbon structure there
  are no relations, no class of a graph is zero, and graphs with the same class join the same
  points of the boundary.
* Relations with ends.  In the slab, for a ribbon structure, the graphs drawn by the stacks
  `A ≫ (D i ≫ B)` of expressions, with ends on the two planes, satisfy every linear relation
  between the evaluations of the `D i`.  For the graphs with one end on each plane: coupons
  add, scalars come out of them, the coupon of the zero morphism is zero (and is not zero when
  the twist is not a ribbon structure), two coupons joined by a ribbon are the coupon of the
  composite, the coupon of an identity may be removed, a full twist is the coupon of `θ` and is
  the scalar `t` when `θ` is `t` on the colour, and the two full twists cancel; for two ribbons,
  crossing and crossing back is removed and the double crossing is the coupon of the double
  braiding.
* A ribbon category with a non-zero module.  For the pointed category of a bicharacter with
  values in `ℤ/2`, whose morphisms are the scalars `0` and `1`, and any twist, so for its ribbon
  structures, a linear form on the relative skein module over `ℤ/2` is `1` on the graphs whose
  coupons are all coloured by `1` and `0` on the other graphs.  For a ribbon structure: in the
  slab the coupon coloured by `f` is zero exactly when `f` is; the quadratic form of the
  bicharacter is a ribbon structure, for which the vertical ribbon is not zero; in space the
  unknot has the class of the empty graph, which is not zero.
-/

namespace RibbonSkein.RelativeRibbonSanity

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Bin : Set M}
  {X Y : Set (Σ x : M, TangentSpace I x × V)}

/-! ### Ends -/

/-- Test. A labelled point of the incoming part lies on the boundary of the manifold, in the
incoming part. -/
theorem fst_mem_of_mem_left (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ X) : z.1 ∈ I.boundary M ∩ Bin :=
  T.fst_mem_of_mem_left hz

/-- Test. A labelled point of the outgoing part lies on the boundary of the manifold, outside
the incoming part. -/
theorem fst_mem_of_mem_right (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ Y) : z.1 ∈ I.boundary M \ Bin :=
  T.fst_mem_of_mem_right hz

/-- Test. A compatible graph has finitely many ends: the sets of labelled points are finite. -/
theorem finite_left_and_right (T : RelativeGraph V o Bin X Y) : X.Finite ∧ Y.Finite :=
  ⟨T.finite_left, T.finite_right⟩

/-- Test. Every labelled point of the incoming part is the end of a ribbon: it is a point of a
ribbon of the graph, which has the label as its colour and the framing vector of the point as
its framing there. -/
theorem exists_mem_figure_of_mem_left (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ X) :
    ∃ τ : TangentSpace I z.1,
      (⟨z.1, τ, z.2.1, z.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) ∈ T.figure.1 :=
  T.exists_mem_figure_of_mem_left hz

/-- Test. Every labelled point of the outgoing part is the end of a ribbon, which has the label
as its colour and the framing vector of the point as its framing there. -/
theorem exists_mem_figure_of_mem_right (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ Y) :
    ∃ τ : TangentSpace I z.1,
      (⟨z.1, τ, z.2.1, z.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) ∈ T.figure.1 :=
  T.exists_mem_figure_of_mem_right hz

/-- Test. The graph meets the incoming part of the boundary in labelled points only: a point of
a ribbon on the incoming part is a labelled point, and its label is the colour of the ribbon. -/
theorem exists_mem_left_of_mem_figure (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × V} (hz : z ∈ T.figure.1)
    (hx : z.1 ∈ I.boundary M ∩ Bin) :
    ∃ v : TangentSpace I z.1, (⟨z.1, v, z.2.2.2⟩ : Σ x : M, TangentSpace I x × V) ∈ X :=
  T.exists_mem_left_of_mem_figure hz hx

/-- Test. The graph meets the outgoing part of the boundary in labelled points only: a point of
a ribbon on the outgoing part is a labelled point, and its label is the colour of the ribbon. -/
theorem exists_mem_right_of_mem_figure (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × V} (hz : z ∈ T.figure.1)
    (hx : z.1 ∈ I.boundary M \ Bin) :
    ∃ v : TangentSpace I z.1, (⟨z.1, v, z.2.2.2⟩ : Σ x : M, TangentSpace I x × V) ∈ Y :=
  T.exists_mem_right_of_mem_figure hz hx

/-- Test. A point of the boundary carries at most one label and one framing: two labelled points
of the incoming part at the same point are equal. -/
theorem eq_of_mem_left (T : RelativeGraph V o Bin X Y) {z z' : Σ x : M, TangentSpace I x × V}
    (hz : z ∈ X) (hz' : z' ∈ X) (h : z.1 = z'.1) : z = z' :=
  T.eq_of_mem_left hz hz' h

/-- Test. Ribbons that begin on the incoming part run into the manifold: in a graph without
coupons and without ends on the outgoing part no ribbon begins on the incoming part. -/
theorem left_eq_empty_of_no_coupons (T : RelativeGraph V o Bin X ∅) (h : T.figure.2 = ∅) :
    X = ∅ :=
  T.left_eq_empty_of_no_coupons h

/-- Test. Ribbons that end on the outgoing part run out of the manifold: in a graph without
coupons and without ends on the incoming part no ribbon ends on the outgoing part. -/
theorem right_eq_empty_of_no_coupons (T : RelativeGraph V o Bin ∅ Y) (h : T.figure.2 = ∅) :
    Y = ∅ :=
  T.right_eq_empty_of_no_coupons h

/-- Test. The ends on the incoming part and the ends on the outgoing part are at different
points of the boundary. -/
theorem fst_ne_of_mem_left_of_mem_right (T : RelativeGraph V o Bin X Y)
    {z z' : Σ x : M, TangentSpace I x × V} (hz : z ∈ X) (hz' : z' ∈ Y) : z.1 ≠ z'.1 :=
  T.fst_ne_of_mem_left_of_mem_right hz hz'

/-- Non-example. When a labelled point of the incoming part is not a point of the boundary in
the incoming part, no ribbon graph is compatible with the labelled points. -/
theorem isEmpty_relativeGraph_of_notMem {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ X)
    (h : z.1 ∉ I.boundary M ∩ Bin) : IsEmpty (RelativeGraph V o Bin X Y) :=
  RelativeGraph.isEmpty_of_mem_left hz h

/-- Non-example. When a labelled point of the outgoing part is a point of the interior or of the
incoming part, no ribbon graph is compatible with the labelled points. -/
theorem isEmpty_relativeGraph_of_notMem_right {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ Y)
    (h : z.1 ∉ I.boundary M \ Bin) : IsEmpty (RelativeGraph V o Bin X Y) :=
  RelativeGraph.isEmpty_of_mem_right hz h

/-- Non-example. In a manifold whose dimension is not three the only compatible graph is the
empty graph, and only when there is no labelled point. -/
theorem eq_empty_of_finrank_ne (h : Module.finrank ℝ E ≠ 3) (T : RelativeGraph V o Bin X Y) :
    T.figure = (∅, ∅) ∧ X = ∅ ∧ Y = ∅ :=
  T.eq_empty_of_finrank_ne h

/-- Non-example. A manifold without boundary has no ribbon graph with an end: the sets of
labelled points of a compatible graph are empty. -/
theorem eq_empty_of_boundary_eq_empty (hM : I.boundary M = ∅) (T : RelativeGraph V o Bin X Y) :
    X = ∅ ∧ Y = ∅ := by
  refine ⟨eq_empty_of_forall_notMem fun z hz => ?_, eq_empty_of_forall_notMem fun z hz => ?_⟩
  · have h := (T.fst_mem_of_mem_left hz).1
    rw [hM] at h
    exact h
  · have h := (T.fst_mem_of_mem_right hz).1
    rw [hM] at h
    exact h

/-! ### The slab -/

/-- Example. The boundary of the slab `ℝ² × [0, 1]` consists of its points of height `0`, the
bottom plane, and of height `1`, the top plane. -/
theorem mem_boundary_slab_iff (x : SlabSpace) :
    x ∈ slabModel.boundary SlabSpace ↔
      (x : ℝ × ℝ × ℝ).2.2 = 0 ∨ (x : ℝ × ℝ × ℝ).2.2 = 1 :=
  RibbonGraphB.mem_boundary_slab_iff x

/-- Example. In the slab, with the bottom plane as incoming part, the vertical ribbons over the
points of a boundary of the square, all directed upwards, form a ribbon graph compatible with
these points on the bottom plane and on the top plane: it has no coupon, and its ribbons are
the vertical segments, with the colours and framings of the points. -/
theorem exists_relativeGraph_cylinder (A : Boundary V) (hA : ∀ a ∈ A.pts, a.2.2.2 = true) :
    ∃ T : RelativeGraph V slabOrientation slabBottom (slabLabels false A) (slabLabels true A),
      T.figure = Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab) A.cylinder := by
  obtain ⟨D, hD⟩ := exists_diagram_cylinder A
  exact ⟨slabGraph D hA hA,
    congrArg (Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab)) hD⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Value. The point of colour `c` at the centre of the square, framed by the first coordinate
direction, gives on the bottom plane of the slab the labelled point `(1 / 2, 1 / 2, 0)` with the
framing vector `(1, 0, 0)` and the label `c`, and on the top plane the labelled point
`(1 / 2, 1 / 2, 1)`. -/
theorem slabLabels_point (c : V) (top : Bool) :
    slabLabels top (RibbonDiagramB.point (c, true)) =
      {(⟨slabClamp (1 / 2, 1 / 2, level top), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
        Σ x : SlabSpace, TangentSpace slabModel x × V)} :=
  image_singleton

/-- Example. A single vertical ribbon of colour `c` in the slab, from the labelled point
`(1 / 2, 1 / 2, 0)` of the bottom plane to the labelled point `(1 / 2, 1 / 2, 1)` of the top
plane, both labelled by `c`: a compatible graph exists. -/
theorem nonempty_relativeGraph_strand (c : V) :
    Nonempty (RelativeGraph V slabOrientation slabBottom
      {(⟨slabClamp (1 / 2, 1 / 2, level false), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
        Σ x : SlabSpace, TangentSpace slabModel x × V)}
      {(⟨slabClamp (1 / 2, 1 / 2, level true), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
        Σ x : SlabSpace, TangentSpace slabModel x × V)}) := by
  obtain ⟨T, -⟩ := exists_relativeGraph_cylinder (RibbonDiagramB.point (c, true))
    (by rintro _ rfl; rfl)
  rw [slabLabels_point, slabLabels_point] at T
  exact ⟨T⟩

/-- Example. Every expression in elementary graphs whose ends are all directed upwards draws a
ribbon graph in the slab, compatible with the points of its source row on the bottom plane and
of its target row on the top plane. -/
theorem exists_relativeGraph_of_diagram {P Q : FreeMonoidalCategory (V × Bool)}
    (D : RibbonDiagramB V P Q) (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true) :
    ∃ T : RelativeGraph V slabOrientation slabBottom
        (slabLabels false (RibbonDiagramB.boundary P)) (slabLabels true (RibbonDiagramB.boundary Q)),
      T.figure = Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab) D.figure := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  exact ⟨slabGraph E hP hQ,
    congrArg (Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab)) hE⟩

/-- Example. A coupon coloured by a morphism `f : c ⟶ d`, with a ribbon of colour `c` from the
bottom plane of the slab to its bottom base and a ribbon of colour `d` from its top base to the
top plane: a graph compatible with one point labelled `c` on the incoming part and one point
labelled `d` on the outgoing part. -/
theorem nonempty_relativeGraph_coupon {c d : V} (f : c ⟶ d) :
    ∃ T : RelativeGraph V slabOrientation slabBottom
        {(⟨slabClamp (1 / 2, 1 / 2, level false), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
          Σ x : SlabSpace, TangentSpace slabModel x × V)}
        {(⟨slabClamp (1 / 2, 1 / 2, level true), ((1, 0, 0) : ℝ × ℝ × ℝ), d⟩ :
          Σ x : SlabSpace, TangentSpace slabModel x × V)},
      T.figure.2.Nonempty := by
  obtain ⟨T, hT⟩ := exists_relativeGraph_of_diagram
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (c, true)) (FreeMonoidalCategory.of (d, true)) f)
    (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
  have hne : T.figure.2.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, hT, Figure.imageWithin_snd_eq_empty_iff]
    intro h
    have hmem : ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (c, true))
        (FreeMonoidalCategory.of (d, true)) f).figure.2).Nonempty :=
      ⟨_, Or.inr (mem_singleton _)⟩
    rw [h] at hmem
    exact not_nonempty_empty hmem
  revert T
  rw [show RibbonDiagramB.boundary (FreeMonoidalCategory.of (c, true)) =
    RibbonDiagramB.point (c, true) from rfl, show RibbonDiagramB.boundary
    (FreeMonoidalCategory.of (d, true)) = RibbonDiagramB.point (d, true) from rfl,
    slabLabels_point, slabLabels_point]
  exact fun T _ hne => ⟨T, hne⟩

/-- Non-example. A labelled point of the incoming part which lies on the top plane of the slab
admits no compatible graph: ribbons begin on the bottom plane. -/
theorem isEmpty_relativeGraph_top (c : V) (Y : Set (Σ x : SlabSpace, TangentSpace slabModel x × V)) :
    IsEmpty (RelativeGraph V slabOrientation slabBottom
      {(⟨slabClamp (1 / 2, 1 / 2, 1), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
        Σ x : SlabSpace, TangentSpace slabModel x × V)} Y) := by
  refine RelativeGraph.isEmpty_of_mem_left (mem_singleton _) fun h => ?_
  have h1 : ((slabClamp (1 / 2, 1 / 2, 1) : SlabSpace) : ℝ × ℝ × ℝ).2.2 = 0 := h.2
  rw [coe_slabClamp_of_mem (by norm_num)] at h1
  norm_num at h1

/-! ### Isotopy -/

/-- Test. Isotopy of ribbon graphs with given ends is an equivalence relation. -/
theorem isotopic_equivalence :
    Equivalence (RelativeGraph.Isotopic : RelativeGraph V o Bin X Y → _ → Prop) :=
  ⟨RelativeGraph.Isotopic.refl, RelativeGraph.Isotopic.symm, RelativeGraph.Isotopic.trans⟩

/-- Test. Ribbon graphs related by an ambient isotopy fixing the boundary are isotopic. -/
theorem isotopic_of_isAmbientIsotopy {Φ : ℝ → M → M} {T T' : RelativeGraph V o Bin X Y}
    (h : RelativeGraph.IsAmbientIsotopy Φ T T') : RelativeGraph.Isotopic T T' :=
  h.isotopic

/-- Test. An ambient isotopy ends by mapping the points of the first graph onto the points of the
second. -/
theorem isAmbientIsotopy_image_points {Φ : ℝ → M → M} {T T' : RelativeGraph V o Bin X Y}
    (h : RelativeGraph.IsAmbientIsotopy Φ T T') :
    Φ 1 '' ManifoldFigure.points T.figure = ManifoldFigure.points T'.figure :=
  h.points_eq.symm

/-- Example. The constant family of identity maps is an ambient isotopy from a graph to itself. -/
theorem isAmbientIsotopy_id (T : RelativeGraph V o Bin X Y) :
    RelativeGraph.IsAmbientIsotopy (fun _ : ℝ => (id : M → M)) T T :=
  RelativeGraph.isAmbientIsotopy_id T

/-- Test. Isotopic graphs have ribbons of the same colours. -/
theorem isotopic_colours_eq {T T' : RelativeGraph V o Bin X Y}
    (h : RelativeGraph.Isotopic T T') :
    {c | ∃ z ∈ T.figure.1, z.2.2.2 = c} = {c | ∃ z ∈ T'.figure.1, z.2.2.2 = c} :=
  h.colours_eq

/-- Test. Isotopic graphs have coupons of the same colours. -/
theorem isotopic_couponColours_eq {T T' : RelativeGraph V o Bin X Y}
    (h : RelativeGraph.Isotopic T T') :
    {a | ∃ w ∈ T.figure.2, w.2 = a} = {a | ∃ w ∈ T'.figure.2, w.2 = a} :=
  h.couponColours_eq

/-- Test. In a Hausdorff manifold isotopic graphs join the same points of the boundary: two
points of the boundary of `M` lie in one connected component of the set of points of a graph
exactly when they lie in one connected component of the set of points of an isotopic graph. -/
theorem isotopic_mem_connectedComponentIn_iff [T2Space M] {T T' : RelativeGraph V o Bin X Y}
    (h : RelativeGraph.Isotopic T T') {x y : M} (hx : x ∈ I.boundary M) (hy : y ∈ I.boundary M) :
    y ∈ connectedComponentIn (ManifoldFigure.points T.figure) x ↔
      y ∈ connectedComponentIn (ManifoldFigure.points T'.figure) x :=
  h.mem_connectedComponentIn_iff hx hy

/-! ### Without boundary: the skein module -/

/-- Test. A ribbon graph compatible with no labelled points is a ribbon graph without ends, in
any oriented manifold: there is a ribbon graph without ends with the same ribbons and
coupons. -/
theorem exists_embeddedRibbonGraph_figure_eq (T : RelativeGraph V o Bin ∅ ∅) :
    ∃ S : InManifold V o, InManifold.figure (C := V) (o := o) S = T.figure :=
  ⟨T.toClosed, rfl⟩

/-- Test. In a manifold without boundary every ribbon graph without ends is a graph compatible
with no labelled points, with the same ribbons and coupons. -/
theorem exists_relativeGraph_figure_eq (hM : I.boundary M = ∅) (S : InManifold V o) :
    ∃ T : RelativeGraph V o Bin ∅ ∅, T.figure = InManifold.figure (C := V) (o := o) S :=
  ⟨RelativeGraph.ofClosed Bin hM S, rfl⟩

/-- Test. In a manifold without boundary two graphs compatible with no labelled points are
isotopic exactly when they are isotopic as ribbon graphs without ends. -/
theorem isotopic_iff_toClosed (hM : I.boundary M = ∅) {T T' : RelativeGraph V o Bin ∅ ∅} :
    RelativeGraph.Isotopic T T' ↔ EmbeddedRibbonGraph.Isotopic T.toClosed T'.toClosed :=
  RelativeGraph.isotopic_iff_toClosed hM

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

/-- Value. For a manifold without boundary the relative skein module with no labelled points is
the skein module: a linear equivalence carries the class of every graph to the class of the same
graph as a ribbon graph without ends. -/
theorem exists_linearEquiv_skeinModule (hM : I.boundary M = ∅) :
    ∃ e : relativeSkeinModule k θ o Bin ∅ ∅ ≃ₗ[k] skeinModule k θ o,
      ∀ T : RelativeGraph V o Bin ∅ ∅,
        e (relativeSkeinModule.mk k θ T) = skeinModule.mk k θ T.toClosed :=
  ⟨relativeSkeinModule.closedEquiv k θ Bin hM, relativeSkeinModule.closedEquiv_mk hM⟩

/-- Test. For a manifold without boundary the skein relations between the graphs compatible with
no labelled points are the skein relations of the skein module, which are taken in the oriented
cubes of `(M, o)`: the bijection of isotopy classes carries the one set onto the other. -/
theorem image_relativeRelations_eq_relations (hM : I.boundary M = ∅) :
    (Finsupp.domLCongr (RelativeGraph.classEquiv Bin hM) :
        (RelativeGraph.Class V o Bin ∅ ∅ →₀ k) ≃ₗ[k] _) ''
      relativeRelations (k := k) θ o Bin ∅ ∅ = relations (k := k) θ o :=
  relativeSkeinModule.map_relativeRelations hM

/-- Space has no boundary. -/
theorem boundary_space : (𝓘(ℝ, ℝ × ℝ × ℝ)).boundary (ℝ × ℝ × ℝ) = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The closure of a strand of colour `c` directed upwards: a diagram of the unknot. -/
noncomputable abbrev unknotDiagram (c : V) :
    RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.id (FreeMonoidalCategory.of (c, true))).closure

/-- The unknot of space coloured by `c`, as a graph compatible with no labelled points. -/
noncomputable abbrev unknot (c : V) :
    RelativeGraph V spaceManifoldOrientation (∅ : Set (ℝ × ℝ × ℝ)) ∅ ∅ :=
  RelativeGraph.ofClosed ∅ boundary_space
    (drawnGraph (unknotDiagram c) (RibbonDiagramB.isDrawn_closure_id c))

/-- The empty graph of space, as a graph compatible with no labelled points. -/
noncomputable abbrev emptyGraph :
    RelativeGraph V spaceManifoldOrientation (∅ : Set (ℝ × ℝ × ℝ)) ∅ ∅ :=
  RelativeGraph.ofClosed ∅ boundary_space
    (drawnGraph (RibbonDiagramB.id FreeMonoidalCategory.unit) (RibbonDiagramB.isDrawn_id _))

/-- Value. In the relative skein module of space, with no labelled points, the unknot coloured
by `c` is `d` times the empty graph when the evaluation of the unknot is `d` times the identity
of the unit object: the value it has in the skein module of space. -/
theorem mk_unknot (hθ : TensorCat.IsRibbon θ) (c : V) (d : k)
    (h : RibbonDiagramB.eval θ (unknotDiagram c) = d • 𝟙 (𝟙_ V)) :
    relativeSkeinModule.mk k θ (unknot c) =
      d • relativeSkeinModule.mk k θ (emptyGraph (V := V)) := by
  apply (relativeSkeinModule.closedEquiv k θ (∅ : Set (ℝ × ℝ × ℝ)) boundary_space).injective
  rw [map_smul, relativeSkeinModule.closedEquiv_mk, relativeSkeinModule.closedEquiv_mk]
  have e1 : (unknot c).toClosed =
      drawnGraph (unknotDiagram c) (RibbonDiagramB.isDrawn_closure_id c) :=
    (RelativeGraph.closedEquiv ∅ boundary_space).right_inv _
  have e2 : (emptyGraph (V := V)).toClosed =
      drawnGraph (RibbonDiagramB.id FreeMonoidalCategory.unit) (RibbonDiagramB.isDrawn_id _) :=
    (RelativeGraph.closedEquiv ∅ boundary_space).right_inv _
  rw [e1, e2]
  exact mk_drawnGraph_eq_smul hθ _ _ d h

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- Non-example. The unknot of space is not isotopic to the empty graph. -/
theorem not_isotopic_unknot_emptyGraph (c : V) :
    ¬ RelativeGraph.Isotopic (unknot c) (emptyGraph (V := V)) := by
  intro h
  have h1 := h.colours_eq
  have h2 : c ∈ {c' | ∃ z ∈ (unknot c).figure.1, z.2.2.2 = c'} := by
    change c ∈ ManifoldFigure.colours (InManifold.figure
      (drawnGraph (unknotDiagram c) (RibbonDiagramB.isDrawn_closure_id c)))
    rw [figure_drawnGraph, ManifoldFigure.colours_image]
    exact RibbonDiagramB.strandColours_subset_colours_figure _
      (RibbonDiagramB.mem_strandColours_closure _)
  rw [h1] at h2
  change c ∈ ManifoldFigure.colours (InManifold.figure
    (drawnGraph (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB V _ _)
      (RibbonDiagramB.isDrawn_id _))) at h2
  rw [figure_drawnGraph, ManifoldFigure.colours_image, figure_id_unit] at h2
  obtain ⟨z, hz, -⟩ := h2
  exact hz

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- Example. A graph of space compatible with no labelled points is isotopic to each of its
translates: some compatible graph has as points the translates by `v` of the points of the
graph, and is isotopic to it. -/
theorem exists_isotopic_translate {Bin : Set (ℝ × ℝ × ℝ)}
    (T : RelativeGraph V spaceManifoldOrientation Bin ∅ ∅) (v : ℝ × ℝ × ℝ) :
    ∃ T' : RelativeGraph V spaceManifoldOrientation Bin ∅ ∅,
      ManifoldFigure.points T'.figure = (fun p => p + v) '' ManifoldFigure.points T.figure ∧
        RelativeGraph.Isotopic T T' := by
  have e : (RelativeGraph.ofClosed Bin boundary_space (InManifold.mapDiffeomorph T.toClosed
      (spaceTranslation v) (preserves_spaceTranslation v))).toClosed =
      InManifold.mapDiffeomorph T.toClosed (spaceTranslation v) (preserves_spaceTranslation v) :=
    (RelativeGraph.closedEquiv Bin boundary_space).right_inv _
  refine ⟨RelativeGraph.ofClosed Bin boundary_space (InManifold.mapDiffeomorph T.toClosed
    (spaceTranslation v) (preserves_spaceTranslation v)), ?_, ?_⟩
  · change ManifoldFigure.points (InManifold.figure (InManifold.mapDiffeomorph T.toClosed
      (spaceTranslation v) (preserves_spaceTranslation v))) = _
    rw [← EmbeddedRibbonGraph.support_eq_points, InManifold.mapDiffeomorph_support,
      EmbeddedRibbonGraph.support_eq_points]
    rfl
  · rw [RelativeGraph.isotopic_iff_toClosed boundary_space, e]
    exact EmbeddedRibbonGraph.isotopic_spaceTranslation T.toClosed v

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- Example. In space, with no labelled points, the closure of a coupon with a straight leg is
isotopic to the one with a bent leg. -/
theorem isotopic_straight_bent (c : V) (f : c ⟶ c)
    (T T' : RelativeGraph V spaceManifoldOrientation (∅ : Set (ℝ × ℝ × ℝ)) ∅ ∅)
    (hT : T.figure = (BentLeg.straight c f).figure)
    (hT' : T'.figure = (BentLeg.bent c f).figure) : RelativeGraph.Isotopic T T' := by
  obtain rfl : T = RelativeGraph.ofClosed ∅ boundary_space (BentLeg.straight c f) :=
    RelativeGraph.ext hT
  obtain rfl : T' = RelativeGraph.ofClosed ∅ boundary_space (BentLeg.bent c f) :=
    RelativeGraph.ext hT'
  exact (RelativeGraph.isDrawnIsotopy_ofClosed boundary_space
    (S := BentLeg.straight c f) (S' := BentLeg.bent c f)
    (EmbeddedRibbonGraph.isDrawnIsotopy_iff.2 ⟨spaceDrawing (BentLeg.diagram c f 0 (left_mem_Icc.2 zero_le_one)),
      spaceDrawing (BentLeg.diagram c f 1 (right_mem_Icc.2 zero_le_one)), BentLeg.family c f, rfl,
      rfl, BentLeg.family_diagram c f 0 _, BentLeg.family_diagram c f 1 _,
      fun _ _ => subset_univ _, rfl, rfl⟩)).isotopic

/-! ### The module -/

/-- Test. Isotopic graphs have the same class in the relative skein module. -/
theorem mk_eq_mk_of_isotopic {T T' : RelativeGraph V o Bin X Y}
    (h : RelativeGraph.Isotopic T T') :
    relativeSkeinModule.mk k θ T = relativeSkeinModule.mk k θ T' :=
  relativeSkeinModule.mk_eq_of_isotopic h

/-- Example. The classes do not tell a graph from its translates: for a graph of space
compatible with no labelled points and a vector `v`, some compatible graph has as points the
translates by `v` of the points of the graph, and the same class in the relative skein module,
whatever the twist. -/
theorem exists_mk_eq_mk_translate {Bin : Set (ℝ × ℝ × ℝ)}
    (T : RelativeGraph V spaceManifoldOrientation Bin ∅ ∅) (v : ℝ × ℝ × ℝ) :
    ∃ T' : RelativeGraph V spaceManifoldOrientation Bin ∅ ∅,
      ManifoldFigure.points T'.figure = (fun p => p + v) '' ManifoldFigure.points T.figure ∧
        relativeSkeinModule.mk k θ T = relativeSkeinModule.mk k θ T' := by
  obtain ⟨T', h1, h2⟩ := exists_isotopic_translate T v
  exact ⟨T', h1, mk_eq_mk_of_isotopic h2⟩

/-- Test. An instance of the skein relation in an oriented coordinate cube, between the figures
of graphs with the same ends, holds in the relative skein module. -/
theorem sum_smul_mk_eq_zero_of_isCubeRelation {n : ℕ} {c : Fin n → k}
    {T : Fin n → RelativeGraph V o Bin X Y} {β : ℝ × ℝ × ℝ → M}
    {P Q : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V P Q}
    (h : IsCubeRelation θ o c (fun i => (T i).figure) β D) :
    ∑ i, c i • relativeSkeinModule.mk k θ (T i) = 0 :=
  relativeSkeinModule.sum_smul_mk_eq_zero h

/-- Test. The classes of the compatible graphs span the relative skein module. -/
theorem span_range_mk_eq_top :
    Submodule.span k (range (relativeSkeinModule.mk k θ :
      RelativeGraph V o Bin X Y → relativeSkeinModule k θ o Bin X Y)) = ⊤ :=
  relativeSkeinModule.span_range_mk

/-- Test. When `θ` is not a ribbon structure there are no skein relations. -/
theorem relativeRelations_eq_empty (hθ : ¬ TensorCat.IsRibbon θ) :
    relativeRelations (k := k) θ o Bin X Y = ∅ :=
  relativeRelations_eq_empty_of_not_isRibbon hθ

/-- Test. When `θ` is not a ribbon structure the class of a graph is not zero, over a ring with
`1 ≠ 0`: the module is free on the isotopy classes. -/
theorem mk_ne_zero [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ)
    (T : RelativeGraph V o Bin X Y) : relativeSkeinModule.mk k θ T ≠ 0 :=
  relativeSkeinModule.mk_ne_zero_of_not_isRibbon hθ T

/-- Test. When `θ` is not a ribbon structure, over a ring with `1 ≠ 0`, two graphs with the same
class in the relative skein module of a Hausdorff manifold join the same points of the boundary. -/
theorem mem_connectedComponentIn_of_mk_eq_mk [T2Space M] [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ)
    {T T' : RelativeGraph V o Bin X Y}
    (h : relativeSkeinModule.mk k θ T = relativeSkeinModule.mk k θ T') {x y : M}
    (hx : x ∈ I.boundary M) (hy : y ∈ I.boundary M)
    (hxy : y ∈ connectedComponentIn (ManifoldFigure.points T.figure) x) :
    y ∈ connectedComponentIn (ManifoldFigure.points T'.figure) x :=
  relativeSkeinModule.mem_connectedComponentIn_of_mk_eq_mk hθ h hx hy hxy

/-- Non-example. When a labelled point of the incoming part is not a point of the boundary in
the incoming part, the relative skein module is zero. -/
theorem subsingleton_relativeSkeinModule_of_notMem {z : Σ x : M, TangentSpace I x × V}
    (hz : z ∈ X) (h : z.1 ∉ I.boundary M ∩ Bin) :
    Subsingleton (relativeSkeinModule k θ o Bin X Y) :=
  haveI := RelativeGraph.isEmpty_of_mem_left (o := o) (Y := Y) hz h
  relativeSkeinModule.subsingleton_of_isEmpty

/-- Non-example. When a labelled point of the outgoing part is a point of the interior or of the
incoming part, the relative skein module is zero. -/
theorem subsingleton_relativeSkeinModule_of_notMem_right {z : Σ x : M, TangentSpace I x × V}
    (hz : z ∈ Y) (h : z.1 ∉ I.boundary M \ Bin) :
    Subsingleton (relativeSkeinModule k θ o Bin X Y) :=
  haveI := RelativeGraph.isEmpty_of_mem_right (o := o) (X := X) hz h
  relativeSkeinModule.subsingleton_of_isEmpty

/-- Non-example. A point of the incoming part carries one framing vector and one label: when two
different labelled points of the incoming part lie at the same point of the boundary, no graph
is compatible with the labelled points, and the relative skein module is zero. -/
theorem subsingleton_relativeSkeinModule_of_fst_eq {z z' : Σ x : M, TangentSpace I x × V}
    (hz : z ∈ X) (hz' : z' ∈ X) (h : z.1 = z'.1) (hne : z ≠ z') :
    Subsingleton (relativeSkeinModule k θ o Bin X Y) :=
  haveI : IsEmpty (RelativeGraph V o Bin X Y) := ⟨fun T => hne (T.eq_of_mem_left hz hz' h)⟩
  relativeSkeinModule.subsingleton_of_isEmpty

/-- Test. A ribbon that begins on the incoming part runs into the manifold, so it ends at a
coupon or on the outgoing part: when there are labelled points on the incoming part and none on
the outgoing part, the relative skein module is spanned by the classes of the graphs with a
coupon. -/
theorem span_mk_coupons_eq_top (hX : X.Nonempty) :
    Submodule.span k (relativeSkeinModule.mk k θ ''
      {T : RelativeGraph V o Bin X ∅ | T.figure.2.Nonempty}) = ⊤ := by
  have h : {T : RelativeGraph V o Bin X ∅ | T.figure.2.Nonempty} = univ :=
    eq_univ_of_forall fun T => nonempty_iff_ne_empty.2 fun h0 =>
      hX.ne_empty (T.left_eq_empty_of_no_coupons h0)
  rw [h, image_univ]
  exact relativeSkeinModule.span_range_mk

/-! ### The module of the slab -/

/-- Non-example. In the slab, with the bottom plane as incoming part, a labelled point of the
incoming part which lies on the top plane leaves no compatible graph, whatever the outgoing
points are: ribbons run into the slab from the bottom plane, and the relative skein module is
zero. -/
theorem subsingleton_relativeSkeinModule_top (c : V)
    (Y : Set (Σ x : SlabSpace, TangentSpace slabModel x × V)) :
    Subsingleton (relativeSkeinModule k θ slabOrientation slabBottom
      {(⟨slabClamp (1 / 2, 1 / 2, 1), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
        Σ x : SlabSpace, TangentSpace slabModel x × V)} Y) :=
  haveI := isEmpty_relativeGraph_top c Y
  relativeSkeinModule.subsingleton_of_isEmpty

/-- Example. In the slab the vertical ribbon of colour `c`, from the point `(1 / 2, 1 / 2, 0)`
of the bottom plane to the point `(1 / 2, 1 / 2, 1)` of the top plane, is a compatible graph
without coupons, and when the twist is not a ribbon structure its class in the relative skein
module is not zero, over a ring with `1 ≠ 0`: the module of one incoming and one outgoing point
with the same label is not zero. -/
theorem exists_mk_strand_ne_zero [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ) (c : V) :
    ∃ T : RelativeGraph V slabOrientation slabBottom
        {(⟨slabClamp (1 / 2, 1 / 2, level false), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
          Σ x : SlabSpace, TangentSpace slabModel x × V)}
        {(⟨slabClamp (1 / 2, 1 / 2, level true), ((1, 0, 0) : ℝ × ℝ × ℝ), c⟩ :
          Σ x : SlabSpace, TangentSpace slabModel x × V)},
      relativeSkeinModule.mk k θ T ≠ 0 := by
  obtain ⟨T⟩ := nonempty_relativeGraph_strand c
  exact ⟨T, mk_ne_zero hθ T⟩

/-! ### Relations between graphs with ends -/

/-- Test. Skein relations between graphs with ends.  Let `A`, `B` and `D 0, …, D (n - 1)` be
expressions in elementary graphs, the ends of `A` below and of `B` above directed upwards, such
that the stacks `A ≫ (D i ≫ B)` are defined.  These stacks draw ribbon graphs of the slab with
the same ends, on the bottom plane at the points of the source row of `A` and on the top plane
at the points of the target row of `B`.  For a ribbon structure their classes in the relative
skein module satisfy every linear relation `∑ i, c i • F(D i) = 0` between the evaluations of
the middle pieces. -/
theorem sum_smul_mk_slabDiagramGraph_comp (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    {P P' Q' Q : FreeMonoidalCategory (V × Bool)} (A : RibbonDiagramB V P P')
    (B : RibbonDiagramB V Q' Q) (D : Fin n → RibbonDiagramB V P' Q')
    (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp ((D i).comp B)) hP hQ) = 0 :=
  RibbonSkein.sum_smul_mk_slabDiagramGraph_comp hθ c A B D hP hQ h

/-- The row with the single colour `c`, directed upwards. -/
abbrev up (c : V) : FreeMonoidalCategory (V × Bool) :=
  FreeMonoidalCategory.of (c, true)

/-- The ribbon graph of the slab drawn by an expression `D` from the row `(c, +)` to the row
`(d, +)`, between a vertical ribbon of colour `c` that begins at the labelled point
`(1 / 2, 1 / 2, 0)` of the bottom plane and a vertical ribbon of colour `d` that ends at the
labelled point `(1 / 2, 1 / 2, 1)` of the top plane (`slabLabels_point`). -/
noncomputable abbrev strandGraph {c d : V} (D : RibbonDiagramB V (up c) (up d)) :
    RelativeGraph V slabOrientation slabBottom
      (slabLabels false (RibbonDiagramB.point (c, true)))
      (slabLabels true (RibbonDiagramB.point (d, true))) :=
  slabDiagramGraph ((RibbonDiagramB.id (up c)).comp (D.comp (RibbonDiagramB.id (up d))))
    (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)

/-- The ribbon graph of the slab with one coupon, coloured by `f : c ⟶ d`: a ribbon of colour
`c` from the labelled point of the bottom plane to its bottom base, and a ribbon of colour `d`
from its top base to the labelled point of the top plane. -/
noncomputable abbrev couponGraph {c d : V} (f : c ⟶ d) :
    RelativeGraph V slabOrientation slabBottom
      (slabLabels false (RibbonDiagramB.point (c, true)))
      (slabLabels true (RibbonDiagramB.point (d, true))) :=
  strandGraph (RibbonDiagramB.coupon (up c) (up d) f)

/-- Value. Coupons add in the relative skein module of a ribbon structure: the graph of the
slab whose coupon is coloured by `f + g`, with one end on each plane, is the sum of the graphs
whose coupons are coloured by `f` and by `g`. -/
theorem mk_couponGraph_add (hθ : TensorCat.IsRibbon θ) {c d : V} (f g : c ⟶ d) :
    relativeSkeinModule.mk k θ (couponGraph (f + g)) =
      relativeSkeinModule.mk k θ (couponGraph f) + relativeSkeinModule.mk k θ (couponGraph g) :=
  mk_slabDiagramGraph_comp_eq_add hθ _ _ _ _ rfl

/-- Value. Scalars come out of coupons: the graph of the slab whose coupon is coloured by
`a • f` is `a` times the graph whose coupon is coloured by `f`. -/
theorem mk_couponGraph_smul (hθ : TensorCat.IsRibbon θ) {c d : V} (a : k) (f : c ⟶ d) :
    relativeSkeinModule.mk k θ (couponGraph (a • f)) =
      a • relativeSkeinModule.mk k θ (couponGraph f) :=
  mk_slabDiagramGraph_comp_eq_smul hθ _ _ _ _ a rfl

/-- Value. For a ribbon structure the graph of the slab whose coupon is coloured by the zero
morphism is zero in the relative skein module. -/
theorem mk_couponGraph_zero (hθ : TensorCat.IsRibbon θ) (c d : V) :
    relativeSkeinModule.mk k θ (couponGraph (0 : c ⟶ d)) = 0 := by
  have h := mk_couponGraph_smul (k := k) hθ (0 : k) (0 : c ⟶ d)
  rwa [zero_smul, zero_smul] at h

/-- Non-example. When the twist is not a ribbon structure there are no relations, and the graph
of the slab whose coupon is coloured by the zero morphism is not zero, over a ring with
`1 ≠ 0`. -/
theorem mk_couponGraph_zero_ne_zero [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ) (c d : V) :
    relativeSkeinModule.mk k θ (couponGraph (0 : c ⟶ d)) ≠ 0 :=
  mk_ne_zero hθ _

/-- Value. Coupons compose: the graph of the slab with a coupon coloured by `f` below a coupon
coloured by `g`, joined by a ribbon, has the class of the graph with the single coupon coloured
by the composite `f ≫ g`. -/
theorem mk_strandGraph_coupon_comp (hθ : TensorCat.IsRibbon θ) {c d e : V} (f : c ⟶ d)
    (g : d ⟶ e) :
    relativeSkeinModule.mk k θ (strandGraph ((RibbonDiagramB.coupon (up c) (up d) f).comp
        (RibbonDiagramB.coupon (up d) (up e) g))) =
      relativeSkeinModule.mk k θ (couponGraph (f ≫ g)) :=
  mk_slabDiagramGraph_comp_eq hθ _ _ _ _ rfl

/-- Value. A coupon coloured by an identity may be removed: the graph of the slab with the
coupon coloured by `𝟙 c` has the class of the graph drawn by the vertical strand alone. -/
theorem mk_couponGraph_id (hθ : TensorCat.IsRibbon θ) (c : V) :
    relativeSkeinModule.mk k θ (couponGraph (𝟙 c)) =
      relativeSkeinModule.mk k θ (strandGraph (RibbonDiagramB.id (up c))) :=
  mk_slabDiagramGraph_comp_eq hθ _ _ _ _ rfl

/-- Value. A full twist of a ribbon of colour `c` between the two planes of the slab is the
coupon coloured by the twist `θ_c`. -/
theorem mk_strandGraph_twist (hθ : TensorCat.IsRibbon θ) (c : V) :
    relativeSkeinModule.mk k θ (strandGraph (RibbonDiagramB.twist (up c))) =
      relativeSkeinModule.mk k θ (couponGraph (θ.hom.app c)) :=
  mk_slabDiagramGraph_comp_eq hθ _ _ _ _ rfl

/-- Value. The framing relation with ends: when the twist of `c` is the scalar `t`, the ribbon
of colour `c` with a full twist, between the two planes of the slab, is `t` times the ribbon
without the twist. -/
theorem mk_strandGraph_twist_eq_smul (hθ : TensorCat.IsRibbon θ) (c : V) (t : k)
    (h : θ.hom.app c = t • 𝟙 c) :
    relativeSkeinModule.mk k θ (strandGraph (RibbonDiagramB.twist (up c))) =
      t • relativeSkeinModule.mk k θ (strandGraph (RibbonDiagramB.id (up c))) :=
  mk_slabDiagramGraph_comp_eq_smul hθ _ _ _ _ t h

/-- Value. The two full twists cancel: a ribbon between the two planes of the slab with a full
twist followed by the opposite full twist has the class of the ribbon without twists. -/
theorem mk_strandGraph_twist_twistInv (hθ : TensorCat.IsRibbon θ) (c : V) :
    relativeSkeinModule.mk k θ (strandGraph ((RibbonDiagramB.twist (up c)).comp
        (RibbonDiagramB.twistInv (up c)))) =
      relativeSkeinModule.mk k θ (strandGraph (RibbonDiagramB.id (up c))) :=
  mk_slabDiagramGraph_comp_eq hθ _ _ _ _ (θ.hom_inv_id_app c)

/-- Value. The coupons with one end on each plane of the slab give a linear map from the
morphisms `c ⟶ d` to the relative skein module of one incoming point labelled `c` and one
outgoing point labelled `d`, for a ribbon structure. -/
theorem exists_linearMap_couponGraph (hθ : TensorCat.IsRibbon θ) (c d : V) :
    ∃ L : (c ⟶ d) →ₗ[k] relativeSkeinModule k θ slabOrientation slabBottom
        (slabLabels false (RibbonDiagramB.point (c, true)))
        (slabLabels true (RibbonDiagramB.point (d, true))),
      ∀ f : c ⟶ d, L f = relativeSkeinModule.mk k θ (couponGraph f) :=
  ⟨{ toFun := fun f => relativeSkeinModule.mk k θ (couponGraph f)
     map_add' := mk_couponGraph_add hθ
     map_smul' := mk_couponGraph_smul hθ }, fun _ => rfl⟩

/-- The row of two colours `c` and `d`, both directed upwards. -/
abbrev up₂ (c d : V) : FreeMonoidalCategory (V × Bool) :=
  (up c).tensor (up d)

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- The ends of the row of two colours directed upwards are directed upwards. -/
theorem up₂_directed (c d : V) :
    ∀ a ∈ (RibbonDiagramB.boundary (up₂ c d)).pts, a.2.2.2 = true := by
  rintro _ (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) <;> rfl

/-- Value. The second Reidemeister move with ends: two ribbons of colours `c` and `d` between
the two planes of the slab which cross and cross back have the class of the two ribbons without
crossings. -/
theorem mk_crossing_crossingInv (hθ : TensorCat.IsRibbon θ) (c d : V) :
    relativeSkeinModule.mk k θ (slabDiagramGraph ((RibbonDiagramB.id (up₂ c d)).comp
        (((RibbonDiagramB.crossing (up c) (up d)).comp
          (RibbonDiagramB.crossingInv (up c) (up d))).comp (RibbonDiagramB.id (up₂ c d))))
        (up₂_directed c d) (up₂_directed c d)) =
      relativeSkeinModule.mk k θ (slabDiagramGraph ((RibbonDiagramB.id (up₂ c d)).comp
        ((RibbonDiagramB.id (up₂ c d)).comp (RibbonDiagramB.id (up₂ c d))))
        (up₂_directed c d) (up₂_directed c d)) :=
  mk_slabDiagramGraph_comp_eq hθ _ _ _ _ (β_ c d).hom_inv_id

/-- Value. The double crossing of two ribbons of colours `c` and `d` between the two planes of
the slab is the coupon coloured by the double braiding `c_{d,c} ∘ c_{c,d}`, with two ribbons
below and two ribbons above. -/
theorem mk_crossing_crossing (hθ : TensorCat.IsRibbon θ) (c d : V) :
    relativeSkeinModule.mk k θ (slabDiagramGraph ((RibbonDiagramB.id (up₂ c d)).comp
        (((RibbonDiagramB.crossing (up c) (up d)).comp
          (RibbonDiagramB.crossing (up d) (up c))).comp (RibbonDiagramB.id (up₂ c d))))
        (up₂_directed c d) (up₂_directed c d)) =
      relativeSkeinModule.mk k θ (slabDiagramGraph ((RibbonDiagramB.id (up₂ c d)).comp
        ((RibbonDiagramB.coupon (up₂ c d) (up₂ c d) ((β_ c d).hom ≫ (β_ d c).hom)).comp
          (RibbonDiagramB.id (up₂ c d))))
        (up₂_directed c d) (up₂_directed c d)) :=
  mk_slabDiagramGraph_comp_eq hθ _ _ _ _ rfl

/-! ### A ribbon category for which the module is not zero -/

section Pointed

open TensorCat TensorCat.Pointed

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}

/-- Value. The module is not zero for ribbon structures.  Take the pointed category of a
bicharacter with values in `ℤ/2`, whose morphisms are the scalars `0` and `1`.  In any oriented
manifold, for any labelled points and for any twist, so for every ribbon structure, a linear
form on the relative skein module over `ℤ/2` takes the value `1` on the class of every
compatible graph all of whose coupons are coloured by the scalar `1`, and the value `0` on the
class of every compatible graph with a coupon coloured by the scalar `0`. -/
theorem exists_linearMap_mk_pointed (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    (o : Manifold.Orientation I M) (Bin : Set M)
    (X Y : Set (Σ x : M, TangentSpace I x × Pointed b)) :
    ∃ φ : relativeSkeinModule (ZMod 2) θ o Bin X Y →ₗ[ZMod 2] ZMod 2,
      ∀ T : RelativeGraph (Pointed b) o Bin X Y,
        ((∀ w ∈ T.figure.2, scalar w.2.hom = 1) →
          φ (relativeSkeinModule.mk (ZMod 2) θ T) = 1) ∧
        ((∃ w ∈ T.figure.2, scalar w.2.hom = 0) →
          φ (relativeSkeinModule.mk (ZMod 2) θ T) = 0) := by
  classical
  refine ⟨relativeCouponForm θ o Bin X Y, fun T => ⟨fun h => ?_, ?_⟩⟩
  · rw [relativeCouponForm_mk]
    exact if_pos h
  · rintro ⟨w, hw, h0⟩
    rw [relativeCouponForm_mk]
    exact if_neg fun h : ManifoldFigure.IsUnital T.figure =>
      zero_ne_one (h0.symm.trans (h w hw))

/-- Value. Classes are told apart for a ribbon structure: for a ribbon structure on the pointed
category of a bicharacter with values in `ℤ/2`, the graph of the slab with one coupon, coloured
by `f`, and one end on each plane is zero in the relative skein module over `ℤ/2` exactly when
`f` is the zero morphism. -/
theorem mk_couponGraph_eq_zero_iff_pointed {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}
    (hθ : TensorCat.IsRibbon θ) {c d : Pointed b} (f : c ⟶ d) :
    relativeSkeinModule.mk (ZMod 2) θ (couponGraph f) = 0 ↔ f = 0 := by
  constructor
  · intro h0
    by_contra hf
    have h1 : scalar f = 1 := by
      have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      refine (h2 _).resolve_left fun h => hf (hom_ext ?_)
      rw [h]
      rfl
    refine relativeSkeinModule.mk_ne_zero_of_isUnital (θ := θ)
      ((isUnital_slabDiagramGraph_iff θ _ _ _).2 ?_) h0
    change scalar (𝟙 c ≫ f ≫ 𝟙 d) = 1
    rw [Category.id_comp, Category.comp_id, h1]
  · rintro rfl
    exact mk_couponGraph_zero hθ c d

/-- Example. The quadratic form `x ↦ b(x, x)` of a bicharacter `b` with values in `ℤ/2` is a
ribbon structure on its pointed category, and for this ribbon structure the vertical ribbon of
any colour `c` between the two planes of the slab has a non-zero class: the relative skein
module of one incoming and one outgoing point with the same label is not zero. -/
theorem mk_strandGraph_quadraticTwist_ne_zero (b : Bicharacter G (ZMod 2)) (c : Pointed b) :
    TensorCat.IsRibbon (quadraticTwist b) ∧
      relativeSkeinModule.mk (ZMod 2) (quadraticTwist b)
        (strandGraph (RibbonDiagramB.id (up c))) ≠ 0 := by
  exact ⟨isRibbon_quadraticTwist b, relativeSkeinModule.mk_ne_zero_of_isUnital
    ((isUnital_slabDiagramGraph_iff (quadraticTwist b) _ _ _).2 rfl)⟩

/-- Value. For a ribbon structure on the pointed category of a bicharacter with values in
`ℤ/2`, in the relative skein module of space over `ℤ/2` with no labelled points, the unknot of
any colour has the class of the empty graph, to which it is not isotopic, and this class is not
zero. -/
theorem mk_unknot_eq_mk_emptyGraph_pointed {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}
    (hθ : TensorCat.IsRibbon θ) (c : Pointed b) :
    relativeSkeinModule.mk (ZMod 2) θ (unknot c) =
        relativeSkeinModule.mk (ZMod 2) θ (emptyGraph (V := Pointed b)) ∧
      relativeSkeinModule.mk (ZMod 2) θ (emptyGraph (V := Pointed b)) ≠ 0 := by
  have hs : scalar (RibbonDiagramB.eval θ (unknotDiagram c)) = 1 :=
    (RibbonDiagramB.scalar_eval_eq_one_iff θ (unknotDiagram c)).2 fun a ha => by
      simp [unknotDiagram, RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
        RibbonDiagramB.couponArrows] at ha
  have h3 : RibbonDiagramB.eval θ (unknotDiagram c) = (1 : ZMod 2) • 𝟙 (𝟙_ (Pointed b)) :=
    hom_ext (by rw [hs, one_smul]; rfl)
  have h4 := mk_unknot (k := ZMod 2) hθ c 1 h3
  rw [one_smul] at h4
  exact ⟨h4, relativeSkeinModule.mk_ne_zero_of_isUnital
    ((isUnital_ofClosed_drawnGraph_iff θ _ _ _ _).2 rfl)⟩

end Pointed

end RibbonSkein.RelativeRibbonSanity
