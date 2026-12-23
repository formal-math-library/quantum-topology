/-
The skein module of a linear ribbon category in an oriented 3-manifold.
-/
import Canon.RibbonDiagram.Figure
import Canon.RibbonGraph.Deformation
import Canon.RibbonGraph.InManifold
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The skein module of a ribbon category

Let `V` be a ribbon category, linear over a commutative ring `k`, and let `(M, o)` be an oriented
3-manifold.  The skein module of `V` in `M` is the free `k`-module on the isotopy classes of
`V`-coloured ribbon graphs in `M`, divided by the skein relations: a linear combination of
graphs that agree outside an embedded oriented ball vanishes as soon as the morphisms of `V`
which the Reshetikhin–Turaev evaluation assigns to their pieces in the ball have the same linear
combination zero.

The ribbon category is a braided monoidal category `V` with right duals, preadditive and linear
over `k` with a bilinear tensor product (`MonoidalPreadditive`, `MonoidalLinear`), together with
its twist `θ : 𝟭 V ≅ 𝟭 V`; that `θ` is a ribbon structure (`TensorCat.IsRibbon`) is part of
every instance of the skein relation.

The ball is an oriented coordinate cube, and the pieces in it are drawn by expressions in
elementary graphs (`RibbonDiagramB`), on which the Reshetikhin–Turaev evaluation
`RibbonDiagramB.eval` is defined by recursion.  The relation in a cube is stated for figures in
the manifold (`RibbonGraphB.IsCubeRelation`), so that it serves for closed ribbon graphs and for
ribbon graphs with ends on the boundary alike.

## Main definitions

* `RibbonGraphB.ManifoldFigure V I M`: figures in the manifold `M`, and
  `RibbonGraphB.ManifoldFigure.part F K`, the part of a figure in a set `K`.
* `RibbonGraphB.IsOrientedCube o β`: the map `β` parametrises an oriented coordinate cube.
* `RibbonGraphB.IsCubeRelation θ o c F β D`: the figures `F i` with the coefficients `c i` form
  an instance of the skein relation in the cube `β`, where they are drawn by the expressions
  `D i`.
* `RibbonSkein.EmbeddedRibbonGraph.IsDrawnIsotopy T T'`: `T` is deformed onto `T'` through
  ribbon graphs, inside one drawing.
* `RibbonSkein.EmbeddedRibbonGraph.Isotopic`: isotopy of the `V`-coloured ribbon graphs in
  `(M, o)`, which are the graphs `RibbonGraphB.InManifold V o`, and
  `RibbonSkein.EmbeddedRibbonGraph.Class V o`, the type of isotopy classes.
* `RibbonSkein.IsRelationInstance θ o c T β D`: the graphs `T i` with the coefficients `c i` form
  an instance of the skein relation in the cube `β`, where they are drawn by the expressions
  `D i`.
* `RibbonSkein.skeinModule k θ o`: the skein module, a `k`-module, and
  `RibbonSkein.skeinModule.mk k θ T`, the class of the graph `T` in it.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (V I M) in
/-- A figure in the manifold `M`: a set of coloured points of `M` with a tangent vector and a
framing vector at each of them, and a set of coloured squares in `M`.  The figure of a ribbon
graph in `M` (`RibbonGraphB.InManifold.figure`) and the image in `M` of a figure of space
(`RibbonGraphB.Figure.image`) are figures in `M`. -/
abbrev ManifoldFigure : Type _ :=
  Set (Σ x : M, TangentSpace I x × TangentSpace I x × V) × Set ((unitSquare → M) × Arrow V)

/-- The part of a figure of the manifold `M` in the set `K`: its points which lie in `K`, with
their vectors and colours, and its squares which meet `K`. -/
def ManifoldFigure.part (F : ManifoldFigure V I M) (K : Set M) : ManifoldFigure V I M :=
  ({z ∈ F.1 | z.1 ∈ K}, {w ∈ F.2 | (range w.1 ∩ K).Nonempty})

variable [MonoidalCategory V] [RightRigidCategory V] [IsManifold I ∞ M]

/-- The map `β` of space to `M` parametrises an oriented coordinate cube of the oriented manifold
`(M, o)`: it is smooth, at every point its differential is a linear isomorphism carrying the
standard orientation of space (`RibbonGraphB.spaceOrientation`) to the orientation of `M`, and it
is injective on the closed cube `[0, 1]³`.  The image of the closed cube is then a smoothly
embedded closed ball with corners, in the interior of `M`; the images of the faces of heights
`0` and `1` are its bottom and its top. -/
def IsOrientedCube (o : Manifold.Orientation I M) (β : ℝ × ℝ × ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves o β ∧
    InjOn β (Icc 0 1)

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]

/-- The figures `F 0, …, F (n - 1)` in the oriented manifold `(M, o)`, with the coefficients
`c 0, …, c (n - 1)` in `k`, form an instance of the skein relation of the ribbon category `V`,
with twist `θ`, in the oriented coordinate cube `β`, where they are drawn by the diagrams
`D 0, …, D (n - 1)`.

* The automorphism `θ` of the identity functor is a ribbon structure on `V`: a twist compatible
  with the duals (`TensorCat.IsRibbon`).
* The figures have the same part outside the image of the closed cube `[0, 1]³`.
* The part of the figure `F i` in the image of the closed cube is the image under `β` of the
  figure drawn in the cube by the diagram `D i`, an expression in elementary graphs
  (`RibbonDiagramB.figure`); its coupons are taken with all their parametrisations
  (`RibbonGraphB.Figure.image`).  All the `D i` go from one row `X` of signed colours to one row
  `Y`, so the figures meet the boundary of the cube in the same coloured, directed and framed
  points of its bottom and of its top.
* The morphisms of `V` which the Reshetikhin–Turaev evaluation (`RibbonDiagramB.eval θ`)
  assigns to the diagrams satisfy `∑ i, c i • F(D i) = 0`. -/
def IsCubeRelation [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V)
    (o : Manifold.Orientation I M) {n : ℕ} (c : Fin n → k) (F : Fin n → ManifoldFigure V I M)
    (β : ℝ × ℝ × ℝ → M) {X Y : FreeMonoidalCategory (V × Bool)}
    (D : Fin n → RibbonDiagramB V X Y) : Prop :=
  TensorCat.IsRibbon θ ∧ IsOrientedCube o β ∧
    (∀ i j, (F i).part (β '' Icc 0 1)ᶜ = (F j).part (β '' Icc 0 1)ᶜ) ∧
    (∀ i, (F i).part (β '' Icc 0 1) = Figure.image I β (D i).figure) ∧
    ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0

end RibbonGraphB

namespace RibbonGraphB.InManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The ribbon graph `T'` of `M'` is the image of the ribbon graph `T` of `M` under the map
`φ : M → M'`, as a coloured ribbon graph.

The ribbons of `T'` are the images of those of `T`: a point is moved by `φ`, its tangent vector
and its framing vector by the differential of `φ`, and its colour is kept.  The coupons of `T'`
are the images `φ ∘ w` of those of `T`, with the same colours; as the coupons of a ribbon graph
are recorded with all their parametrisations that keep the two bases, bottom bases go to bottom
bases and top bases to top bases. -/
def IsImage (φ : M → M') (T : InManifold C o) (T' : InManifold C o') : Prop :=
  T'.strands = (fun z => ⟨φ z.1, mfderiv I I' φ z.1 z.2.1, mfderiv I I' φ z.1 z.2.2.1,
      z.2.2.2⟩) '' T.strands ∧
    T'.coupons = (fun w => (φ ∘ w.1, w.2)) '' T.coupons

end RibbonGraphB.InManifold

namespace RibbonSkein

open RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace EmbeddedRibbonGraph

variable {o : Manifold.Orientation I M}

/-- The family `Φ t : M → M`, `t : ℝ`, is an ambient isotopy of `M` that carries the ribbon graph
`T` onto the ribbon graph `T'`: the map `(t, x) ↦ Φ t x` is smooth, `Φ 0` is the identity, every
`Φ t` is a diffeomorphism of `M`, and `Φ 1` carries `T` onto `T'` as coloured ribbon graphs,
ribbons to ribbons with the same colours, directions and framings and coupons to coupons with
the same colours and bases (`RibbonGraphB.InManifold.IsImage`). -/
def IsAmbientIsotopy (Φ : ℝ → M → M) (T T' : InManifold V o) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
    (∀ t, ∃ e : M ≃ₘ^∞⟮I, I⟯ M, ⇑e = Φ t) ∧
    InManifold.IsImage (C := V) (o := o) (o' := o) (Φ 1) T T'

/-- The ribbon graph `T` is deformed onto the ribbon graph `T'` through ribbon graphs inside one
drawing: one orientation-preserving embedding of an open set of space draws `T` and `T'` from
two closed diagrams of the cube, and the second diagram is reached from the first by a smooth
deformation through ribbon diagrams inside that open set
(`RibbonGraphB.Diagram.IsDeformationWithin`).

Only the curves, framings and squares move, each smoothly; there need be no motion of the space
around them.  So a leg may change its order of contact with its coupon, which diffeomorphisms
keep. -/
def IsDrawnIsotopy (T T' : InManifold V o) : Prop :=
  ∃ P P' : InManifold.Drawing V o, P'.nhd = P.nhd ∧ P'.chart = P.chart ∧
    P.diagram.IsDeformationWithin P.nhd P'.diagram ∧ P.graph = T ∧ P'.graph = T'

/-- Two `V`-coloured ribbon graphs in `M` are isotopic: a finite chain of ribbon graphs joins
them in which each graph and the next are related, in one direction or the other, by an ambient
isotopy of `M` or by a smooth deformation through ribbon graphs inside one drawing.

An ambient isotopy is a smooth one-parameter family of diffeomorphisms of `M` starting at the
identity which moves the first graph onto the second one as a coloured ribbon graph, keeping the
colours, the directions and framings of the ribbons and the bases of the coupons
(`RibbonSkein.EmbeddedRibbonGraph.IsAmbientIsotopy`).  A deformation inside a drawing moves the
ribbons and coupons alone, smoothly and with the same colours and attachments, in an open set of
`M` which is embedded in space (`RibbonSkein.EmbeddedRibbonGraph.IsDrawnIsotopy`).  By the first
kind alone a leg that is curved against its coupon would never reach a standard position.  For
closed ribbon graphs in a closed oriented three-manifold this is isotopy through smooth families of
curves, framings and squares: `Published3.Links.ribbonGraph_isIsotopic_iff`.

See more: standard textbooks
Convention: isotopy is the equivalence generated by ambient isotopies and by smooth deformations through ribbon graphs inside one drawing (ambient ones alone keep the contact order of a leg with its coupon); diffeomorphisms need not fix ∂M nor have compact support, graphs being compact inside. -/
def Isotopic (T T' : InManifold V o) : Prop :=
  Relation.EqvGen (fun T T' : InManifold V o =>
    (∃ Φ, IsAmbientIsotopy Φ T T') ∨ IsDrawnIsotopy T T') T T'

variable (V o) in
/-- Isotopy of ribbon graphs in `M` as an equivalence relation. -/
def isotopySetoid : Setoid (InManifold V o) where
  r := Isotopic
  iseqv := Relation.EqvGen.is_equivalence _

variable (V o) in
/-- The set of isotopy classes of `V`-coloured ribbon graphs in the oriented manifold `(M, o)`,
the class of the empty graph included. -/
def Class : Type _ :=
  Quotient (isotopySetoid V o)

/-- The isotopy class of a ribbon graph in `M`. -/
def Class.mk (T : InManifold V o) : Class V o :=
  Quotient.mk (isotopySetoid V o) T

end EmbeddedRibbonGraph

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]

/-- The `V`-coloured ribbon graphs `T 0, …, T (n - 1)` in the oriented manifold `(M, o)`, with
the coefficients `c 0, …, c (n - 1)` in `k`, form an instance of the skein relation of the
ribbon category `V`, with twist `θ`, in the oriented coordinate cube `β`, where they are drawn by
the diagrams `D 0, …, D (n - 1)` (`RibbonGraphB.IsCubeRelation`, for the figures of the graphs).

Convention: the ball is an oriented coordinate cube; the pieces in it are in standard position, drawn by expressions in elementary graphs, which up to isotopy of the graphs gives all the ball relations; the ribbon category is `V` with the twist `θ`, and there is no instance unless `θ` is a ribbon structure. 

Up to isotopy of the graphs, the instances are all the relations in embedded oriented balls.  By
`RibbonSkein.exists_isRelationInstance_iff_evaluation` they are the families of ribbon graphs that
agree outside an oriented ball and show in it any ribbon graphs `P i` with the same ends, anywhere
on its bottom and its top, such that `∑ i, c i • F(P i) = 0` for the Reshetikhin–Turaev functor
`F`.  By `RibbonSkein.exists_isRelationInstance_of_ball` ribbon graphs that agree outside any closed
ball, and meet its boundary anywhere, satisfy every relation between the values of their pieces.

In detail:

* The automorphism `θ` of the identity functor is a ribbon structure on `V`
  (`TensorCat.IsRibbon`).
* The graphs coincide outside the image of the closed cube `[0, 1]³`.
* Inside it, the graph `T i` is the image under `β` of the figure drawn in the cube by the
  diagram `D i`, an expression in elementary graphs (`RibbonDiagramB.figure`).  All the `D i`
  go from one row `X` of signed colours to one row `Y`, so the graphs meet the boundary of the
  cube in the same coloured, directed and framed points of its bottom and of its top, and cross it
  there.  That the pieces are drawn is no restriction, since every ribbon graph in the cube between
  two such rows can be deformed with fixed ends to a drawn one:
  `RibbonGraphB.Diagram.exists_isDeformableTo_drawn`.
* The morphisms of `V` which the Reshetikhin–Turaev evaluation (`RibbonDiagramB.eval θ`)
  assigns to the diagrams satisfy `∑ i, c i • F(D i) = 0`.

The relation which this instance imposes in the skein module is `∑ i, c i • [T i] = 0`, between
isotopy classes: it holds as well for graphs isotopic to the `T i`, whose pieces in the ball
need not be in standard position.  The last condition says that the combination
`∑ i, c i • [D i]` of the isotopy classes of the pieces is an element of the skein relations
between the rows `X` and `Y` (`RibbonDiagramB.skeinRelations`).

See more: standard textbooks -/
def IsRelationInstance (θ : 𝟭 V ≅ 𝟭 V) (o : Manifold.Orientation I M) {n : ℕ} (c : Fin n → k)
    (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
    {X Y : FreeMonoidalCategory (V × Bool)} (D : Fin n → RibbonDiagramB V X Y) : Prop :=
  IsCubeRelation θ o c (fun i => InManifold.figure (C := V) (o := o) (T i)) β D

/-- The skein relations of the ribbon category `V`, with twist `θ`, in the oriented manifold
`(M, o)`, as elements of the free `k`-module on the isotopy classes of `V`-coloured ribbon graphs
in `M`: the combinations `∑ i, c i • [T i]` of the instances of the skein relation
(`RibbonSkein.IsRelationInstance`), for all finite families of graphs, all coefficients, all
oriented coordinate cubes and all diagrams.  There are none when `θ` is not a ribbon
structure. -/
def relations (θ : 𝟭 V ≅ 𝟭 V) (o : Manifold.Orientation I M) :
    Set (EmbeddedRibbonGraph.Class V o →₀ k) :=
  {x | ∃ (n : ℕ) (c : Fin n → k) (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
      (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
    IsRelationInstance θ o c T β D ∧
      x = ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i)}

variable (k) in
/-- The skein module of the `k`-linear ribbon category `V`, with twist `θ`, in the oriented
manifold `(M, o)`: the free `k`-module on the isotopy classes of `V`-coloured ribbon graphs in
`M`, the empty graph included, divided by the submodule generated by the skein relations.  The
skein relations are the combinations `∑ i, c i • [T i]` of graphs `T i` which coincide outside an
oriented coordinate cube of `M`, cross its boundary in the same points, and whose pieces in the
cube have Reshetikhin–Turaev evaluations `F(T i ∩ cube)` with `∑ i, c i • F(T i ∩ cube) = 0`
(`RibbonSkein.IsRelationInstance`).

See more: brochier-jordan-snyder-dualizability p.16
See more: brochier-jordan-snyder-dualizability p.17
See more: gjs-finiteness-skein-modules p.16
Convention: `k` is any commutative ring; when the twist `θ` is not a ribbon structure there are no relations and the module is free on the isotopy classes; `M` is any oriented manifold: in dimensions other than three and for the manifold without points the module is `k` on the empty graph. -/
def skeinModule (θ : 𝟭 V ≅ 𝟭 V) (o : Manifold.Orientation I M) : Type _ :=
  (EmbeddedRibbonGraph.Class V o →₀ k) ⧸ Submodule.span k (relations (k := k) θ o)

instance instAddCommGroupSkeinModule (θ : 𝟭 V ≅ 𝟭 V) (o : Manifold.Orientation I M) :
    AddCommGroup (skeinModule k θ o) :=
  Submodule.Quotient.addCommGroup (Submodule.span k (relations (k := k) θ o))

instance instModuleSkeinModule (θ : 𝟭 V ≅ 𝟭 V) (o : Manifold.Orientation I M) :
    Module k (skeinModule k θ o) :=
  Submodule.Quotient.module (Submodule.span k (relations (k := k) θ o))

variable (k) in
/-- The class of a `V`-coloured ribbon graph of `M` in the skein module. -/
def skeinModule.mk (θ : 𝟭 V ≅ 𝟭 V) {o : Manifold.Orientation I M}
    (T : InManifold V o) : skeinModule k θ o :=
  Submodule.Quotient.mk (Finsupp.single (EmbeddedRibbonGraph.Class.mk T) 1)

end RibbonSkein
