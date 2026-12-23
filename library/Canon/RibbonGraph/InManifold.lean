/-
Coloured ribbon graphs in an oriented 3-manifold.
-/
import Canon.RibbonGraph.Monoidal
import Canon.RibbonGraph.SpaceOrientation
import Canon.Manifold.Orientation

/-!
# Ribbon graphs in an oriented 3-manifold

A coloured ribbon graph in an oriented 3-manifold `M` is a subset of `M` with its structure:
directed framed ribbons and annuli coloured by objects, and coupons coloured by morphisms.  It
is recorded here by what lies in `M` only: the set of its points, its ribbons as a set of
coloured points of `M` with a tangent vector and a framing vector, and its coupons as coloured
squares of `M`, up to their parametrisation.

Such a figure of `M` is a ribbon graph when it is empty or can be drawn: it is the image of a
closed coloured ribbon diagram of the cube under an orientation-preserving embedding into `M` of
an open set of space that contains the diagram.  A regular neighbourhood of a ribbon graph in an
oriented 3-manifold is a union of handlebodies, which embeds in space, so every ribbon graph
without free ends can be drawn.  The drawing is not part of the graph: two drawings with the
same image give the same graph.  In a closed manifold, the setting of the invariants of closed
3-manifolds, these are all the ribbon graphs, as a ribbon can end only on the boundary.  In a
manifold with boundary they are the ribbon graphs without ends; those with ends are
`RibbonSkein.RelativeGraph` and, in a bordism, `CGP.CobordismGraph`.

## Main definitions

* `RibbonGraphB.IsSameCoupon w w'`: two parametrised squares are the same coupon.
* `RibbonGraphB.Figure.image ψ F`: the image in a manifold of a figure of space.
* `RibbonGraphB.InManifold.Drawing C o`: the drawings in the oriented manifold `(M, o)`, each a
  closed ribbon diagram of the cube with an orientation-preserving embedding of a neighbourhood.
* `RibbonGraphB.InManifold C o`: `C`-coloured ribbon graphs in the oriented manifold `(M, o)`.
* `RibbonGraphB.InManifold.Drawing.graph`: the ribbon graph that a drawing draws.
* `RibbonGraphB.InManifold.support`: the set of points of such a graph.
* `RibbonGraphB.InManifold.figure`: its ribbons and coupons.
* `RibbonGraphB.InManifold.Carries φ T T'`: the map `φ` carries the graph `T` onto the graph
  `T'`, as coloured ribbon graphs.
-/

open CategoryTheory MonoidalCategory Set Module
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-- The parametrised squares `w` and `w'`, in space or in any other set `X`, are the same coupon:
`w'` is `w` after a change of parametrisation `ρ`, a homeomorphism of the unit square that
carries the bottom base `[0, 1] × {0}` onto itself and the top base `[0, 1] × {1}` onto itself,
both from left to right.  The two squares then have the same points, the same bottom base and
the same top base, and their bases are run in the same direction. -/
def IsSameCoupon {X : Type*} (w w' : unitSquare → X) : Prop :=
  ∃ ρ : unitSquare ≃ₜ unitSquare, (∀ q, w' q = w (ρ q)) ∧
    (∀ q : unitSquare, ((ρ q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((ρ q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1)) ∧
    ∀ q q' : unitSquare, (q : ℝ × ℝ).2 = (q' : ℝ × ℝ).2 →
      (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1 →
        (q : ℝ × ℝ).1 ≤ (q' : ℝ × ℝ).1 → (ρ q : ℝ × ℝ).1 ≤ (ρ q' : ℝ × ℝ).1

variable (I) in
/-- The image in the manifold `M` of a figure `F` of space under a map `ψ` of space into `M`,
which is meant to be an embedding near the figure.

Its first part is the set of the images of the coloured points of `F`: a point is moved by `ψ`,
its tangent vector and its framing vector by the differential of `ψ`, and its colour is kept.
Its second part is the set of all coloured squares of `M` that are the same coupon as the image
`ψ ∘ w` of a square `w` of `F`, with the colour of `w`: the coupons of the image, each with all
its parametrisations (`RibbonGraphB.IsSameCoupon`). -/
def Figure.image (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C) :=
  ((fun z => ⟨ψ z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.2.1, z.2.2.2⟩) '' F.1,
    {w | ∃ w₀ ∈ F.2, w.2 = w₀.2 ∧ IsSameCoupon (ψ ∘ w₀.1) w.1})

variable (C) in
/-- The drawings in the oriented manifold `(M, o)`: a drawing is a closed `C`-coloured ribbon
diagram in the cube (a coloured ribbon graph embedded in the open cube, with no free end), an
open set of space that contains the diagram, and a map of space into `M` which, on this open
set, is smooth and injective and whose differential at every point of the open set is
invertible and carries the standard orientation of space to the orientation `o`.

The three parts of a drawing `P` are `P.diagram`, `P.nhd` and `P.chart`; the map `P.chart`
matters on `P.nhd` only. -/
def InManifold.Drawing (o : Manifold.Orientation I M) : Type _ :=
  {P : Diagram (Boundary.empty : Boundary C) Boundary.empty × Set (ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ → M) //
    IsOpen P.2.1 ∧ P.1.support ⊆ P.2.1 ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ P.2.2 P.2.1 ∧
      InjOn P.2.2 P.2.1 ∧ ∀ p ∈ P.2.1,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o P.2.2 p}

namespace InManifold.Drawing

variable {o : Manifold.Orientation I M}

/-- The diagram of a drawing: the graph, drawn in the cube. -/
def diagram (P : Drawing C o) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  P.1.1

/-- The domain of a drawing: an open set of space that contains its diagram. -/
def nhd (P : Drawing C o) : Set (ℝ × ℝ × ℝ) :=
  P.1.2.1

/-- The embedding of a drawing into the manifold, which matters on its domain only. -/
def chart (P : Drawing C o) : ℝ × ℝ × ℝ → M :=
  P.1.2.2

end InManifold.Drawing

variable (C) in
/-- A `C`-coloured ribbon graph without ends in the oriented manifold `(M, o)`; for a closed
3-manifold `M`, these are the `C`-coloured ribbon graphs `T ⊂ M`.  It consists of ribbons (bands),
annuli and coupons in `M`, the ribbons and annuli coloured by objects of `C`, directed and
framed, the coupons coloured by morphisms of `C`.

It is a figure of `M`.  The set `carrier` is the set of its points.  The set `strands` records
its ribbons and annuli: it consists of the points of their cores, each with the colour of its
ribbon, a tangent vector of `M` in the direction of the ribbon and a framing vector; with a
tangent vector come its positive multiples, and with a framing vector its positive multiples
and their sums with multiples of the tangent vector.  The set `coupons` records its coupons:
squares in `M` coloured by morphisms, each with all the parametrisations that keep its two
bases and their directions (`RibbonGraphB.IsSameCoupon`).

Such a figure is a ribbon graph when it is empty, the empty graph, or can be drawn
(`exists_drawing`): there are a closed `C`-coloured ribbon diagram in the cube and an
orientation-preserving embedding into `M` of an open set of space containing the diagram, a
drawing, such that the image of the points of the diagram is `carrier` and the image of its
figure is `(strands, coupons)`.  Only the existence of a drawing is asked: the graph is its image
in `M`, and two drawings with the same image give the same graph.

A regular neighbourhood of a ribbon graph is a union of handlebodies, which embeds in space;
this is why every ribbon graph without free ends can be drawn.  In a manifold with a point the
empty graph is drawn as well; the manifold without points has no drawing, the embedding being a
map of all of space, and the empty graph is its only graph.  The manifold need not be compact
nor, for the empty graph, have dimension three.

The graph has no end and, the embedding being open, it lies in the interior of `M`; in a closed
manifold every ribbon graph is such a graph.  The graphs of a manifold with boundary whose
ribbons may end on the boundary are a second notion, `RibbonSkein.RelativeGraph`, whose terms
without ends are these graphs; in a bordism they are `CGP.CobordismGraph`, and in the cube the
ribbon diagrams `RibbonGraphB.Diagram A B`.

See more: bcgp-non-semisimple-tqft p.7; costantino-geer-patureau-surgery-non-semisimple p.46
Convention: meant for a 3-manifold `M` (else only the empty graph); the `T ⊂ M` of the invariants of closed manifolds, so no ends, also if `∂M ≠ ∅` (then `RibbonSkein.RelativeGraph`); a figure: core directions, framings, colours, coupons up to parametrisation; empty or oriented image of a cube diagram. -/
structure InManifold (o : Manifold.Orientation I M) where
  /-- The set of points of the graph. -/
  carrier : Set M
  /-- The ribbons and annuli: the points of their cores, each with a tangent vector in the
  direction of the ribbon, a framing vector and the colour of the ribbon. -/
  strands : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C)
  /-- The coupons: coloured squares, each with all its parametrisations. -/
  coupons : Set ((unitSquare → M) × Arrow C)
  /-- The figure is empty, or it can be drawn: it is the image of a closed ribbon diagram of the
  cube under an orientation-preserving embedding of a neighbourhood of the diagram. -/
  exists_drawing : (carrier = ∅ ∧ strands = ∅ ∧ coupons = ∅) ∨
    ∃ P : InManifold.Drawing C o, P.chart '' P.diagram.support = carrier ∧
      Figure.image I P.chart P.diagram.figure = (strands, coupons)

namespace InManifold

variable {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The ribbon graph that a drawing draws in the manifold: the image of the diagram under the
embedding.  Its points are the images of the points of the diagram, its ribbons are the images
of those of the diagram, with their colours, directions and framings, and its coupons are the
images of the squares of the diagram with their colours. -/
def Drawing.graph (P : Drawing C o) : InManifold C o where
  carrier := P.chart '' P.diagram.support
  strands := (Figure.image I P.chart P.diagram.figure).1
  coupons := (Figure.image I P.chart P.diagram.figure).2
  exists_drawing := Or.inr ⟨P, rfl, rfl⟩

/-- The set of points of a ribbon graph in a manifold: the points of its ribbons, annuli and
coupons.  They are the images, under the embedding of a drawing of the graph, of the points of
the diagram: of the cores of its ribbons and of the squares of its coupons.  All drawings of a
graph give the same set, the set `carrier` of the graph, and the empty graph has no point.  The
complement of this set is the space written `M ∖ T` for a ribbon graph `T` in `M`.

See more: bcgp-non-semisimple-tqft p.7
Convention: a ribbon is recorded by its core curve, so the points of a ribbon are those of its core; a coupon is a closed square; the set is compact. -/
def support (T : InManifold C o) : Set M :=
  {x | ∃ P : Drawing C o, P.graph = T ∧ x ∈ P.chart '' P.diagram.support}

/-- The figure of a ribbon graph in a manifold: its ribbons, as a set of coloured points with
tangent and framing vectors, and its coupons, as a set of coloured squares.  Two ribbon graphs
with the same figure are equal. -/
def figure (T : InManifold C o) :
    Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C) :=
  (T.strands, T.coupons)

/-- The map `φ : M → M'` carries the ribbon graph `T` of `M` onto the ribbon graph `T'` of `M'`,
as coloured ribbon graphs: ribbons go to ribbons with the same colours, directions and framings,
and coupons to coupons with the same colours, bottom bases to bottom bases and top bases to top
bases.

The ribbons of `T'` are the images of those of `T`: a point is moved by `φ`, its tangent vector
and its framing vector by the differential of `φ`, and its colour is kept.  Every coupon `w`
of `T`, moved to `φ ∘ w`, is a coupon of `T'` with the same colour, and every coupon of `T'` is
such an image of a coupon of `T` with the same colour; squares are compared as coupons
(`RibbonGraphB.IsSameCoupon`), so that their parametrisations play no role. -/
def Carries (φ : M → M') (T : InManifold C o) (T' : InManifold C o') : Prop :=
  T'.strands = (fun z => ⟨φ z.1, mfderiv I I' φ z.1 z.2.1, mfderiv I I' φ z.1 z.2.2.1,
      z.2.2.2⟩) '' T.strands ∧
    (∀ w ∈ T.coupons, ∃ w' ∈ T'.coupons, w'.2 = w.2 ∧ IsSameCoupon (φ ∘ w.1) w'.1) ∧
    ∀ w' ∈ T'.coupons, ∃ w ∈ T.coupons, w'.2 = w.2 ∧ IsSameCoupon (φ ∘ w.1) w'.1

end InManifold

end RibbonGraphB
