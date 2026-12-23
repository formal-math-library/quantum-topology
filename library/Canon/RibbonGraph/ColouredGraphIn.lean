/-
Recognising the coloured ribbon graphs of an oriented manifold among its figures.
-/
import Canon.RibbonGraph.InManifold

/-!
# Coloured ribbon graphs in an oriented manifold, as figures

A coloured ribbon graph in an oriented manifold is a surface made of bands, annuli and coupons,
with objects as colours of the bands and annuli and morphisms as colours of the coupons.  The
structure `RibbonGraphB.InManifold` bundles such a graph.  Here the same notion is a property of
a set of points of the manifold with its decoration: it says when a given figure is a coloured
ribbon graph, namely when it is empty or is drawn by a closed coloured ribbon diagram of the
cube through an orientation-preserving embedding of a neighbourhood of the diagram.

## Main definition

* `RibbonGraphB.IsColouredGraphIn o S R K`: the set `S`, with the coloured, directed and framed
  points `R` and the coloured squares `K`, is a coloured ribbon graph in the oriented manifold
  `(M, o)`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The set `S` of points of the oriented manifold `(M, o)`, decorated by `R` and `K`, is a
`C`-coloured ribbon graph in `M`.

A ribbon graph in `M` is a surface in `M` made of bands, annuli and coupons; a base of a band
is attached to the bottom base or to the top base of a coupon.  In a `C`-coloured ribbon graph
the bands and annuli are directed and have objects of `C` as colours, and every coupon has a
morphism of `C` as its colour.  This morphism goes from the tensor product of the objects that
the bands on the bottom base of the coupon contribute to the tensor product of those that the
bands on its top base contribute, each product taken in the order in which the bands sit along
the base.  A band contributes its colour where it is directed upwards at the coupon and the
dual of its colour where it is directed downwards (`RibbonGraphB.baseColour`).

The graph is given by what lies in `M`.

* `S` is the set of its points: the points of the cores of the bands and annuli, and the
  points of the coupons.
* `R` holds the points of the cores, each with a tangent vector in the direction of its band,
  a framing vector, which is transverse to the core and marks the preferred side of the band,
  and the colour of the band.  With a tangent vector come its positive multiples, and with a
  framing vector its positive multiples and their sums with multiples of the tangent vector.
* `K` holds the coupons: squares in `M` with their colours, each with all the parametrisations
  that keep its two bases and the direction of the bases.

The property asks that the figure be empty, or be the image of a closed `C`-coloured ribbon
diagram `Λ` of the cube (a coloured ribbon graph embedded in the open cube, with no free end)
under an orientation-preserving embedding into `M` of a neighbourhood of the diagram.  So there
are an open set `U` of space that contains the points of `Λ` and a map `ψ` of space into `M`
which, on `U`, is smooth and injective and whose differential at every point of `U` is
invertible and carries the standard orientation of space to `o`; the set `S` is the image under
`ψ` of the set of points of `Λ`, and `R` and `K` are the images of the ribbons and of the
coupons of `Λ` (`RibbonGraphB.Figure.image`: points are moved by `ψ`, tangent and framing
vectors by its differential, colours are kept, and a coupon comes with all its
parametrisations).  These are exactly the points, the ribbons and the coupons of the ribbon
graphs of `(M, o)` in the sense of the structure `RibbonGraphB.InManifold`.

See more: bcgp-non-semisimple-tqft p.7
See more: cooke-excision-skein-categories p.4
See more: gjs-finiteness-skein-modules p.15
See more: bcgp-non-semisimple-tqft p.7
Convention: a band is recorded by its core with tangent, framing and colour, a coupon as a coloured square up to parametrisation; graphs have no free ends; M of any dimension (a graph with a point forces dimension three), compact or not; C monoidal with right duals, no braiding or twist asked. -/
def IsColouredGraphIn (o : Manifold.Orientation I M) (S : Set M)
    (R : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C))
    (K : Set ((unitSquare → M) × Arrow C)) : Prop :=
  (S = ∅ ∧ R = ∅ ∧ K = ∅) ∨
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (U : Set (ℝ × ℝ × ℝ))
      (ψ : ℝ × ℝ × ℝ → M),
      IsOpen U ∧ Λ.support ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ U ∧ InjOn ψ U ∧
        (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
          spaceOrientation).PreservesAt o ψ p) ∧
        ψ '' Λ.support = S ∧ Figure.image I ψ Λ.figure = (R, K)

end RibbonGraphB
