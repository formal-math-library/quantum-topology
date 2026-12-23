/-
Positively ordered stated tangles, and Müller's basis of the reduced stated skein algebra.
-/
import Canon.Skein.ReducedStated
import Canon.Surface.RelMulticurve

/-!
# Müller's basis of the reduced stated skein algebra

Let `S` be an oriented surface with boundary.  A stated tangle that stands vertically over a
system of disjoint simple curves and arcs of `S` is determined up to isotopy by this system, by
its states and by the order of the heights of its ends on every boundary edge.  In the positive
order the heights increase along each boundary edge in the direction that the orientation of the
surface induces on the boundary.  The positively ordered stated tangles over simple diagrams
whose states satisfy the conditions of Müller give a family of elements of the reduced stated
skein algebra, which Karuo and Korinman call Müller's basis.

The marked surfaces of the sources have a puncture on every boundary circle; they are the
punctured bordered surfaces (`Surface.IsPuncturedBordered`) and the surfaces without boundary.  On
these every boundary component is a boundary edge, along which the order has no cycles.  The
definitions make sense for every oriented surface, but the family is called a basis only for the
surfaces of the sources.

## Main definitions

* `Skein.StatedTangle.IsPositivelyOrdered o T`: the heights of the ends of `T` increase along
  every boundary edge, in the direction induced by the orientation `o`.
* `Skein.IsSimpleDiagram I D`: the subset `D` of the surface is a simple diagram, a system of
  disjoint loops and arcs without trivial components.
* `Skein.StatedTangle.IsMullerDiagram o T`: `T` stands vertically over a simple diagram, in the
  positive order, and its states satisfy Müller's conditions.
* `Skein.ReducedStatedSkein.mullerBasis o R r`: the set of the classes of these tangles in the
  reduced stated skein algebra.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The boundary point `v` of the oriented surface `S` comes before the boundary point `w` on a
boundary edge, in the direction that the orientation `o` induces on the boundary: some
orientation-preserving chart `ψ` of `S` at the boundary, defined on the half-plane `{x₀ ≥ 0}`,
sends two points `x` and `y` of the boundary side of the standard half-disc to `v` and `w`, and
the second coordinate of `y` is smaller than that of `x`.  The boundary of the half-plane is
oriented in the direction of decreasing second coordinate. -/
def BoundaryPrecedes (o : Manifold.Orientation I S) (v w : S) : Prop :=
  ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
    ∃ x ∈ standardHalfDisc, ∃ y ∈ standardHalfDisc,
      x.1 0 = 0 ∧ y.1 0 = 0 ∧ y.1 1 < x.1 1 ∧ ψ x = v ∧ ψ y = w

/-- The stated tangle `T` of the oriented surface `S` (`Skein.StatedSurfaceTangle`) is
*positively ordered*: on every boundary edge the heights of the ends of `T` increase in the
direction that the orientation of `S` induces on the boundary.  That is, if two points of `T`
lie over boundary points `v` and `w` of one edge, and `v` comes before `w` in that direction,
then the point over `v` is lower than the point over `w`.

See more: le-triangular p.6
See more: costantino-le-stated-skein p.12
See more: karuo-korinman-semi-weight p.8
Convention: outward normal first, so the boundary of the half-plane x₀ ≥ 0 runs towards decreasing x₁; the sources' surfaces have no closed boundary circle; outside that domain, on such a circle any two points come before each other, and no tangle with ends over two points there is positively ordered. -/
def StatedTangle.IsPositivelyOrdered (o : Manifold.Orientation I S)
    (T : StatedSurfaceTangle I S) : Prop :=
  ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, BoundaryPrecedes o p.1 q.1 → p.2 < q.2

/-- The subset `α` of the surface `S` is a trivial arc: it cuts off a half-disc from `S`.  That
is, `α` is the image of the standard curve `4 x₀ = 1 - x₁²` of the half-plane under a topological
chart `ψ` of `S` at a boundary point: a continuous map from the half-plane to `S` that is
injective on the standard half-disc and sends exactly the boundary points of the half-plane to
boundary points of `S`.  The part of the half-plane between the standard curve and the boundary
line is then carried onto a closed disc of `S`, which `α` cuts off, and `α` can be moved into the
boundary, its end points staying fixed.  The chart is not asked to be smooth: the projection of a
stated tangle may touch the boundary at its end points, and it need not be an immersed curve. -/
def IsTrivialArc (I : ModelWithCorners ℝ E H) (α : Set S) : Prop :=
  ∃ ψ : EuclideanHalfSpace 2 → S,
    Continuous ψ ∧
    InjOn ψ standardHalfDisc ∧ (∀ x, ψ x ∈ I.boundary S ↔ x.1 0 = 0) ∧ ψ '' cornerCurve = α

/-- The subset `D` of the surface `S` is a *simple diagram*: a diagram without double points and
without trivial components.

* `D` is the union of finitely many pairwise disjoint curves of two kinds: loops, which are
  simple closed curves that miss the boundary of `S`, and arcs, which are images of embeddings
  of `[0, 1]` that meet the boundary of `S` exactly in their two end points; and no loop bounds
  a disc in `S` (`Surface.BoundsDisk`).  The end points of the arcs are the points of `D` on the
  boundary of `S`, so this clause is `Surface.IsRelMulticurve` for that set of end points.
* No connected component of `D` is a trivial arc, an arc that cuts off a half-disc from `S`
  (`Skein.IsTrivialArc`) and so can be moved into the boundary, its end points staying fixed.

The empty set is a simple diagram.

See more: karuo-korinman-semi-weight p.8
Convention: a diagram without double points is given by the subset of the surface that it covers; its curves are topological; an arc is trivial when it cuts off a half-disc through a topological chart at the boundary. -/
def IsSimpleDiagram (I : ModelWithCorners ℝ E H) (D : Set S) : Prop :=
  (∃ (n m : ℕ) (c : Fin n → Set S) (γ : Fin m → unitInterval → S),
    (∀ i, Surface.IsSimpleClosedCurve (c i) ∧ ¬ Surface.BoundsDisk (c i) ∧
      Disjoint (c i) (I.boundary S)) ∧
    (∀ j, Topology.IsEmbedding (γ j) ∧ ∀ t, γ j t ∈ I.boundary S ↔ t = 0 ∨ t = 1) ∧
    Pairwise (Function.onFun Disjoint c) ∧
    Pairwise (Function.onFun Disjoint fun j => Set.range (γ j)) ∧
    (∀ i j, Disjoint (c i) (Set.range (γ j))) ∧
    D = (⋃ i, c i) ∪ ⋃ j, Set.range (γ j) ∧
    D ∩ I.boundary S = {x | ∃ j, γ j 0 = x ∨ γ j 1 = x}) ∧
    ∀ x : S, ¬ IsTrivialArc I (connectedComponentIn D x)

/-- The map `ψ` from the half-plane to the surface `S` is a topological chart of `S` at a
boundary puncture: away from the origin it is continuous and sends exactly the boundary points of
the half-plane to boundary points of `S`, and restricted to the standard half-disc without the
origin it is a closed embedding, a homeomorphism onto its image with the image closed in `S`.  So
a point that tends to the origin leaves every compact part of `S`: the origin is a puncture of
`S`, and the image of the standard half-disc without the origin is a neighbourhood of this
puncture.  The chart is not asked to be smooth. -/
def IsCornerChart (I : ModelWithCorners ℝ E H) (ψ : EuclideanHalfSpace 2 → S) : Prop :=
  ContinuousOn ψ {0}ᶜ ∧ Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ) ∧
    ∀ x ≠ 0, (ψ x ∈ I.boundary S ↔ x.1 0 = 0)

/-- The subset `α` of the surface `S` is a corner arc at the boundary puncture of the chart `ψ`:
it is the image of the standard curve `4 x₀ = 1 - x₁²` under a topological chart `ψ'` of `S` at a
boundary puncture (`Skein.IsCornerChart`), so that it cuts off a neighbourhood of this puncture,
and the two charts are at the same puncture, in that `ψ'` maps all points near the origin into
the image under `ψ` of the standard half-disc without the origin. -/
def IsCornerCurveAt (I : ModelWithCorners ℝ E H) (ψ : EuclideanHalfSpace 2 → S) (α : Set S) :
    Prop :=
  ∃ ψ' : EuclideanHalfSpace 2 → S, IsCornerChart I ψ' ∧
    (∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), ψ' x ∈ ψ '' (standardHalfDisc \ {0})) ∧
    ψ' '' cornerCurve = α

/-- The stated tangle `T` of the oriented surface `S` (`Skein.StatedSurfaceTangle`) is a
*stated simple diagram of Müller's basis*, in the positive order.  Let `D` be the projection of
the bands of `T` to `S`.

* `D` is a simple diagram (`Skein.IsSimpleDiagram`): a union of finitely many pairwise disjoint
  loops, none of which bounds a disc, and properly embedded arcs, none of which cuts off a
  half-disc from `S`.
* `T` stands vertically over `D`, without crossings: over every point of `S` the points of the
  bands form an interval of the vertical line.
* `T` is positively ordered (`Skein.StatedTangle.IsPositivelyOrdered`).
* Every end of `T` on a component of `D` that is not a corner arc has the state `+`.
* For every boundary puncture of `S` there is a sign `ε` such that all the ends of `T` on the
  components of `D` that are corner arcs at this puncture (`Skein.IsCornerCurveAt`) have the
  state `ε`.

The states `+` and `-` are the units `1` and `-1` of `ℤ`.  The empty tangle is such a diagram.
Trivial arcs and corner arcs are recognised by what they cut off from `S`, through topological
charts.  These conditions are kept by every homeomorphism of `S` that keeps the boundary, so an
arc that touches the boundary at an end point is treated as the arcs that cross the boundary and
are carried to it by such a homeomorphism.

See more: karuo-korinman-semi-weight p.9
See more: karuo-korinman-semi-weight p.8
Convention: the diagram is the projection of the bands of a tangle in standard position; trivial arcs and corner arcs are told by topological charts, also where the projection touches the boundary; a boundary puncture is given by a chart at it; an arc both trivial and a corner arc is excluded as trivial. -/
def StatedTangle.IsMullerDiagram (o : Manifold.Orientation I S)
    (T : StatedSurfaceTangle I S) : Prop :=
  IsSimpleDiagram I (Prod.fst '' T.1.1) ∧
  (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧
  T.IsPositivelyOrdered o ∧
  (∀ x : S, (¬ ∃ ψ, IsCornerCurveAt I ψ (connectedComponentIn (Prod.fst '' T.1.1) x)) →
    ∀ l, ∀ p ∈ T.1.2 l, p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x → l = 1) ∧
  ∀ ψ : EuclideanHalfSpace 2 → S, IsCornerChart I ψ → ∃ ε : ℤˣ, ∀ x : S,
    IsCornerCurveAt I ψ (connectedComponentIn (Prod.fst '' T.1.1) x) →
      ∀ l, ∀ p ∈ T.1.2 l, p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x → l = ε

/-- *Müller's basis* of the reduced stated skein algebra of the oriented surface `S`: the set of
the classes, in the reduced stated skein algebra, of the stated simple diagrams of Müller's basis
(`Skein.StatedTangle.IsMullerDiagram`), each taken in the positive order.  These are the classes
of the stated diagrams without crossings and without trivial components in which every arc that
is not a corner arc has the state `+` at both ends, and all the corner arcs at one boundary
puncture have one and the same state at all their ends.

See more: karuo-korinman-semi-weight p.9
See more: karuo-korinman-semi-weight p.9
Convention: simple diagrams have no loop bounding a disc and no trivial arc; the barred algebra of Definition 2.12 is the reduced one, where the bases lie; elements come from standard-position tangles; r is the root of the quantum parameter; off punctured bordered and boundaryless surfaces no basis claimed. -/
def ReducedStatedSkein.mullerBasis (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
    (r : Rˣ) : Set (ReducedStatedSkein o R r) :=
  {x | ∃ T : StatedSurfaceTangle I S, T.IsMullerDiagram o ∧
    x = ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)}

end Skein
