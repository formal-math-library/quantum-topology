/-
Bad arcs among the components of a stated diagram, and the basis of the reduced stated skein
algebra given by the increasingly stated simple diagrams without bad arcs.
-/
import Canon.Skein.IncreasingState

/-!
# The increasing basis of the reduced stated skein algebra

Let `S` be an oriented surface with boundary.  The reduced stated skein algebra of `S` is the
quotient of its stated skein algebra by the ideal that the bad arcs generate; a bad arc is an
arc around a boundary puncture whose end on the boundary edge leaving the puncture has the state
`-` and whose end on the boundary edge arriving at the puncture has the state `+`.  The classes
of the stated diagrams without crossings and without trivial components whose state increases
along every boundary edge form a basis of the stated skein algebra; leaving out the diagrams
that have a bad arc among their components gives a basis of the reduced stated skein algebra.

## Main definitions

* `Skein.StatedTangle.IsBadArcComponentAt o T ψ`: the chart `ψ` of `S` at a boundary puncture
  cuts a bad arc off the stated diagram of `T`.
* `Skein.StatedTangle.IsReducedLeDiagram o T`: `T` stands vertically over a simple diagram, in
  the positive order, its state is increasing, and no component of its diagram is a bad arc.
* `Skein.ReducedStatedSkein.leBasis o R r`: the set of the classes of these tangles in the
  reduced stated skein algebra.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The stated diagram of the stated tangle `T` of the oriented surface `S` has a bad arc
component at the boundary puncture of the chart `ψ`.  Let `D` be the projection of the bands of
`T` to `S`.

* `ψ` is a topological chart of `S` at a boundary puncture (`Skein.IsCornerChart`), the origin
  of the half-plane `{x₀ ≥ 0}` standing for the puncture.
* `ψ` carries the half-line `x₀ = 0`, `x₁ > 0` to the boundary edge that arrives at the
  puncture: the point `ψ (0, 1)` comes before every point `ψ (0, t)`, `0 < t < 1`, in the
  direction that the orientation `o` induces on the boundary.
* A connected component of `D` is the image under `ψ` of the standard curve `4 x₀ = 1 - x₁²`
  around the origin: a corner arc at the puncture, from `ψ (0, -1)` to `ψ (0, 1)`.
* `T` has an end with the state `-` over `ψ (0, -1)`, on the edge that leaves the puncture, and
  an end with the state `+` over `ψ (0, 1)`, on the edge that arrives at it.

The states `+` and `-` are the units `1` and `-1` of `ℤ`.  The heights of `T` play no part. -/
def StatedTangle.IsBadArcComponentAt (o : Manifold.Orientation I S)
    (T : StatedSurfaceTangle I S) (ψ : EuclideanHalfSpace 2 → S) : Prop :=
  IsCornerChart I ψ ∧
  (∃ x : S, connectedComponentIn (Prod.fst '' T.1.1) x = ψ '' cornerCurve) ∧
  ∃ v w : EuclideanHalfSpace 2, v.1 0 = 0 ∧ v.1 1 = -1 ∧ w.1 0 = 0 ∧ w.1 1 = 1 ∧
    (∀ u : EuclideanHalfSpace 2, u.1 0 = 0 → 0 < u.1 1 → u.1 1 < 1 →
      BoundaryPrecedes o (ψ w) (ψ u)) ∧
    (∃ p ∈ T.1.2 (-1), p.1 = ψ v) ∧ ∃ q ∈ T.1.2 1, q.1 = ψ w

/-- The stated tangle `T` of the oriented surface `S` (`Skein.StatedSurfaceTangle`) is an
*increasingly stated simple diagram without bad arcs*, in the positive order.  Let `D` be the
projection of the bands of `T` to `S`.

* `D` is a simple diagram (`Skein.IsSimpleDiagram`): a union of finitely many pairwise disjoint
  loops, none of which bounds a disc, and properly embedded arcs, none of which cuts off a
  half-disc from `S`.
* `T` stands vertically over `D`, without crossings: over every point of `S` the points of the
  bands form an interval of the vertical line.
* `T` is positively ordered (`Skein.StatedTangle.IsPositivelyOrdered`): the heights of its ends
  increase along every boundary edge.
* The state of `T` is increasing (`Skein.StatedTangle.IsIncreasinglyStated`): along every
  boundary edge no end with the state `+` comes before an end with the state `-`.
* No component of the stated diagram of `T` is a bad arc: no chart of `S` at a boundary puncture
  cuts off a component of `D` whose end on the edge leaving the puncture has the state `-` and
  whose end on the edge arriving at it has the state `+`
  (`Skein.StatedTangle.IsBadArcComponentAt`).

The empty tangle is such a diagram. -/
def StatedTangle.IsReducedLeDiagram (o : Manifold.Orientation I S)
    (T : StatedSurfaceTangle I S) : Prop :=
  IsSimpleDiagram I (Prod.fst '' T.1.1) ∧
  (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧
  T.IsPositivelyOrdered o ∧
  T.IsIncreasinglyStated o ∧
  ¬ ∃ ψ : EuclideanHalfSpace 2 → S, T.IsBadArcComponentAt o ψ

/-- The *increasing basis* `B^{o+}` of the reduced stated skein algebra of the oriented surface
`S`, the set that Karuo and Korinman write `B^L`: the set of the classes `[D, s]`, in the
reduced stated skein algebra, of the stated diagrams `(D, s)` such that `D` is simple, the state
`s` is increasing for the orientation `o⁺` that `S` induces on its boundary edges, and `(D, s)`
has no bad arc among its components (`Skein.StatedTangle.IsReducedLeDiagram`).  The class
`[D, s]` is the class of a stated tangle that stands vertically over `D`, the heights of its
ends increasing along every boundary edge in the direction `o⁺`.

See more: korinman-stated-skein-survey p.6
See more: karuo-korinman-semi-weight p.9
See more: korinman-stated-skein-survey p.6
See more: karuo-korinman-semi-weight p.9
Convention: simple is `Skein.IsSimpleDiagram`: no loop bounds a disc (its clause `Surface.IsRelMulticurve`), no arc cuts off a half-disc; a stated diagram is a tangle standing vertically over it; bad arcs are cut off by topological charts at boundary punctures; r is a square root of the quantum parameter. -/
def ReducedStatedSkein.leBasis (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
    (r : Rˣ) : Set (ReducedStatedSkein o R r) :=
  {x | ∃ T : StatedSurfaceTangle I S, T.IsReducedLeDiagram o ∧
    x = ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)}

end Skein
