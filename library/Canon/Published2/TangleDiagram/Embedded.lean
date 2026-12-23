/-
Tangles over a diagram without double points, and trivial arcs of a diagram.
-/
import Canon.Skein.TangleDiagram
import Mathlib.Topology.Homotopy.Path

/-!
# Embedded tangle diagrams and their trivial arcs

A tangle diagram of a surface with boundary is simple when it has no double points and no trivial
components.  This file has the two conditions by themselves: a vertically framed tangle whose
projection to the surface is embedded, and an arc that can be moved into a boundary edge.  A
closed component is trivial when it bounds a disc, which is `Surface.BoundsDisk`.

## Main definitions

* `Published2.TangleDiagram.IsEmbedded T`: the tangle `T` stands over a diagram without double
  points.
* `Published2.TangleDiagram.IsTrivialArc I R γ`: the arc `γ` is trivial, where the other
  components of the diagram cover the set `R`.
-/

open scoped Manifold

namespace Published2.TangleDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The tangle `T` of the thickened surface `S × ℝ` stands over an *embedded diagram*, a tangle
diagram of `S` without double points.

* The framing of `T` is vertical, and `T` is in general position with respect to the projection
  to `S` (`Skein.StatedTangle.IsInDiagramPosition`), so that the projection of `T` is a tangle
  diagram.
* The diagram has no double points: no two strands of `T` pass over the same point of `S`.

The diagram is then a system of disjoint simple closed curves and embedded arcs of `S`.

See more: bonahon-wong-representations-I p.2
See more: le-triangular p.9
See more: le-triangular p.9
See more: costantino-le-stated-skein p.15
Convention: the framed tangle is given by the points of its bands, with ends over any subset X of the boundary and any labels at the ends; the labels and the heights of the ends play no part; S is any manifold with boundary. -/
def IsEmbedded {I : ModelWithCorners ℝ E H} {X : Set S} {L : Type*}
    (T : Skein.StatedTangle I X L) : Prop :=
  T.IsInDiagramPosition ∧ T.doublePoints = ∅

/-- The arc `γ`, a component of a tangle diagram of the surface `S` whose other components cover
the set `R`, is *trivial*: it can be moved into a boundary edge of `S`, with its end points fixed
and without meeting the other components.

That is, `γ` is a path `p` of the complement of `R`, and in this complement `p` is homotopic
relative to its end points to a path `q` all of whose points lie on one boundary edge, a
connected component of the boundary of `S`.

See more: le-triangular p.9
See more: costantino-le-stated-skein p.15
Convention: an arc is a map from [0, 1] to S; the second source does not ask that the other components are avoided, which is the case where R is empty; boundary edges are the connected components of the boundary; S is any manifold with boundary. -/
def IsTrivialArc (I : ModelWithCorners ℝ E H) (R : Set S) (γ : unitInterval → S) : Prop :=
  ∃ (x y : ↥Rᶜ) (p q : Path x y), (∀ t, (p t : S) = γ t) ∧ p.Homotopic q ∧
    ∃ b, ∀ t, (q t : S) ∈ connectedComponentIn (I.boundary S) b

end Published2.TangleDiagram
