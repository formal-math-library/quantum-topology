/-
Segments of a curve diagram on a marked surface.
-/
import Canon.Skein.Diagram.Curve

/-!
# Segments of a curve diagram

A curve diagram `D = (X, φ)` on a marked surface is an immersion `φ` of a compact 1-manifold `X`,
a disjoint union of arcs and circles, whose only singularities are transverse double points, the
crossings of `D`.  The crossings and the ends of the arcs cut `X` into pieces; a segment of `D` is
an oriented interval of `X` that starts and ends at such points.

## Main definitions

* `CurveDiagram.Segment D`: the segments of the curve diagram `D`.  The helper
  `CurveDiagram.IsSegmentNode` singles out the points of `X` at which a segment may end.
-/

open Set

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The point of parameter `s` on the component `c` of the source `X` of the curve diagram `D`
may end a segment: it is a boundary point of `X`, that is one of the two ends `0`, `1` of an arc,
or the diagram has a crossing at its image. -/
def IsSegmentNode (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) : Prop :=
  c.isLeft ∧ (s = 0 ∨ s = 1) ∨ D.path c s ∈ D.cross

/-- A segment of the curve diagram `D = (X, φ)` on a marked surface: a subinterval of the source
`X`, with an orientation, each of whose two endpoints is a boundary point of `X` or a point of `X`
over a crossing of `D`.  The source `X` is the disjoint union of the arcs `[0, 1]` and of the
circles of `D`, a circle being run by a parameter of period `1`.  The segment lies on the
component `comp` and runs from the point of parameter `src` to the point of parameter `tgt`; this
direction is its orientation.  On an arc both parameters lie in `[0, 1]`.  On a circle the
parameter `src` is taken in `[0, 1)` and `tgt` at distance less than `1` from it, on the side
towards which the segment runs, so that every oriented subinterval of `X` is given once.

See more: thurston-positive-basis-skein p.2
See more: thurston-positive-basis-skein p.2
Convention: a subinterval has two different endpoints, so on a circle a segment runs less than once round; the crossings are the double points of `D` (`CurveDiagram.cross`), and a segment may pass over crossings between its endpoints. -/
structure Segment where
  /-- The component of `X` on which the segment lies. -/
  comp : Fin D.nA ⊕ Fin D.nL
  /-- The parameter of the initial endpoint. -/
  src : ℝ
  /-- The parameter of the final endpoint. -/
  tgt : ℝ
  src_ne_tgt : src ≠ tgt
  lt_one : comp.isRight → src ∈ Ico (0 : ℝ) 1 ∧ |tgt - src| < 1
  src_mem : src ∈ dom comp
  tgt_mem : tgt ∈ dom comp
  isSegmentNode_src : D.IsSegmentNode comp src
  isSegmentNode_tgt : D.IsSegmentNode comp tgt

end CurveDiagram
