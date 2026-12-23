import Canon.RibbonGraph.Skein

/-!
# Slabs of ribbon graphs over a surface

A coloured ribbon graph in `M × [0, 1]`, for an oriented surface `M`, is cut into simpler pieces by
horizontal planes: copies of the surface at fixed heights which meet the graph in vertical ribbons
only.  The piece between two such planes, stretched to the heights from `0` to `1`, is again a
ribbon graph, from the points where the graph crosses the lower plane to those where it crosses the
upper plane, and the graph is the composite of its pieces.

As with stacks of ribbon graphs (`RibbonGraphB.SurfaceDiagram.IsStack`), the piece is given by a
relation between diagrams, since its ribbons may be numbered and parametrised in several ways.
-/

open CategoryTheory Set TopologicalSpace
open scoped ContDiff Manifold

universe v u

namespace Published2.SurfaceSlab

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The ribbon graph `E` is the **slab** of the ribbon graph `S`, over the surface `U`, between the
heights `a < b` in `[0, 1]`: the figure of `E` consists of the parts of `S` at the heights from `a`
to `b`, stretched linearly to the heights from `0` to `1`, with their framings, directions and
colours.

The bottom and the top of `E` are the points where `S` crosses the planes at the heights `a` and
`b`.  As `E` is a ribbon graph, no coupon of `S` meets the two planes and the ribbons cross them
vertically.

See more: standard textbooks
Convention: the planes stand at heights from `0` to `1`; the bottom and the top of the cylinder are allowed. -/
def IsSlab (S : SurfaceDiagram U A B) (a b : ℝ) (E : SurfaceDiagram U A' B') : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ E.figure =
    (S.figure.inside {q | q.2 ∈ Icc a b}).mapSpace fun q => (q.1, (q.2 - a) / (b - a))

end Published2.SurfaceSlab
