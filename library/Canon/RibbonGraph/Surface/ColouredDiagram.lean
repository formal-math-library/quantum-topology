/-
Coloured ribbon diagrams of a surface, each with its bottom and its top.
-/
import Canon.RibbonGraph.Surface.Bordered

/-!
# Coloured ribbon diagrams of a surface

A coloured ribbon diagram of a surface `Σ` is a coloured ribbon graph embedded in `Σ × [0, 1]`
so that the free bases of its ribbons lie in `Σ × {0, 1}`, everything else lies in
`Σ × (0, 1)`, and every coupon faces upwards. Its part at the height `0` is its bottom and its
part at the height `1` is its top.

The surface may have a boundary. As for `RibbonGraphB.DiagramIn`, it is given as a set `S` in an
oriented surface `M` without boundary, and the diagrams from a given bottom to a given top are
`RibbonGraphB.DiagramIn`; here a diagram is taken together with its bottom and its top, which it
determines.

## Main definitions

* `RibbonGraphB.ColouredRibbonDiagram`: the coloured ribbon diagrams of a surface.
* `RibbonGraphB.ColouredRibbonDiagram.support`: the set of points of a diagram.
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A `C`-coloured ribbon diagram of the surface `S`, which may have a boundary and is given as a
subset of the oriented surface `M` without boundary: a `C`-coloured ribbon graph embedded in
`S × [0, 1]`, with its bottom and its top.

The embedded graph is `diagram`. A base of a ribbon is free when it is attached neither to a
base of a coupon nor, in an annulus, to the other base of its ribbon. The free bases lie over `S`
at the heights `0` and `1`, every other point of the graph lies over `S` at a height strictly
between `0` and `1`, and every coupon faces upwards: along it the height grows from its bottom
base to its top base. A point of the graph may lie over the boundary of the surface.

The bottom of the diagram is its part at the height `0` and the top is its part at the height
`1`. They are recorded by `bottom` and `top`: the points of `S` over which a free base lies at
that height, each with the framing vector, the colour and the direction of the ribbon that ends
there. The embedded graph determines both.

See more: cooke-excision-skein-categories p.5
See more: cooke-excision-skein-categories p.5
Convention: the surface, with or without boundary, is a subset `S` of an oriented surface `M` without boundary (add an open collar); colours in any monoidal category with right duals; upward: heights rise from each bottom base to its top base, so either side of a coupon may face up. -/
structure ColouredRibbonDiagram [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (S : Set M)
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] where
  /-- The bottom: the framed, coloured, directed points of the diagram at the height `0`. -/
  bottom : BoundaryIn S C
  /-- The top: the framed, coloured, directed points of the diagram at the height `1`. -/
  top : BoundaryIn S C
  /-- The coloured ribbon graph embedded in `S × [0, 1]`, from the bottom to the top. -/
  diagram : DiagramIn bottom top

namespace ColouredRibbonDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {S : Set M} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The set of points of a coloured ribbon diagram, its image in `M × ℝ`: the points of its
ribbons and of its coupons. -/
def support (D : ColouredRibbonDiagram S C) : Set (M × ℝ) :=
  D.diagram.1.support

end ColouredRibbonDiagram

end RibbonGraphB

end
