/-
Stacking of coloured ribbon diagrams over the square and diagrams of vertical ribbons, after
Cooke, Excision of skein categories and factorisation homology, Definition 1.5.
-/
import Canon.RibbonGraph.Diagram

/-!
# Stacking of ribbon diagrams

Two ribbon diagrams, the top of the first being the bottom of the second, are stacked: the first
is retracted to the lower half of the cube and the second to the upper half, and the ribbons that
end on the common boundary are merged. The diagrams of vertical ribbons are the units of
stacking, up to isomorphism.

## Main definitions

* `RibbonGraphB.Diagram.IsStack`: a diagram is the stack of two diagrams.
* `RibbonGraphB.Diagram.IsVertical`: a diagram consists of vertical ribbons over its boundary.

Both conditions compare figures. The stack of two diagrams is any diagram whose figure is the
union of their figures retracted to the two halves of the cube by `RibbonGraphB.squeeze`, and a
diagram of vertical ribbons is any diagram whose figure is `RibbonGraphB.Boundary.cylinder`.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The retraction of the cube onto its upper half (`top = true`), where the height `t` becomes
`(1 + t) / 2`, or onto its lower half (`top = false`), where it becomes `t / 2`. -/
def squeeze (top : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, (level top + p.2.2) / 2)

/-- The diagram `H` is the stack of the diagram `F` below the diagram `G`, where the top of `F`
is the bottom of `G`: the diagram `F` is retracted to the lower half of the cube and the diagram
`G` to the upper half, and the ribbons of `F` that end on its top are merged with the ribbons of
`G` that end on its bottom. In terms of figures, each of the two parts of the figure of `H`, the
ribbons and the coupons, is the union of that part of the figure of `F` retracted to the lower
half of the cube and of that part of the figure of `G` retracted to the upper half.

See more: cooke-excision-skein-categories p.5
Convention: the stack is given as a relation between diagrams, since the merged ribbons may be numbered and parametrised in several ways; the lower diagram is retracted to the heights from 0 to 1/2 and the upper one to the heights from 1/2 to 1. -/
def Diagram.IsStack {A B D : Boundary C} (F : Diagram A B) (G : Diagram B D)
    (H : Diagram A D) : Prop :=
  H.figure.1 = (F.figure.map (squeeze false)).1 ∪ (G.figure.map (squeeze true)).1 ∧
    H.figure.2 = (F.figure.map (squeeze false)).2 ∪ (G.figure.map (squeeze true)).2

/-- The figure of vertical ribbons over a boundary: over each point of the boundary the vertical
segment through the cube, coloured and framed as the point, and directed upwards exactly when
the direction of the point is `+`. There are no coupons. -/
def Boundary.cylinder (A : Boundary C) : Figure C :=
  ({z | ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((a.1.1, a.1.2, t), (0, 0, x * outward a.2.2.2), (y * a.2.1.1, y * a.2.1.2, w), a.2.2.1)},
    ∅)

/-- The diagram `E`, whose bottom and top are the same boundary, consists of vertical ribbons:
over every point of the boundary there is one ribbon, which keeps the position of the point in
the square and its framing at all heights and has the colour and the direction of the point,
and there are no coupons. In terms of figures, the figure of `E` is the figure of vertical
ribbons over the boundary.

See more: cooke-excision-skein-categories p.5
Convention: the condition is on the figure of the diagram, so the ribbons may be numbered and parametrised in any way; a framing vector is kept up to positive multiples and up to adding vertical vectors. -/
def Diagram.IsVertical {A : Boundary C} (E : Diagram A A) : Prop :=
  E.figure = A.cylinder

end RibbonGraphB

end
