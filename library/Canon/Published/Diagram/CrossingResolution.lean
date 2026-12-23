/-
Resolving the double points of a singular long knot into crossings of its diagram.
-/
import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Published.Diagram.CurveCrossing

/-!
# Crossing resolutions of singular long knots

Seen from above, a singular long knot is a plane curve with two kinds of double points: at a
crossing one branch passes over the other, at a double point of the knot itself the two branches
meet. A crossing resolution keeps the plane curve and the crossings, and decides at every double
point of the knot which branch passes over the other. If the singular knot lies in the plane, it is
a shadow of long knots: none of its double points is a crossing, and the resolutions are the long
knots with this shadow.

* `Published.Diagram.IsCrossingResolution K σ L`: the long knot `L` is the crossing resolution of
  the singular long knot `K` with the choices `σ`.
-/

namespace Published.Diagram

open _root_.Diagram Knot

variable {k : ℕ}

/-- The long knot `L` is a *crossing resolution* of the singular long knot `K`, with the choices
`σ`. Seen from above, `L` follows the same plane curve as `K`, with the same parameter. Over the
`j`-th double point of `K` the branch of `L` through the parameter `K.branch j (σ j)` passes over
the other one: the first passage is the upper branch if `σ j` is true, and the second one if it is
false. Every crossing of `K` is a crossing of `L`, with the same upper branch.

See more: goussarov-polyak-viro-virtual p.8
Convention: the knots of the source are here long knots, and all double points are resolved at once; a choice names the upper branch, not the sign of the crossing; the diagram is seen from above along the third coordinate axis; `K` is any singular long knot, in the source its projection is a knot diagram. -/
def IsCrossingResolution (K : SingularLongKnot k) (σ : Fin k → Bool) (L : LongKnot) : Prop :=
  (∀ t, vertProj (L t) = vertProj (K.toFun t)) ∧
    (∀ j, IsCrossing L (K.branch j (σ j)) (K.branch j !(σ j))) ∧
      ∀ s t, IsCrossing K.toFun s t → IsCrossing L s t

end Published.Diagram
