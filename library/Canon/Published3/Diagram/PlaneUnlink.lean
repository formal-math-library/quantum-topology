/-
The standard plane diagram of the unlink.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.CurveFamilies

/-!
# The standard diagram of the unlink

The unlink with `n` components has a diagram without crossings, made of `n` disjoint circles.

## Main definition

* `Published3.planeUnlinkDiagram n`: `n` unit circles in a row, as a plane diagram.
-/

namespace Published3

open Diagram

/-- The **standard diagram of the unlink** with `n` components: `n` disjoint circles in the plane,
which form a diagram without crossings.  They are unit circles in a row, all run through
counterclockwise: the `i`-th one has its centre at `(3 i, 0)`.

See more: cautis-kamnitzer-knot-homology-derived p.39
Convention: the source names neither the places of the circles nor their directions; `n` may be `0`, which gives the empty diagram. -/
noncomputable def planeUnlinkDiagram (n : ℕ) : PlaneDiagram n where
  toFun i := PlaneCurve.circleAt (3 * (i : ℕ)) 0
  contDiff' := PlaneCurve.contDiff_circles n
  periodic' := PlaneCurve.periodic_circles n
  deriv_ne_zero' := PlaneCurve.deriv_circles_ne_zero n
  transversal' := PlaneCurve.transversal_of_injective (PlaneCurve.circles_injective n)
  no_triple' := PlaneCurve.no_triple_of_injective (PlaneCurve.circles_injective n)
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j s t h hne := absurd (PlaneCurve.circles_injective n i j s t h) hne

end Published3
