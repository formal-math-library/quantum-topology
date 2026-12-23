/-
Smooth isotopies of tangles that leave the end points in place, after Chmutov, Duzhin and Mostovoy,
Introduction to Vassiliev knot invariants, §1.2 and §1.7.
-/
import Canon.Tangle.Isotopy

/-!
# Isotopies of tangles

An isotopy of a tangle moves it through tangles in its box, smoothly and with the end points of the
arcs held fixed.

## Main definition

* `Published3.IsTangleIsotopy F`: the family `F s` of tangles, `s` the time, is such an isotopy.
-/

namespace Published3

variable {a c : ℕ}

/-- The family `F s` of tangles with `a` arcs and `c` closed components, indexed by the time `s`, is
a *smooth isotopy with fixed ends*: all the tangles lie in one box, the point of each component with
a given parameter depends smoothly on the time and the parameter together, and the end points of
the arcs do not move.

See more: cdm-vassiliev-book p.28
See more: cdm-vassiliev-book p.19
Convention: the time runs over the whole real line; an isotopy from one tangle to another is read from the time 0 to the time 1. -/
structure IsTangleIsotopy (F : ℝ → TangleB a c) : Prop where
  /-- The tangles lie in one box and depend smoothly on the time. -/
  isSmoothFamily : TangleB.IsSmoothFamily F
  /-- The end points of the arcs do not move. -/
  hasFixedEnds : TangleB.HasFixedEnds F

end Published3
