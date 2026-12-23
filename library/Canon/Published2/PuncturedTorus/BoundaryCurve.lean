/-
The boundary curve of the once-punctured torus.
-/
import Canon.Surface.PuncturedTorus

/-!
# The boundary curve of the once-punctured torus

The torus with one boundary circle has, up to isotopy, one simple closed curve that is parallel to
the boundary.  In the once-punctured torus it is a small circle round the puncture.  In the skein
algebra its class is central, and it is a cubic polynomial in the classes of three curves that cross
pairwise once.

## Main definitions

* `Published2.PuncturedTorus.boundaryCurve`: this curve, as a set of points.
-/

namespace Published2.PuncturedTorus

/-- The **boundary curve** of the once-punctured torus `Surface.puncturedTorus`: the simple closed
curve that goes once round the puncture `(1, 1)`.  It consists of the points
`(exp (i x), exp (i y))` with `(x, y)` on the unit circle of the plane.

See more: bullock-przytycki-multiplicative p.3
Convention: the boundary component is the puncture of `Surface.puncturedTorus`, and the curve is one set of points in its isotopy class. -/
def boundaryCurve : Set Surface.puncturedTorus :=
  {p | ∃ z : Circle, (p : Circle × Circle) = (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)}

end Published2.PuncturedTorus
