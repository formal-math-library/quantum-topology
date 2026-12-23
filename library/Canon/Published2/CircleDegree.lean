/-
The degree modulo two of a map of the circle.
-/
import Canon.Topology.CircleMapDegree
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The degree modulo two of a map of the circle

The degree of a continuous map of the circle to itself is the number of times that the image runs
around the circle.  Its parity, the degree modulo two, is kept here as a sign.

## Main definitions

* `Published2.CircleDegree.sign f`: the sign `(-1) ^ n` of a map `f` of degree `n`.
-/

namespace Published2.CircleDegree

/-- The *degree modulo two* of a continuous map `f` of the unit circle to itself, written as a
sign: it is `1` if the degree of `f` is even and `-1` if it is odd.  For a loop of period one in the
circle, that is a map `t ↦ f (exp (2πit))`, this is the parity of its winding number.

Original citation: Milnor, Topology from the Differentiable Viewpoint.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 12.5)
Convention: the residue classes modulo two are written `1` and `-1`, so that sums become products; the degree is that of all continuous maps, and for a smooth map the sign is the parity of the number of points that go to a regular value. -/
noncomputable def sign (f : C(Circle, Circle)) : ℤˣ :=
  (Circle.mapDegree f).negOnePow

end Published2.CircleDegree
