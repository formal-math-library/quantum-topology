/-
The signed count of the points of a closed oriented manifold of dimension zero.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Signed points

A closed oriented manifold of dimension zero is a finite set of points, each with a sign.  The sum
of the signs is an invariant of oriented bordism, by which the oriented bordism group `Ω₀` is
isomorphic to the group of integers.

## Main definitions

* `Published3.pointSign`: the sign of a point.
* `Published3.signedCount`: the sum of the signs of the points.
-/

open scoped Manifold

namespace Published3

open BordismB

open Classical in
/-- The **sign of the point** `x` of the closed oriented manifold `M` of dimension zero: `1` when
the orientation of `M` at `x` is the standard orientation of `ℝ⁰`, and `-1` when it is the other
one.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.239.
See more: Freed, Bordism: Old and New, (2.8) and (2.28)
Convention: the tangent space at every point is `ℝ⁰`; its positive orientation is that of the empty basis. -/
noncomputable def pointSign (M : ClosedOrientedManifold 0) (x : M.carrier) : ℤ :=
  if M.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then 1 else -1

/-- The **signed count of the points** of the closed oriented manifold `M` of dimension zero: the
sum of the signs of its points, the number of positive points minus the number of negative
points.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.239.
See more: Freed, Bordism: Old and New, (2.8) and (2.28)
See more: freed-cobordism-hypothesis p.4
Convention: `M` has finitely many points, being compact. -/
noncomputable def signedCount (M : ClosedOrientedManifold 0) : ℤ :=
  ∑ᶠ x : M.carrier, pointSign M x

end Published3
