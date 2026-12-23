import Canon.Topology.Knot.FiniteType.Vassiliev
import Canon.Topology.Knot.Tangle.Basic
import Canon.Topology.Knot.Tangle.Category
import Canon.Geometry.Manifold.DoublePoint
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set
open scoped ContDiff InnerProductSpace Manifold
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A singular knot with only the simplest singularities: a smooth closed curve `toFun` in `ℝ³`,
given as a map of the unit circle, whose derivative vanishes nowhere and such that every point
with more than one preimage is a double point of `toFun` (`Manifold.IsDoublePoint`): it has
exactly two preimages, and the curve crosses itself transversally there.

Smoothness and the derivative are those of the curve `t ↦ toFun (exp (i t))` on the real line.

See more: cdm-vassiliev-book p.72
See more: cdm-vassiliev-book p.72
Convention: the circle is Mathlib's `Circle`; these are the singular knots that the source works with, those with the simplest singularities, and a curve without double points, that is an embedded knot, is allowed as well, so among them the source's singular knots, which are not embeddings, are those with `doublePoints` nonempty. -/
structure SingularKnot where
  toFun : Circle → ℝ³
  contDiff' : ContDiff ℝ ∞ fun t => toFun (Circle.exp t)
  deriv_ne_zero' : ∀ t, deriv (fun t => toFun (Circle.exp t)) t ≠ 0
  isDoublePoint' : ∀ z w, z ≠ w → toFun z = toFun w →
    Manifold.IsDoublePoint (𝓡 1) toFun (toFun z)

/-- The set of double points of a singular knot `K`: the points of `ℝ³` that are double points
(`Manifold.IsDoublePoint`) of the map `K.toFun` of the circle, that is, the points at which the
curve crosses itself.

See more: cdm-vassiliev-book p.72
See more: cdm-vassiliev-book p.72 -/
def SingularKnot.doublePoints (K : SingularKnot) : Set ℝ³ :=
  {p | Manifold.IsDoublePoint (𝓡 1) K.toFun p}

structure SingularFraming (f : Circle → ℝ³) where
  toFun : Circle → ℝ³
  contDiff' : ContDiff ℝ ∞ fun t => toFun (Circle.exp t)
  normal' : ∀ t, ⟪toFun (Circle.exp t), deriv (fun t => f (Circle.exp t)) t⟫_ℝ = 0
  finite_zeros' : {z | toFun z = 0}.Finite
  simple' : ∀ t, toFun (Circle.exp t) = 0 → deriv (fun t => toFun (Circle.exp t)) t ≠ 0

/-- A singular framed knot: a smooth closed curve immersed in `ℝ³` whose only multiple points
are finitely many transversal double points (a `SingularKnot` with finitely many double points),
together with a singular framing `frame` of it
(`SingularFraming`: a smooth vector field normal to the curve with finitely many zeros, each of
them simple), such that no zero of the framing is at a double point of the curve.

See more: cdm-vassiliev-book p.82
See more: cdm-vassiliev-book p.82
Convention: the curve is a map of Mathlib's `Circle` and the framing gives a vector at each point of the circle; the set of double points and the set of zeros of the framing may be empty. -/
structure SingularFramedKnot extends SingularKnot where
  frame : SingularFraming toFun
  disjoint' : Disjoint (toFun '' {z | frame.toFun z = 0})
    {p | Manifold.IsDoublePoint (𝓡 1) toFun p}
  finite_doublePoints' : {p | Manifold.IsDoublePoint (𝓡 1) toFun p}.Finite
