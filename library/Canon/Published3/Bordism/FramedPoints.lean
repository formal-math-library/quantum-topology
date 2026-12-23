/-
Framed manifolds of dimension zero in `ℝ^∞`.
-/
import Canon.Topology.Instances.RealInfty
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Framed points

The objects of the bordism category of `n`-framed manifolds are the compact `n`-framed manifolds of
dimension zero, that is, finite sets of points with a basis of `ℝⁿ` at each point.

## Main definition

* `Published3.FramedPoints n`: the `n`-framed manifolds of dimension zero embedded in `ℝ^∞`.
-/

namespace Published3

/-- A compact **`n`-framed manifold of dimension zero** embedded in `ℝ^∞`: a finite set of points of
`ℝ^∞` with `n` linearly independent vectors of `ℝⁿ` at each of them. As the tangent space of a point
is zero, they trivialise the sum of the tangent bundle and the trivial bundle of rank `n`.

See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: dsps-dualizable-tensor-categories p.91 -/
structure FramedPoints (n : ℕ) where
  /-- The points. -/
  points : Finset RealInfty
  /-- The frame at each point. -/
  frame : points → Fin n → Fin n → ℝ
  linearIndependent (x : points) : LinearIndependent ℝ (frame x)

end Published3
