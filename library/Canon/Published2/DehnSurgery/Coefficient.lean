/-
The generalized Dehn surgery coefficient of an end of a hyperbolic 3-manifold.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Generalized Dehn surgery coefficients

An end of a hyperbolic 3-manifold, bounded by a torus, is a cusp or winds around a geodesic. In the
second case every element of the fundamental group of the torus has a complex length: it moves the
points along the geodesic by the real part and rotates them about the geodesic by the imaginary
part. The lengths `u` and `v` of two generators determine how a solid torus closes the end.

## Main definition

* `Published2.DehnSurgery.IsCoefficient u v d`: the end has the coefficient `d`, a point of the
  sphere `ℝ² ∪ {∞}`.
-/

namespace Published2.DehnSurgery

open Complex

/-- The point `d` of the sphere `ℝ² ∪ {∞}` is the **generalized Dehn surgery coefficient** of an end
of a hyperbolic 3-manifold, if two generators of the fundamental group of its torus have the complex
lengths `u` and `v`. For a cusp, where both lengths are `0`, this is the point `∞`. Otherwise the
lengths are linearly independent over the real numbers, and `d` is the pair `(a, b)` of real numbers
for which `a * u + b * v` is the full turn `2 * π * I`.

See more: thurston-gt3m-notes p.115 ; thurston-gt3m-notes p.68
Convention: the geodesic of the end has a direction, and the full turn is positive for it; with the other direction `u`, `v` and `d` change their signs. -/
def IsCoefficient (u v : ℂ) (d : OnePoint (ℝ × ℝ)) : Prop :=
  (u = 0 ∧ v = 0 ∧ d = OnePoint.infty) ∨
    (LinearIndependent ℝ ![u, v] ∧
      ∃ a b : ℝ, d = ((a, b) : ℝ × ℝ) ∧ a * u + b * v = 2 * Real.pi * I)

end Published2.DehnSurgery
