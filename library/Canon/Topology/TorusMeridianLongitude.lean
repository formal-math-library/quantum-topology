import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The meridian and the longitude of the standard torus

The standard torus is `T² = S¹ × S¹`, where `S¹` is the unit circle of the complex plane, with
base point `1`.  Its meridian is the curve `μ = S¹ × {1}` and its longitude is the curve
`λ = {1} × S¹`, each run once in the counterclockwise sense of the circle.

## Main definition

* `torusMeridianLongitude`: the pair `(μ, λ)` of closed curves on the torus.
-/

/-- The meridian and the longitude of the standard torus `T² = S¹ × S¹`, as the pair `(μ, λ)` of
closed curves on it: the meridian `μ` is the curve `z ↦ (z, 1)`, which runs once around
`S¹ × {1}`, and the longitude `λ` is the curve `z ↦ (1, z)`, which runs once around `{1} × S¹`.
Here `S¹` is the unit circle of the complex plane, with base point `1`.  Both are simple closed
curves through the base point `(1, 1)` of the torus, which is their only common point, and with
the orientations of these parametrisations their algebraic intersection number `⟨μ, λ⟩` is `1`.

See more: purcell-hyperbolic-knot-theory p.159
See more: murakami-intro-volume-conjecture p.34
Convention: a closed curve is a continuous map from the circle and is oriented by the counterclockwise sense of the circle; the torus carries the product orientation. -/
noncomputable def torusMeridianLongitude :
    C(Circle, Circle × Circle) × C(Circle, Circle × Circle) :=
  (⟨fun z => (z, 1), by fun_prop⟩, ⟨fun z => (1, z), by fun_prop⟩)
