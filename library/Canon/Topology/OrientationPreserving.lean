/-
Orientation-preserving maps in the topological category: local degree one.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Basic

/-!
# Orientation-preserving continuous maps

For maps that are only continuous, preserving orientation cannot be read off a derivative. This
file uses the classical substitute, the local degree, in an elementary form: a map `g` of a
finite-dimensional real normed space `E` to itself preserves orientation at `x` when, on a small
punctured ball around `x`, the map `y ↦ g y - g x` can be deformed to the translation
`y ↦ y - x` through maps that do not vanish.

## Main definitions

* `IsOrientationPreservingAt g x`: the map `g : E → E` has local degree one at `x`.
* `Sphere.IsOrientationPreserving f`: the map `f` between subsets of the unit sphere of `E`
  preserves the orientation of the sphere: its radial extension `s • p ↦ s • f p` has local degree
  one at every point of the interior of the domain of `f`.

No differentiability is involved, so the definitions apply to homeomorphisms between open subsets
of a sphere, such as complements of knots in the `3`-sphere.
-/

open Metric

/-- A map `g : E → E` of a finite-dimensional real normed space *preserves orientation at the
point `x`* (it has local degree one there) if it is continuous at `x` and, on some punctured ball
`0 < ‖y - x‖ < ε`, the map `y ↦ g y - g x` is homotopic to `y ↦ y - x` among continuous maps from
the punctured ball to the complement of the origin. In particular `g y ≠ g x` for `y ≠ x` near
`x`.

See more: standard textbooks
Convention: orientation is detected by the local degree: near `x` the map `g` is compared, up to homotopy through maps with `x` as only preimage of its value, with the translation carrying `x` to `g x`; no derivative is used, and the norm only names small balls, so the notion does not depend on the norm. -/
def IsOrientationPreservingAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : E → E) (x : E) : Prop :=
  ContinuousAt g x ∧ ∃ ε : ℝ, 0 < ε ∧
    ∃ φ ψ : C({y : E // y ∈ ball x ε \ {x}}, {z : E // z ≠ 0}),
      (∀ y, (φ y : E) = g y - g x) ∧ (∀ y, (ψ y : E) = y - x) ∧ φ.Homotopic ψ

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map `f : U → V` between subsets of the unit sphere of a finite-dimensional real inner
product space `E` *preserves orientation* if its radial extension, the map `s • p ↦ s • f p`
(`s > 0`) from the cone over `U` to the cone over `V`, has local degree one at every point of the
interior of `U`: there is a map `F : E → E` which is the radial extension on the cone over `U` and
preserves orientation at these points in the sense of `IsOrientationPreservingAt`. Near a point
of the interior of `U` all such maps `F` agree, so the choice of `F` plays no role. The two cones
lie in the same space `E`, so no orientation has to be chosen; the condition expresses that `f`
preserves the orientation which the sphere inherits from `E`. For an open set `U`, for instance
the complement of a knot in the `3`-sphere, every point of `U` is tested.

See more: standard textbooks
Convention: the orientation is the one the sphere inherits from the ambient space; preserving it means local degree one for the radial extension of the map, without derivatives; only interior points of the domain are tested, as for a manifold with boundary, so the condition is empty if there are none. -/
def IsOrientationPreserving [FiniteDimensional ℝ E] {U V : Set (sphere (0 : E) 1)} (f : U → V) :
    Prop :=
  ∃ F : E → E,
    (∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E)) ∧
    ∀ x ∈ interior U, IsOrientationPreservingAt F ((x : sphere (0 : E) 1) : E)

end Sphere
