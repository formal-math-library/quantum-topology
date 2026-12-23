/-
The number of full turns of one normal field along a closed curve relative to another.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The integer by which two framings of a closed curve differ

A framing of a closed curve in oriented `ℝ³` is a field of vectors along the curve that is nowhere
tangent to it.  Seen in the planes normal to the curve, a second framing turns about the curve
relative to the first, and over one period it makes a whole number of full turns.  This integer is
the difference of the two framings.

## Main definitions

* `Published3.IsAngleAbout T v w θ`: seen along the vector `T`, the angle from `v` to `w` is `θ`.
* `Published3.IsTurnedBy γ v w k`: along the closed curve `γ` the field `w` makes `k` full turns
  relative to the field `v`.
-/

open scoped Matrix

namespace Published3

/-- Seen along the vector `T` of oriented `ℝ³`, **the angle from `v` to `w` is `θ`**: up to a
positive factor and a multiple of `T`, the vector `w` is `v` turned by the angle `θ` about `T`, by
the right-hand rule.  The vector `‖T‖⁻¹ • (T × v)` is the part of `v` normal to `T` after a quarter
turn; neither `v` nor `w` is a multiple of `T`. -/
def IsAngleAbout (T v w : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : Prop :=
  LinearIndependent ℝ ![T, v] ∧ ∃ r c : ℝ, 0 < r ∧
    w = r • (Real.cos θ • v + Real.sin θ • ‖T‖⁻¹ • WithLp.toLp 2 (T.ofLp ⨯₃ v.ofLp)) + c • T

/-- Let `v` and `w` be framings of a closed curve `γ` of period `2π` in oriented `ℝ³`: fields of
vectors along `γ` that are nowhere tangent to it.  The framing `w` **winds `k` times around `v`**,
in other words `w` differs from `v` by `k` full twists: seen along the velocity `γ' t`, the angle
from `v t` to `w t` is `θ t` for a continuous function `θ` that increases by `2πk` over each period.
For framings of one knot this integer `k` exists, there is only one, and it is the self-linking
number of `w` minus that of `v`.

See more: ren-willis-khovanov-homology-exotic p.19
Convention: one component at a time, in `ℝ³`; a turn is positive when it follows the right-hand rule about the direction of the curve, which does not depend on this direction. -/
def IsTurnedBy (γ v w : ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, θ (t + 2 * Real.pi) = θ t + k * (2 * Real.pi)) ∧
    ∀ t, IsAngleAbout (deriv γ t) (v t) (w t) (θ t)

end Published3
