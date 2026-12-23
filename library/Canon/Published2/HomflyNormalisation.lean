import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# The parameters of the HOMFLY polynomial

The HOMFLY polynomial of a closed braid is a multiple of the Ocneanu trace of the braid in the Hecke
algebra. This is an invariant of links only for one value of the trace parameter.

## Main definition

* `Published2.HomflyNormalisation.IsHomflyParameter s v δ ζ`: the relations between the parameters.
-/

namespace Published2.HomflyNormalisation

/-- The value `δ` of the circle and the parameter `ζ` of the Ocneanu trace, its value at the
generators `T i` of the Hecke algebra with `T i ^ 2 = (s ^ 2 - 1) T i + s ^ 2`, are the **parameters
of the HOMFLY polynomial** in the variables `v` and `s`: `δ = (v⁻¹ - v) / (s - s⁻¹)` and
`ζ = -(1 - s ^ 2) / (1 - v ^ 2)`.

See more: birman-brendle-braids-survey p.49
See more: lukac-idempotents-hecke-algebra p.1
Convention: over any commutative ring in which `1 - v ^ 2` is a unit; then `s - s⁻¹` and `δ` are units too. The first source has the variables `t = s ^ 2` and `κ = v ^ 2 / s ^ 2`. -/
structure IsHomflyParameter {R : Type*} [CommRing R] (s v : Rˣ) (δ ζ : R) : Prop where
  /-- The value of the circle. -/
  circle : ((s : R) - ↑s⁻¹) * δ = ↑v⁻¹ - v
  /-- The parameter of the trace. -/
  parameter : (1 - (v : R) ^ 2) * ζ = -(1 - (s : R) ^ 2)
  /-- The denominator is invertible. -/
  isUnit : IsUnit (1 - (v : R) ^ 2)

end Published2.HomflyNormalisation
