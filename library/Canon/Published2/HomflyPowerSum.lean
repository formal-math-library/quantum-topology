/-
The value of the unknot decorated by a power sum in the framed HOMFLY skein.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Units.Basic

/-!
# The unknot decorated by a power sum

The skein of the annulus contains the power sums `P_k`, combinations of closed curves that wind `k`
times around the annulus.  When the annulus is placed in the plane, the unknot decorated by `P_k`
becomes a multiple of the empty diagram.

## Main definitions

* `Published2.HomflyPowerSum.unknotValue v s k`: the factor.
-/

namespace Published2.HomflyPowerSum

variable {K : Type*} [Field K]

/-- The value `(v⁻ᵏ - vᵏ) / (sᵏ - s⁻ᵏ)` of the unknot decorated by the power sum `P_k`, in the
framed HOMFLY skein of the plane with the parameters `v` and `s`.

See more: morton-samuelson-homflypt-skein-algebra p.18
Convention: for `sᵏ = s⁻ᵏ`, outside the range of the source, and so for `k = 0`, the value is `0`. -/
def unknotValue (v s : Kˣ) (k : ℤ) : K :=
  ((v ^ (-k) : Kˣ) - (v ^ k : Kˣ) : K) / ((s ^ k : Kˣ) - (s ^ (-k) : Kˣ))

end Published2.HomflyPowerSum
