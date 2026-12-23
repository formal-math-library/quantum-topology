/-
The logarithmic potential of finitely many point charges in the plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Operations

/-!
# The logarithmic potential of point charges

Finitely many points of the complex plane carry real weights, their charges. The logarithmic
potential at `z` is the sum of the logarithms of the distances from `z` to these points, each times
the charge there. It is infinite exactly at the charged points.

## Main definitions

* `Published2.PotentialTheory.logPotential q`: the logarithmic potential of the charges `q`.
-/

noncomputable section

namespace Published2.PotentialTheory

/-- The **logarithmic potential** of finitely many point charges in the complex plane, `q p` being
the charge at the point `p`: its value at `z` is the sum of `q p * log |z - p|` over the points `p`
with `q p ≠ 0`. At a point of positive charge it is `-∞`, at a point of negative charge `+∞`.

See more: standard textbooks
Convention: the kernel is `log |z - p|`, so that the potential of a positive charge is subharmonic, as in Ransford's book; other authors take the negative. -/
def logPotential (q : ℂ →₀ ℝ) (z : ℂ) : EReal :=
  q.sum fun p m => m * ENNReal.log (edist z p)

end Published2.PotentialTheory

end
