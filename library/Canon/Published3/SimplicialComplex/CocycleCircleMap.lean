/-
The map to the circle that an integral 1-cocycle of a simplicial complex defines.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Maps to the circle from integral cocycles

The homotopy classes of maps from a finite simplicial complex to the circle are the elements of its
first integral cohomology group (Bruschlinsky).

## Main definition

* `Published3.cocycleCircleMap n`: the map that represents the class of the cocycle `n`.
-/

noncomputable section

namespace Published3

open Real

variable {V : Type*} [Fintype V]

/-- The map to the circle that an integral 1-cocycle `n` of a finite simplicial complex **defines**
on the realisation: the edge from `a` to `b` runs `n a b` times around the circle.  The point with
the barycentric coordinates `x` goes to `exp (2πi ∑ x v * n a v)`, where `a` is a vertex of the
simplex that contains `x` in its interior.  All such vertices give the same value, as their numbers
`∑ x v * n a v` differ by integers.

See more: standard notion (N. Bruschlinsky, Math. Ann. 109 (1934))
Convention: the value is `1` at `x = 0`, which is no point of the realisation. -/
def cocycleCircleMap (n : V → V → ℤ) (x : V → ℝ) : Circle :=
  if h : ∃ a, x a ≠ 0 then Circle.exp (2 * π * ∑ v, x v * n h.choose v) else 1

end Published3
