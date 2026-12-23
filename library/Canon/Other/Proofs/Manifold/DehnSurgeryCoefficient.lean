import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Dehn surgery coefficients

A cusp is either left as it is or filled along the curve named by a coprime pair of integers.
-/

namespace Canon

/-- A primitive surgery coefficient, the kind for which surgery on a cusp is a Dehn filling:
`∞`, for a cusp left as it is, or a pair `(a, b)` of relatively prime integers, for filling along
`a · meridian + b · longitude`.

-/
abbrev PrimitiveSurgeryCoefficient : Type := Option {pq : ℤ × ℤ // IsCoprime pq.1 pq.2}

end Canon
