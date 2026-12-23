import Canon.RingTheory.KrullDimension
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID

namespace KrullDimensionSanity

/-- The rational numbers have Krull dimension `0` and the integers have Krull dimension `1`:
the only chain of primes of `ℚ` is `(0)`, and the longest chains of primes of `ℤ` are
`(0) ⊂ (p)`. -/
theorem ringKrullDim_rat_eq_zero_and_int_eq_one :
    ringKrullDim ℚ = 0 ∧ ringKrullDim ℤ = 1 :=
  ⟨ringKrullDim_eq_zero_of_field ℚ, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField⟩

end KrullDimensionSanity
