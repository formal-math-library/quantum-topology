/-
The indeterminate of a field of rational functions is not a root of unity.
-/
import Canon.QuantumGroup.IntegralForm
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The generic parameter is not a root of unity

Constructions at a parameter that is not a root of unity apply to the variable
`QuantumGroup.genericParameter F` of `F(q)`: this file provides the instance.
-/

namespace QuantumGroup

/-- The variable of `F(q)` is not a root of unity. -/
instance fact_genericParameter_pow_ne_one (F : Type*) [Field F] :
    Fact (∀ m : ℕ, m ≠ 0 → genericParameter F ^ m ≠ 1) :=
  ⟨fun m hm h => by
    have e : algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ m) =
        algebraMap (Polynomial F) (RatFunc F) 1 := by
      simpa [RatFunc.algebraMap_X] using congrArg Units.val h
    have h' := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective F e)
    simp [hm] at h'⟩

end QuantumGroup
