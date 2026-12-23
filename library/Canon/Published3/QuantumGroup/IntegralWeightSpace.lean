/-
The weight spaces of the integral form of Lusztig's algebra `f`.
-/
import Canon.QuantumGroup.LusztigIntegralForm

/-!
# The weight spaces of the integral form of `f`

Lusztig's integral form `_A f` of the algebra `f` is the direct sum of its weight spaces
`_A f(ν)`, `ν ∈ ℕ[I]`, which are modules over `ℤ[q, q⁻¹]`.

## Main definition

* `Published3.LusztigAlgebra.integralWeightSpace C ν`: the weight space `_A f(ν)`.
-/

namespace Published3.LusztigAlgebra

open QuantumGroup

/-- The weight space `_A f(ν)` of Lusztig's integral form `_A f` of the algebra `f`, for
`ν ∈ ℕ[I]`: the module over `ℤ[q, q⁻¹]` of the elements of `_A f` that have the weight `ν`.

See more: lauda-vazirani-crystals p.7 -/
noncomputable def integralWeightSpace {I : Type*} (C : CartanDatum I) (ν : I →₀ ℕ) :
    Submodule (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) :=
  Subalgebra.toSubmodule (LusztigAlgebraB.integralForm C) ⊓
    (LusztigAlgebraB.weightSpace C ν).restrictScalars (laurentSubalgebra ℤ ℚ)

end Published3.LusztigAlgebra
