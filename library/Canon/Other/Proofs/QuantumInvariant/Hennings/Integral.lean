import Canon.Other.Proofs.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.HopfAlgebra.Integral
import Canon.Other.Proofs.HopfAlgebra.Ribbon

/-!
# The functionals of the Hennings invariant

The Hennings invariant is attached to an ad-invariant left integral that is invertible on the
ribbon element and on its inverse.
-/

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- An ad-invariant left integral `χ` with `χ(v)` and `χ(v⁻¹)` invertible: what the Hennings
invariant needs of its functional. -/
def IsHenningsIntegral (hv : IsRibbonElement R v) (χ : H →ₗ[k] k) : Prop :=
  IsAdInvariant χ ∧ IsLeftIntegral χ ∧ IsUnit (χ v) ∧
    IsUnit (χ ((hv.isUnit.unit⁻¹ : Hˣ) : H))

end Canon
