import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Lee's TQFT `A′`

Lee's deformation of Khovanov's Frobenius algebra, with rational coefficients, on the dual
numbers `ℚ[ε]`: the basis vector `v₊` is `1` and `v₋` is `ε`, as for Khovanov's algebra
(`Khovanov.gradedFrobeniusV`). `Khovanov.leeFrobeniusV` lists the maps that Lee's TQFT attaches
to a 0-handle, to a merge, to a split and to a 2-handle.
-/

open scoped TensorProduct

namespace Khovanov

/-- Lee's TQFT `A′`, the deformation of Khovanov's Frobenius algebra, with rational
coefficients. It attaches to a circle the vector space `V` of Khovanov's TQFT `A`, here the dual
numbers `ℚ[ε]` with `v₊ = 1` and `v₋ = ε`, and the value lists, in this order, the maps that it
attaches to the elementary cobordisms:

* to a 0-handle the unit `ι : ℚ → V`, which sends `1` to `v₊`, as in `A`;
* to a merge the map `m′ : V ⊗ V → V`, with `m′(v₊ ⊗ v₊) = m′(v₋ ⊗ v₋) = v₊` and
  `m′(v₊ ⊗ v₋) = m′(v₋ ⊗ v₊) = v₋`;
* to a split the map `Δ′ : V → V ⊗ V`, with `Δ′(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊` and
  `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`;
* to a 2-handle the counit `ε : V → ℚ`, which reads off the coefficient of `v₋`, as in `A`.

See more: rasmussen-slice-genus p.4
Convention: the TQFT is given by the four maps that it attaches to a 0-handle, a merge, a split and a 2-handle, in this order, on the dual numbers over ℚ with v₊ = 1 and v₋ = ε, the vector space of Khovanov's A. -/
def leeFrobeniusV :
    (ℚ →ₗ[ℚ] DualNumber ℚ) × (DualNumber ℚ ⊗[ℚ] DualNumber ℚ →ₗ[ℚ] DualNumber ℚ) ×
      (DualNumber ℚ →ₗ[ℚ] DualNumber ℚ ⊗[ℚ] DualNumber ℚ) × (DualNumber ℚ →ₗ[ℚ] ℚ) :=
  (Algebra.linearMap ℚ (DualNumber ℚ),
  LinearMap.mul' ℚ (DualNumber ℚ) +
    (LinearMap.mul' ℚ ℚ ∘ₗ
      TensorProduct.map (TrivSqZeroExt.sndHom ℚ ℚ) (TrivSqZeroExt.sndHom ℚ ℚ)).smulRight
        (1 : DualNumber ℚ),
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.smulRight
      ((1 : DualNumber ℚ) ⊗ₜ[ℚ] DualNumber.eps + DualNumber.eps ⊗ₜ[ℚ] (1 : DualNumber ℚ)) +
    (TrivSqZeroExt.sndHom ℚ ℚ).smulRight
      (DualNumber.eps ⊗ₜ[ℚ] (DualNumber.eps : DualNumber ℚ) +
        (1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : DualNumber ℚ)),
  TrivSqZeroExt.sndHom ℚ ℚ)

end Khovanov
