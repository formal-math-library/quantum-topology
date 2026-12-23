/-
The comultiplication map of a module over the Frobenius algebra `R[X]/(X²)` with parameter `c`,
the algebra behind Khovanov homology over `ℤ[c]`.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Basic

open scoped TensorProduct

namespace Khovanov

/-- The comultiplication map `Δ_M : M → A ⊗ M` of a module `M` over `A = R[X]/(X²)`, the tensor
product being over `R`: the `R`-linear map with
`Δ_M t = X ⊗ t + 1 ⊗ X t + c X ⊗ X t`.
Here `A` is the ring of dual numbers over `R`, whose generator `DualNumber.eps` is `X`, and `c`
is any element of the commutative ring `R`.  The source has `R = ℤ[c]`, the polynomial ring in
`c`, and a graded module `M`; neither is asked here, and with a grading in which `X` lowers
degrees by `2` and `c` raises them by `2` the map lowers degrees by `1`.

See more: standard textbooks -/
noncomputable def moduleComul {R : Type*} [CommRing R] (c : R) (M : Type*) [AddCommGroup M]
    [Module R M] [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M] :
    M →ₗ[R] DualNumber R ⊗[R] M where
  toFun t :=
    (DualNumber.eps : DualNumber R) ⊗ₜ[R] t +
      (1 : DualNumber R) ⊗ₜ[R] ((DualNumber.eps : DualNumber R) • t) +
        (c • (DualNumber.eps : DualNumber R)) ⊗ₜ[R] ((DualNumber.eps : DualNumber R) • t)
  map_add' s t := by
    rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  map_smul' r t := by
    rw [RingHom.id_apply, smul_comm (DualNumber.eps : DualNumber R) r t,
      TensorProduct.tmul_smul r, TensorProduct.tmul_smul r, TensorProduct.tmul_smul r, smul_add,
      smul_add]

end Khovanov
