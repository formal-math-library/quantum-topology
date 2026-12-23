/-
Jimbo's R-matrix on the square of the vector representation of `U_q(gl_N)`.
-/
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Jimbo's R-matrix

`QuantumGroup.jimboRMatrix q N` is Jimbo's R-matrix of the vector representation of `U_q(gl_N)`,
composed with the flip and normalised to the eigenvalues `q` and `-q⁻¹` (the generator of the
Hecke algebra), as an endomorphism of `V ⊗ V` for `V = k^N`. On the tensor powers of `V` it is
used through `TensorPower.adjacentOperator`.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {k : Type*} [CommRing k]

/-- Jimbo's R-matrix composed with the flip, on `V ⊗ V` for `V = k^N` with basis `e_a`: it sends
`e_a ⊗ e_a` to `q e_a ⊗ e_a`, and for `a < b` it sends `e_a ⊗ e_b` to `e_b ⊗ e_a` and `e_b ⊗ e_a`
to `e_a ⊗ e_b + (q - q⁻¹) e_b ⊗ e_a`. Its eigenvalues are `q` and `-q⁻¹`.

See more: crampe-d-andecy-fused-braids-centralisers p.27
Convention: the page's operator in the basis numbered backwards from 0 (the form commuting with `U_q(gl_N)` for `ΔE = E ⊗ K + 1 ⊗ E`); sources differ on normalisation, others add the scalar `q^(-1/N)`, here none, as on the page; `k` is any commutative ring with a unit `q`. -/
noncomputable def jimboRMatrix (q : kˣ) (N : ℕ) :
    Module.End k ((Fin N → k) ⊗[k] (Fin N → k)) :=
  ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))).constr k fun p =>
    if p.1 = p.2 then (q : k) • (Pi.basisFun k (Fin N) p.1 ⊗ₜ[k] Pi.basisFun k (Fin N) p.2)
    else
      Pi.basisFun k (Fin N) p.2 ⊗ₜ[k] Pi.basisFun k (Fin N) p.1 +
        if p.2 < p.1 then
          ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Pi.basisFun k (Fin N) p.1 ⊗ₜ[k] Pi.basisFun k (Fin N) p.2)
        else 0

end QuantumGroup
