/-
The q-antisymmetric tensors of the vector representation of quantum gl(N).
-/
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.JimboRMatrix

/-!
# The `q`-antisymmetric tensors

The braiding of the vector representation `V` of quantum `gl(N)` has the eigenvalues `q` and
`-q⁻¹`. The tensors on which it acts by `-q⁻¹` at every two neighbouring factors are the quantum
analogue of the antisymmetric tensors: they form the `k`-th braided exterior power of `V`.

## Main definitions

* `Published3.qAntisymmetricTensors q N k`: the `q`-antisymmetric tensors in `V^{⊗k}`.
-/

open scoped TensorProduct

namespace Published3

variable {R : Type*} [CommRing R]

/-- The **`q`-antisymmetric tensors** of degree `k` on `V = R^N`, the `k`-th braided exterior power
of the vector representation of quantum `gl(N)`: the tensors `t` in `V^{⊗k}` with
`σ_i t = -q⁻¹ t` for the braiding `σ_i` of the factors `i` and `i + 1`, for every `i`. Here the
braiding is Jimbo's R-matrix composed with the flip, with the eigenvalues `q` and `-q⁻¹`; for
`q = 1` it is the flip and these are the antisymmetric tensors.

See more: standard notion (A. Berenstein, S. Zwicknagl, Braided symmetric and exterior algebras)
Convention: the braided exterior power as a submodule of the tensor power, not as a quotient; the braiding is `QuantumGroup.jimboRMatrix`, and rescaling it by a unit rescales the eigenvalue. -/
noncomputable def qAntisymmetricTensors (q : Rˣ) (N k : ℕ) : Submodule R (⨂[R]^k (Fin N → R)) :=
  ⨅ i : Fin (k - 1), LinearMap.ker
    (TensorPower.adjacentOperator R (Fin N → R) k i (QuantumGroup.jimboRMatrix q N) +
      ((q⁻¹ : Rˣ) : R) • LinearMap.id)

end Published3
