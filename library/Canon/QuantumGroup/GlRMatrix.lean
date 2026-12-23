/-
The R-matrix of quantum gl_N on the square of the vector representation.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Group.Units.Defs

/-!
# The R-matrix of `U_q(gl_N)` on the square of the vector representation

`QuantumGroup.glRMatrix q N` is the numerical matrix `R` of quantum `gl_N`, the coefficient
matrix of the relations of quantized matrix algebras, reflection equation algebras and quantum
Weyl algebras.
-/

namespace QuantumGroup

variable {k : Type*} [CommRing k]

/-- The **R-matrix of `U_q(gl_N)`** on `k^N ⊗ k^N`:
`R = q ∑_i E_ii ⊗ E_ii + ∑_(i ≠ j) E_ii ⊗ E_jj + (q - q⁻¹) ∑_(i > j) E_ij ⊗ E_ji`, where the
entry at the row `(i, k)` and the column `(j, l)` is the coefficient of `E_ij ⊗ E_kl`.  For the flip
`P` the operator `R P` commutes with `U_q(gl_N)`, which acts through `Δ E = E ⊗ K + 1 ⊗ E`.

See more: standard notion (Jordan, White, The center of the reflection equation algebra via quantum minors,
arXiv:1709.09149, §1.2 (after Faddeev, Reshetikhin, Takhtajan, 1990))
Convention: no flip and no scalar in front; the terms with `i > j` carry `q - q⁻¹`, as for the coproduct `Δ E = E ⊗ K + 1 ⊗ E`; any commutative ring and any unit `q` are allowed. -/
def glRMatrix (q : kˣ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) k :=
  Matrix.of fun x y =>
    (if y = x then (if x.1 = x.2 then (q : k) else 1) else 0) +
      if y.1 < x.1 ∧ x.2 = y.1 ∧ y.2 = x.1 then (q : k) - ↑q⁻¹ else 0

end QuantumGroup
