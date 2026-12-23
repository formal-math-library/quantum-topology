/-
The coefficients of the exponent of the Cartan factor of the universal R-matrix.
-/
import Canon.Published3.RootSystem.CorootGram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The exponent of the Cartan factor of the universal R-matrix

Let `𝔤` be a semisimple Lie algebra with Cartan matrix `(a_ij)` and symmetrizers `d_i`.  The
universal R-matrix of its quantum group has a factor `exp (h/2 • ∑ b_ij H_i ⊗ H_j)` in the Cartan
subalgebra, the diagonal part `QuantumGroup.UhB.diagonalPart`.

## Main definition

* `Published3.DrinfeldJimbo.cartanCoefficient C i j`: the coefficients `b_ij`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The **coefficient `b_ij` of `H_i ⊗ H_j` in the exponent of the Cartan factor** of the universal
R-matrix, for a Cartan datum of finite type with Cartan matrix `(a_ij)` and symmetrizers `d_i`: the
matrix `(b_ij)` is the inverse of the Gram matrix `(a_ij / d_j)` of the simple coroots.

With the inverse `(c_ij)` of the symmetrized Cartan matrix `(d_i a_ij)` it is `b_ij = d_i c_ij d_j`,
and it is the value `(ϖ_i, ϖ_j)` at the fundamental weights of the form with `(α_i, α_j) = d_i
a_ij`.

See more: habiro-le-unified-simple-lie p.43
See more: standard textbooks
Convention: for the coroots `H_i`; the source's `∑ H_α ⊗ H̆_α / d_α` has `H_α = d_i H_i` for `α = α_i`. Outside finite type the matrix may be singular, and then the value is `0`. -/
def cartanCoefficient (C : CartanDatum I) (i j : I) : ℚ :=
  (corootGram C)⁻¹ i j

end Published3.DrinfeldJimbo

end
