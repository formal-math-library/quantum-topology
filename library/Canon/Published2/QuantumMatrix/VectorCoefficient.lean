/-
The matrix coefficients of the vector representation of U_q(gl_n).
-/
import Canon.QuantumGroup.GlVector
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The matrix coefficients of the vector representation of `U_q(gl_n)`

## Main definition

* `Published2.QuantumMatrix.vectorCoefficient q hq i j`: the coefficient in row `i` and column `j`.
-/

noncomputable section

open QuantumGroup

universe u

namespace Published2.QuantumMatrix

/-- The **matrix coefficient** `t i j` of the vector representation `k^n` of `U_q(gl_n)`: the linear
functional that sends `u` to the `i`-th coordinate of `u • v_j`, for the standard basis `v`.  It is
an element of the convolution algebra of `U_q(gl_n)`, the dual space with the product
`(f * g) u = ∑ f u₁ * g u₂` for `Δ u = ∑ u₁ ⊗ₜ u₂`.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Noumi, Macdonald's symmetric polynomials as zonal spherical functions on some
quantum homogeneous spaces, arXiv:math/9503224, Section 1.2, (1.14); Section 1.3, (1.20); after
Faddeev, Reshetikhin and Takhtajan, 1990) -/
def vectorCoefficient {k : Type u} [Field k] (q : kˣ) {n : ℕ} (hq : q ^ 2 ≠ 1) (i j : Fin n) :
    WithConv (Uq k q (glLattice n) →ₗ[k] k) :=
  WithConv.toConv
    (LinearMap.proj i ∘ₗ LinearMap.applyₗ (Pi.single j 1) ∘ₗ (glVectorRep q n hq).toLinearMap)

end Published2.QuantumMatrix
