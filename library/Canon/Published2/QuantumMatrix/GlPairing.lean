/-
The pairing of the quantum matrix algebra with U_q(gl_n).
-/
import Canon.Lemmas.Links2.QuantumMatrix.VectorCoefficient
import Canon.Published2.QuantumMatrix.Hom

/-!
# The pairing of the quantum matrix algebra with `U_q(gl_n)`

## Main definition

* `Published2.QuantumMatrix.glPairing q n hq`: the pairing of `O_q(M_n)` with `U_q(gl_n)`.
-/

noncomputable section

open QuantumGroup

universe u

namespace Published2.QuantumMatrix

/-- The **dual pairing** `⟨u, a⟩` of `U_q(gl_n)` with the quantum matrix algebra `O_q(M_n)`, as the
homomorphism `a ↦ ⟨·, a⟩` from `O_q(M_n)` to the convolution algebra of `U_q(gl_n)`: it sends the
generator in row `i` and column `j` to the matrix coefficient `t i j` of the vector representation.
Thus `⟨u, a * b⟩ = ∑ ⟨u₁, a⟩ * ⟨u₂, b⟩` for `Δ u = ∑ u₁ ⊗ₜ u₂`, and likewise for the products in
`U_q(gl_n)` and the comultiplication of `O_q(M_n)`.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Noumi, Macdonald's symmetric polynomials as zonal spherical functions on some
quantum homogeneous spaces, arXiv:math/9503224, Section 1.3, (1.17) and (1.20), with (1.14): the
dual pairing of U_q(gl_N) and O(M_q(N)); Hu and Hu, Double-bosonization and Majid's conjecture, (I),
arXiv:1505.02612) -/
def glPairing {k : Type u} [Field k] (q : kˣ) (n : ℕ) (hq : q ^ 2 ≠ 1) :
    OqM k q n →ₐ[k] WithConv (Uq k q (glLattice n) →ₗ[k] k) :=
  lift (Matrix.of (vectorCoefficient q hq)) (isQuantumMatrix_vectorCoefficient hq)

end Published2.QuantumMatrix
