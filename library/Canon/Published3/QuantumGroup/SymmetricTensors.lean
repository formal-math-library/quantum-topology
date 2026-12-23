/-
The q-symmetric tensors of the vector representation of quantum gl(N).
-/
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
# The `q`-symmetric tensors

The braiding of the vector representation `V` of quantum `gl(N)` has the eigenvalues `q` and
`-q⁻¹`. The tensors on which it acts by `q` at every two neighbouring factors are the quantum
analogue of the symmetric tensors. They have a basis of `q`-symmetrised tensors of words, one for
every multiset of letters.

## Main definitions

* `Published3.qSymmetricTensors q N k`: the `q`-symmetric tensors in `V^{⊗k}`.
* `Published3.qSymmetrisedTensor q w`: the `q`-symmetrised tensor of the word `w`.
-/

open scoped TensorProduct

namespace Published3

variable {R : Type*} [CommRing R]

/-- The **`q`-symmetric tensors** of degree `k` on `V = R^N`, the `k`-th braided symmetric power of
the vector representation of quantum `gl(N)`: the tensors `t` in `V^{⊗k}` with `σ_i t = q t` for the
braiding `σ_i` of the factors `i` and `i + 1`, for every `i`. Here the braiding is Jimbo's R-matrix
composed with the flip, with the eigenvalues `q` and `-q⁻¹`; for `q = 1` it is the flip and these
are the symmetric tensors.

See more: standard notion (A. Berenstein, S. Zwicknagl, Braided symmetric and exterior algebras)
Convention: the braided symmetric power as a submodule of the tensor power, not as a quotient; the braiding is `QuantumGroup.jimboRMatrix`, and rescaling it by a unit rescales the eigenvalue. -/
noncomputable def qSymmetricTensors (q : Rˣ) (N k : ℕ) : Submodule R (⨂[R]^k (Fin N → R)) :=
  ⨅ i : Fin (k - 1), LinearMap.ker
    (TensorPower.adjacentOperator R (Fin N → R) k i (QuantumGroup.jimboRMatrix q N) -
      (q : R) • LinearMap.id)

/-- The **`q`-symmetrised tensor** of a word `w` of length `k` in the letters `0, …, N - 1`: the sum
over the different rearrangements `v` of `w` of `q ^ inv(v) e_v`, with `inv(v)` the number of pairs
of positions `i < j` with `v j < v i` and `e_v` the tensor product of the basis vectors `e_{v j}` of
`V = R^N`. It depends only on how often each letter occurs in `w`. These tensors form a basis of the
`q`-symmetric tensors of degree `k`.

Original citation: Jimbo, A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang–Baxter equation.
See more: standard notion (Crampé and Poulain d'Andecy, Fused braids and centralisers of tensor representations
of U_q(gl_N), arXiv:2001.11372, Sections 1 and 5 (after Jimbo, 1986))
Convention: letters and positions are numbered from 0; normalised by the coefficient 1 at the increasing rearrangement of `w`. -/
noncomputable def qSymmetrisedTensor (q : Rˣ) {N k : ℕ} (w : Fin k → Fin N) :
    ⨂[R]^k (Fin N → R) :=
  ∑ v ∈ Finset.univ.image fun σ : Equiv.Perm (Fin k) => w ∘ σ,
    (q : R) ^ (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ v p.2 < v p.1).card •
      PiTensorProduct.tprod R fun j => Pi.single (v j) 1

end Published3
