/-
The tensor of an n-valent vertex in the skein theory of SL(n).
-/
import Canon.Lemmas.Garside.Inversion
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The tensor of an `n`-valent vertex

In the skein theory of `SL(n)` a web is a graph with oriented edges whose interior vertices are
sources or sinks of valency `n`. Its quantum invariant colours the edges with the vector
representation `V` of quantum `sl(n)` and each vertex with an invariant tensor, unique up to a
scalar: a quantum analogue of the volume form.

## Main definitions

* `Published3.SLnVector.vertexTensor v n`: this tensor in `V^{⊗n}`.
-/

open scoped TensorProduct

namespace Published3.SLnVector

variable {R : Type*} [CommRing R]

/-- The **tensor of an `n`-valent vertex** in the `n`-th tensor power of `V = R^n`, with the basis
`e_0, …, e_(n-1)`: `a ∑_σ (-q)^ℓ(σ) e_σ(n-1) ⊗ ⋯ ⊗ e_σ(0)`, the sum over all permutations `σ`, with
`ℓ(σ)` the number of inversions of `σ`, `q = v^(2n)` and `a = v^(-(n choose 2)(2n+1))`. The factor
`k` belongs to the `k`-th leg of the vertex.

See more: le-yu-quantum-traces-sl p.28; sikora-skein-theory-su p.10
Convention: `v` stands for `q^(1/(2n))`; indices from `0`; scaled by `a` and with the basis numbered as by Lê and Yu (Sikora takes `a = 1` and the basis in the opposite order); the factors in the order of the heights of the ends when the vertex is moved to a wall. -/
noncomputable def vertexTensor (v : Rˣ) (n : ℕ) : ⨂[R]^n (Fin n → R) :=
  (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) • ∑ σ : Equiv.Perm (Fin n),
    (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ •
      PiTensorProduct.tprod R fun k => (Pi.single (σ k.rev) 1 : Fin n → R)

end Published3.SLnVector
