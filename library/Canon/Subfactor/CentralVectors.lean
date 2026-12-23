import Canon.Subfactor.Bimodule
import Canon.Subfactor.Index

/-!
# Central vectors of the tensor powers of a subfactor

For a subalgebra `N` of a complex algebra `M`, the tensor power `M ⊗_N ⋯ ⊗_N M` with `k` factors
is an `N`-`N` bimodule: `N` multiplies the first factor on the left and the last factor on the
right. A vector `t` of it is *central* when `n t = t n` for every `n` in `N`. For a subfactor
`N ≤ M` of finite index the central vectors form the vector space `V_k`. It has finite dimension,
although the tensor power has not, and it is a copy of the higher relative commutant
`N' ∩ M_{k-1}` of the Jones tower.

## Main definitions

* `Subfactor.TensorPower.centralVectors N k`: the central vectors of `Subfactor.TensorPower N k`,
  for a subalgebra `N` of a complex algebra.
* `Subfactor.centralVectors N M hN hM hNM hfin k`: the space `V_k` of a subfactor `N ≤ M` of
  finite index.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

/-- The central vectors of the `N`-`N` bimodule `M ⊗_N M ⊗_N ⋯ ⊗_N M` with `k` factors `M`, for
a subalgebra `N` of a complex algebra `M` and a positive integer `k`: the vectors `t` of the
tensor power with `n t = t n` for every `n` in `N`, where `n t` multiplies the first factor by
`n` on the left and `t n` multiplies the last factor by `n` on the right. They form a complex
vector subspace of the tensor power. -/
def TensorPower.centralVectors {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)
    (k : ℕ+) : Submodule ℂ (TensorPower N k) where
  carrier := {t | ∀ n : N, ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t}
  add_mem' := fun hs ht n => by rw [smul_add, smul_add, hs n, ht n]
  zero_mem' := fun n => by rw [smul_zero, smul_zero]
  smul_mem' := fun c t ht n => by
    rw [smul_comm ((n : M) ⊗ₜ[ℂ] op (1 : M)) c t, smul_comm ((1 : M) ⊗ₜ[ℂ] op (n : M)) c t, ht n]

/-- The space `V_k` of a subfactor `N ≤ M` of finite index, where `N` and `M` are von Neumann
algebras on a Hilbert space which are factors of type II₁ and the Jones index `[M : N]` is
finite, for a positive integer `k`: the central vectors of the `N`-`N` bimodule
`M ⊗_N M ⊗_N ⋯ ⊗_N M` with `k` factors `M`. These are the vectors `t` of the tensor power with
`n t = t n` for every `n` in `N`, where `n t` multiplies the first factor by `n` on the left and
`t n` multiplies the last factor by `n` on the right; they form a complex vector subspace.

The tensor power is that of `N` seen as a subalgebra of the algebra `M`. The four hypotheses say
that `N ≤ M` is a subfactor of finite index; the space does not depend on their proofs.

See more: jones-planar-algebras-i p.7
See more: jones-planar-algebras-i p.7
Convention: the tensor power is the algebraic one, `Subfactor.TensorPower`, as finite index allows; that `V_k` has finite dimension is a theorem and not part of the definition. -/
def centralVectors {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (_hN : N.IsIIOneFactor) (_hM : M.IsIIOneFactor) (_hNM : N ≤ M)
    (_hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (k : ℕ+) :
    Submodule ℂ (TensorPower (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :=
  TensorPower.centralVectors (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k

end Subfactor
