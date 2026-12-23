/-
The invariants of quantum `sl₂` in a weight module and in the even tensor powers of the
fundamental module.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Canon.QuantumSl2.Tensor

/-!
# Invariants of quantum `sl₂` in tensor powers of the fundamental module

A vector `v` of a module over the quantum group `U_q(sl₂)` is invariant when every element `x`
of the quantum group acts on it through the counit, `x v = ε(x) v`.  On the generators this says
`E v = 0`, `F v = 0` and `K v = v`.

## Main definitions

* `QuantumSl2.WeightModuleB.invariants X`: the subspace of invariant vectors of a weight module.
* `QuantumSl2.invSpace q n`: the space `Inv(n)` of invariants in the `2n`-th tensor power of the
  fundamental two-dimensional module.
-/

namespace QuantumSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The invariant vectors of a weight module of quantum `sl₂`: the coordinate vectors `v` in the
weight basis with `E v = 0`, `F v = 0` and `K v = v`, that is, the vectors on which the generators
act through the counit. -/
def WeightModuleB.invariants (X : WeightModuleB q) : Submodule k (X.ι → k) :=
  LinearMap.ker (Matrix.mulVecLin X.E) ⊓ LinearMap.ker (Matrix.mulVecLin X.F) ⊓
    LinearMap.ker (Matrix.mulVecLin (X.K - 1))

/-- The space `Inv(n)` of invariants of quantum `sl₂` in the `2n`-th tensor power `V^{⊗2n}` of its
fundamental two-dimensional module `V`: the vectors `v` of `V^{⊗2n}` with `E v = 0`, `F v = 0` and
`K v = v`.

See more: khovanov-functor-valued-tangles p.2
Convention: `V^{⊗2n}` is the tensor power in the monoidal category of weight modules, on which the quantum group acts through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, `Δ K = K ⊗ K`; its vectors are coordinate vectors in the product weight basis; any field `k` and any unit `q` are allowed. -/
def invSpace (q : kˣ) (n : ℕ) :
    Submodule k ((BraidRep.tensorPow (stdModule q) (2 * n)).ι → k) :=
  (BraidRep.tensorPow (stdModule q) (2 * n)).invariants

end QuantumSl2
