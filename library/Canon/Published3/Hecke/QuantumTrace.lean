import Canon.YangBaxter.PartialTrace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The quantum trace

The quantum trace over a module `V` of a quantum group takes the endomorphisms of `U ⊗ V` to those
of `U`: it is the partial trace, weighted with the action of the group-like element `K_{2ρ}` on `V`.

The Hecke algebra on `n` strands acts on the tensor power `V^{⊗n}` of `V = k^N` by Jimbo's
R-matrix in neighbouring factors.  The quantum traces over `V^{⊗n}` of this action are the traces on
the Hecke algebras from which the link invariants of `sl_N` come.

## Main definitions

* `Published3.quantumTrace U V μ`: the quantum trace `End (U ⊗ V) → End U`, for the action `μ` of
  `K_{2ρ}` on `V`.
* `Published3.vectorEnhancement q N`: the enhancement `μ` of `V = k^N`, a diagonal operator.
-/

namespace Published3

open scoped TensorProduct

/-- The **quantum trace** over `V` of the endomorphisms of `U ⊗ V`, for modules `U` and `V` over a
quantum group whose element `K_{2ρ}`, the enhancement of the R-matrix, acts on `V` by `μ`.  It takes
`∑ xᵢ ⊗ yᵢ` to the endomorphism `∑ Tr (yᵢ μ) xᵢ` of `U`.

See more: liu-peng-proof-labastida-marino p.8
Convention: it is defined on all linear endomorphisms, and takes endomorphisms of modules to such; of the module `V` only the operator `μ` is needed; `U` and `V` are finite and free over any commutative ring. -/
noncomputable def quantumTrace {k : Type*} [CommRing k] (U V : Type*) [AddCommGroup U] [Module k U]
    [Module.Free k U] [Module.Finite k U] [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] (μ : Module.End k V) : Module.End k (U ⊗[k] V) →ₗ[k] Module.End k U :=
  YangBaxter.partialTraceRight k U V ∘ₗ LinearMap.mulRight k (μ.lTensor U)

/-- The enhancement of the R-matrix of the vector representation `V = k^N` of the quantum group of
`sl_N`: the operator `μ` on `V` by which the group-like element `K_{2ρ}` acts. It multiplies the
basis vector `e_a`, `a = 0, …, N - 1`, by `q^(N - 1 - 2a)`.

See more: liu-peng-proof-labastida-marino p.19
Convention: the source's `q` is `q⁻²` here, so that its factor for `X_i`, `i = a + 1`, is `q^(N + 1 - 2i)`; `k` is any commutative ring with a unit `q`. -/
noncomputable def vectorEnhancement {k : Type*} [CommRing k] (q : kˣ) (N : ℕ) :
    Module.End k (Fin N → k) :=
  Matrix.toLin' (Matrix.diagonal fun a : Fin N => ((q ^ ((N : ℤ) - 1 - 2 * a) : kˣ) : k))

end Published3
