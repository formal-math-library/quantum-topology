import Canon.QuantumGroup.UnrolledWeight

/-!
# Highest weight vectors of the unrolled quantum group of `sl(2)`

Modules over the unrolled quantum group `U_q^H sl(2)` at `q = exp (π i / r)` have weights that are
arbitrary complex numbers, the eigenvalues of the generator `H`.

## Main definitions

* `Published3.UnrolledSl2.IsHighestWeightVector M μ v`: the vector `v` of the module `M` is a
  highest weight vector of weight `μ`.
-/

namespace Published3.UnrolledSl2

open QuantumGroup QuantumGroup.UnrolledSl2

/-- The vector `v` of the finite-dimensional module `M` over the unrolled quantum group
`U_q^H sl(2)` at `q = exp (π i / r)` is a highest weight vector of weight `μ`, a complex number:
it is not zero, it has weight `μ`, that is `H v = μ v`, and `E v = 0`.

In a weight module `K` then acts on `v` as the scalar `q ^ μ = exp (π i μ / r)`. This scalar
determines `μ` only modulo `2 r`.

See more: costantino-geer-patureau-surgery-non-semisimple p.44
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: this is the notion of p.44 for the simple Lie algebra `sl(2)`, where there is one generator `H` and one raising generator `E`; a highest weight vector is not zero. -/
def IsHighestWeightVector {r : ℕ} (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) (μ : ℂ)
    (v : M.V) : Prop :=
  v ≠ 0 ∧ M.ρ H v = μ • v ∧ M.ρ E v = 0

end Published3.UnrolledSl2
