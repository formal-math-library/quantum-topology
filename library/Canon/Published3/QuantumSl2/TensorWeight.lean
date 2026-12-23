import Canon.QuantumSl2.WeightModule

/-!
# Weights of the basis vectors of a tensor product of weight modules

A tensor product of finitely many weight modules of quantum `sl₂` has a basis formed by the tensors
of basis vectors of the factors. The weights of the factors of such a tensor add up to its weight.

## Main definitions

* `Published3.tensorWeight X x`: the weight of the basis vector `⨂ j, x j` of the tensor product of
  the weight modules `X j`.
-/

namespace Published3

/-- The weight of the basis vector `⨂ j, x j` of the tensor product of finitely many weight modules
`X j` of quantum `sl₂`, where `x j` is a vector of the weight basis of `X j`: the sum of the weights
of the factors `x j`. The generator `K` multiplies this basis vector by `q` to the power
`tensorWeight X x`.

In the tensor power `V_n^{⊗m}` of the irreducible module of highest weight `n`, with the basis
`v_0, …, v_n` in which `v_i` has the weight `n - 2 i`, the tensor `v_{x 1} ⊗ ⋯ ⊗ v_{x m}` has the
weight `∑ j, (n - 2 * x j)`.

See more: garoufalidis-le-q-holonomic p.12
Convention: the source gives this number as the exponent in the action of `K` on the tensors of basis vectors, for irreducible modules of the dimensions `n_j`, whose highest weights are `n_j - 1`; here the factors are any weight modules. -/
def tensorWeight {k : Type*} [Field k] {q : kˣ} {J : Type*} [Fintype J]
    (X : J → QuantumSl2.WeightModuleB q) (x : ∀ j, (X j).ι) : ℤ :=
  ∑ j, (X j).wt (x j)

end Published3
