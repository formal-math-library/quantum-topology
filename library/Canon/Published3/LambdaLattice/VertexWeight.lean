import Canon.LambdaLattice.PrincipalGraph

/-!
# The weights of the principal graph of a λ-lattice

A vertex of the principal graph of a λ-lattice is a class of minimal projections of an algebra
`A 0 k`. Its weight is the unnormalised trace of such a projection. The weights are positive, and at
each vertex those of the neighbours add up to `d` times the weight of the vertex.

## Main definition

* `Published3.TracialLattice.vertexWeight L v`: the weight of the vertex `v`.
-/

namespace Published3.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The weight of a vertex** of the principal graph of a λ-lattice of modulus `d`: the real number
`d ^ k * tr p` for a vertex of depth `k`, where `p` is a minimal projection of `A 0 k` in the class
of the vertex and `tr` is the normalised trace of the lattice. So `d ^ k * tr` is the trace of
`A 0 k` in which the unit has the value `d ^ k`. The weight does not depend on `p`.

See more: chen-standard-lambda-lattices p.77
Convention: the source weights a simple object `P` of a module category by the trace of its identity; here the lattice acts on itself, `P` is the class of a minimal projection `p` of `A 0 k`, and this trace is `d ^ k * tr p`. -/
noncomputable def vertexWeight (L : LambdaLattice 𝔄) (v : L.PrincipalVertex) : ℝ :=
  L.modulus ^ v.1 * (L.tr v.2.out.1).re

end Published3.TracialLattice
