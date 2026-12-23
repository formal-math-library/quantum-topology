/-
The Gaussian evaluation on the group ring of a root lattice.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The Gaussian evaluation

Let `Y` be the root lattice of a Cartan datum, with its invariant form `(β, γ)`.  The Gaussian
evaluation on the group ring of `Y`, also known as the Laplace transform, serves to compute the
quantum invariants of the homology spheres that are obtained by surgery on a knot.

## Main definition

* `Published3.gaussianEvaluation`: the linear functional `e^γ ↦ q ^ (-ε (γ, γ) / 2)` on the group
  ring of `Y`.
-/

namespace Published3

open QuantumGroup

/-- The **Gaussian evaluation**, or **Laplace transform**, of framing `ε = ±1` on the group ring
`k[Y]` of the root lattice `Y` of a Cartan datum, at a unit `q` of the commutative ring `k`: the
`k`-linear map `k[Y] → k` that sends the basis element `e^γ` to `q ^ (-ε (γ, γ) / 2)`, for every `γ`
in `Y`.  The exponent is an integer, since the square length `(γ, γ)` of an element of the root
lattice is even.  For `𝔰𝔩₂` the group ring consists of the Laurent polynomials in `x = e^α`, and
`x ^ n` goes to `q ^ (-ε n ^ 2)`.

See more: standard notion (the Laplace transform of A. Beliakova, C. Blanchet and T. Lê, for any root lattice)
Convention: the form is that of the Cartan datum, `(α_i, α_j) = d i * a i j`; the framing `ε` is one of the two signs, `1` or `-1`. -/
noncomputable def gaussianEvaluation {I k : Type*} [Fintype I] [CommRing k] (C : CartanDatum I)
    (ε : ℤˣ) (q : kˣ) : AddMonoidAlgebra k (I → ℤ) →ₗ[k] k :=
  Finsupp.linearCombination k (fun γ : I → ℤ => ((q ^ (-ε * (C.rootNorm γ / 2)) : kˣ) : k)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

end Published3
