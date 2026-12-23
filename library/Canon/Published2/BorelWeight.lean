/-
The partial order on the weights of the Borel subalgebra of a quantum loop algebra.
-/
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# The partial order on the weights of the Borel subalgebra

A weight of the Borel subalgebra of a quantum loop algebra is a family `ω : I → ℂˣ` of eigenvalues
of the elements `k_i`. The simple roots are the weights by which the elements `e_i` move the weight
spaces, and they order the weights.

## Main definition

* `Published2.BorelWeight.IsBelow C q ω ω'`: the weight `ω'` is `ω` times a product of simple roots.
-/

namespace Published2.BorelWeight

open QuantumGroup QuantumGroup.QuantumAffine

/-- The **partial order** `ω ≤ ω'` on the weights: the quotient `ω / ω'` is a product of inverses of
the simple roots `ᾱ_i = (q_j^{a_ji})_j`. The product may be empty and may have repeated factors.

See more: frenkel-hernandez-baxter-s-relations p.9
Convention: any Cartan datum and any `q`; it is a partial order if the Cartan matrix is invertible, as in finite type, and `q` is not a root of unity. -/
def IsBelow {I : Type} (C : CartanDatum I) (q : ℂˣ) (ω ω' : I → ℂˣ) : Prop :=
  ω / ω' ∈ Submonoid.closure
    (Set.range fun i => (Borel.weightCharacter C q fun j => C.cartan j i)⁻¹)

end Published2.BorelWeight
