/-
The space of highest weight vectors of a given weight in a module over `U_q(𝔤)`.
-/
import Canon.QuantumGroup.WeightModule

/-!
# Highest weight spaces of a module over `U_q(𝔤)`

The highest weight vectors of one weight in a module over the quantum group `U_q(𝔤)`, together
with zero, form a subspace.  For a semisimple module its dimension is the multiplicity of the
simple module of that highest weight.

## Main definitions

* `Published3.QuantumGroup.highestWeightSpace q R V wt`: the highest weight space of weight `wt`
  of `V`.
-/

open QuantumGroup

namespace Published3.QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The **highest weight space** of weight `wt` of a `U_q(𝔤)`-module `V`: the highest weight
vectors of that weight, the vectors of weight `wt` that every `E i` kills, together with zero.

See more: chari-a-n-pressley-quantum-affine-algebras p.8
Convention: zero is included, so that the vectors form a subspace. The weight is integral and enters as the additive map `wt` of exponents of `q`. The quantum group may belong to any Cartan datum and `q` may be any unit. -/
noncomputable def highestWeightSpace (wt : Λ →+ ℤ) : Submodule k V :=
  weightSpace q R V wt ⊓ ⨅ i, LinearMap.ker (Algebra.lsmul k k V (Uq.E k q R i))

end Published3.QuantumGroup
