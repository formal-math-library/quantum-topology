/-
The action of the pivotal element on a weight module of the unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.QuantumGroup.UnrolledPivotal

/-!
# The pivotal endomorphism of a weight module of `U_q^H sl(2)`

Let `q = exp (π i / r)`.  The element `K ^ (1 - r)` of the unrolled quantum group of `sl(2)` is its
pivotal element.  On a weight module it acts by a linear endomorphism, which is diagonal in a basis
of weight vectors.

## Main definitions

* `Published3.UnrolledSl2.pivotalEndomorphism V`: the endomorphism `v ↦ K ^ (1 - r) v` of `V`.
-/

open QuantumGroup QuantumGroup.UnrolledSl2

namespace Published3

namespace UnrolledSl2

/-- The pivotal endomorphism of a weight module `V` of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)`: the linear endomorphism `v ↦ K ^ (1 - r) v` of the vector space `V`, the
multiplication by the pivotal element `K ^ (1 - r)`.

See more: bcgp-non-semisimple-tqft p.48
Convention: the source takes `r ≥ 2`; the same formula is kept for `r = 1`, and for `r = 0` the element is `1`. -/
noncomputable def pivotalEndomorphism {r : ℕ} (V : WeightModuleB r) : Module.End ℂ V.obj.V :=
  V.obj.ρ (pivotalElement r)

end UnrolledSl2

end Published3
