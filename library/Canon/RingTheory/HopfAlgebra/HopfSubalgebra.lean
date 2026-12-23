import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Hopf subalgebras

A subalgebra of a Hopf algebra over a field is a Hopf subalgebra when it is closed under the
comultiplication and the antipode. Over a field the map `K ⊗ K → H ⊗ H` induced by the inclusion
of a subspace is injective, so the restricted operations make such a `K` a Hopf algebra.

## Main definitions

* `HopfAlgebra.IsHopfSubalgebra`: the predicate on subalgebras.
-/

namespace HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- A subalgebra `K` of a Hopf algebra `H` over a field `k` is a *Hopf subalgebra* if `Δ` maps it
into `K ⊗ K`, regarded as a subspace of `H ⊗ H`, and the antipode maps it into itself. The unit
and the closure under multiplication are part of being a subalgebra.

See more: egno-tensor-categories p.141
See more: standard textbooks -/
structure IsHopfSubalgebra (K : Subalgebra k H) : Prop where
  /-- The comultiplication maps `K` into the image of `K ⊗ K` in `H ⊗ H`. -/
  comul_mem : ∀ x ∈ K,
    Coalgebra.comul (R := k) x ∈ (Algebra.TensorProduct.map K.val K.val).range
  /-- The antipode maps `K` into itself. -/
  antipode_mem : ∀ x ∈ K, antipode k x ∈ K

end HopfAlgebra
