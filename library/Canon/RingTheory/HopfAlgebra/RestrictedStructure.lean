import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Restricted Hopf algebra structures

A Hopf algebra structure on a subalgebra `K` of a Hopf algebra `H` is restricted from `H` when the
structure maps of `K` are those of `H`.

## Main definitions

* `HopfAlgebra.IsRestrictedStructure`: the predicate on Hopf algebra structures of a subalgebra.
-/

namespace HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- A Hopf algebra structure `i` on a subalgebra `K` of a Hopf algebra `H` is the *restricted
structure* when its scalars, product, comultiplication, counit and antipode are the restrictions of
those of `H`, that is, when the inclusion of `K` is a map of bialgebras that commutes with the
antipodes.

See more: egno-tensor-categories p.141
See more: standard textbooks -/
def IsRestrictedStructure (K : Subalgebra k H) (i : HopfAlgebra k K) : Prop :=
  letI := i.toAlgebra
  letI := i
  ∃ f : K →ₐc[k] H, ∀ x : K, f x = (x : H) ∧ ((antipode k x : K) : H) = antipode k (x : H)

end HopfAlgebra
