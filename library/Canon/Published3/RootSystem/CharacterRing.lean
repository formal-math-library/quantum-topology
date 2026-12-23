/-
The character ring of a Cartan datum.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The character ring

The formal character of a representation of a semisimple group is an element of the group ring of
the weight lattice that the Weyl group leaves fixed.  For a simply connected group these invariants
are the whole representation ring.

## Main definition

* `Published3.characterRing C`: the ring of the invariants of the Weyl group.
-/

namespace Published3

open QuantumGroup

/-- The **character ring** `ℤ[P]^W` of a Cartan datum `C`: the subring of the elements of the group
ring `ℤ[P]` of the weight lattice `P` that are invariant under the Weyl group `W`.  For a datum of
finite type this is the representation ring of the simply connected complex group with the datum
`C`, in which the class of a representation is its formal character; so the representation ring of
`SL_N` is the character ring of `slDatum N`.

Original citation: Fulton, Harris, Representation Theory.
See more: standard notion (Kirillov, Introduction to Lie Groups and Lie Algebras, §8.1 and Theorem 8.41)
Convention: a weight is given by its coordinates in the fundamental weights, so that `P` is `I → ℤ`; the invariants are taken for every Cartan datum. -/
noncomputable def characterRing {I : Type*} (C : CartanDatum I) :
    Subring (AddMonoidAlgebra ℤ (I → ℤ)) :=
  ⨅ w : C.weylGroup, (AddMonoidAlgebra.mapDomainRingHom ℤ (w.1 : (I → ℤ) →+ (I → ℤ))).eqLocus
    (RingHom.id _)

end Published3
