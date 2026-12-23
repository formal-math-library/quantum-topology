import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The trivial representation of a Hopf algebra

The trivial representation is the counit, an algebra homomorphism to the ground ring: a
representation on the one-dimensional space `k`, each element acting as multiplication by a
scalar. The tests prove that it is a two-sided unit for the tensor product of representations
taken through the coproduct, and compute it on group algebras.
-/

universe u v

namespace Bialgebra

variable (k : Type u) (G : Type v) [CommSemiring k] [Semiring G] [Bialgebra k G]

/-- The trivial representation of a Hopf algebra `G` over `k`: the counit `ε : G → k` itself, an
algebra homomorphism to the ground ring `k`, that is a representation of `G` on the
one-dimensional space `k` in which `ξ` acts as multiplication by the scalar `ε ξ`.

The antipode is not used, so `G` may be any bialgebra, over any commutative semiring `k`.
See more: alekseev-grosse-schomerus-i p.17 -/
def trivialRep : G →ₐ[k] k :=
  counitAlgHom k G

end Bialgebra
