/-
Formal characters of endomorphisms of representations of a quantum group.
-/
import Canon.QuantumGroup.LusztigRep
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Formal characters of endomorphisms

An endomorphism of a representation of Lusztig's integral form of a quantum group preserves the
weight spaces.  Its formal character records the traces on them; for the identity these are the
dimensions of the weight spaces.

## Main definition

* `Published3.QuantumGroup.endCharacter K f`: the formal character of the endomorphism `f`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **formal character** `∑ x, tr (f | V_x) e^x` **of an endomorphism** `f` of a representation
`V` of Lusztig's integral form over a commutative ring `k`, free of finite rank over `k`.  The sum
is over the weights `x`, and `V_x` is the weight space.  The traces are those of the extensions of
`f` to the vector spaces `K ⊗ V_x` over a field `K`, for instance the field of fractions if `k` is a
domain, so that the formal character is an element of the group algebra `K[Λ]` of the weight
lattice.

See more: standard textbooks -/
def endCharacter {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ} (K : Type*)
    [Field K] [Algebra k K] {V : FreeLusztigRep G k q} (f : V ⟶ V) : AddMonoidAlgebra K Λ :=
  ∑ᶠ x, AddMonoidAlgebra.single x (LinearMap.trace K (K ⊗[k] V.obj.weight x)
    ((f.hom.1.restrict (f.hom.2.2 x)).baseChange K))

end Published3.QuantumGroup

end
