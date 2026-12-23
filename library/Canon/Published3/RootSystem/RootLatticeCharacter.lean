/-
Weyl characters in the group ring of the root lattice.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Canon.QuantumGroup.WeylCharacter
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Characters in the group ring of the root lattice

If the highest weight of an irreducible representation lies in the root lattice, then so do all its
weights, and the character of the representation is an element of the group ring of the root
lattice.

## Main definition

* `Published3.rootLatticeCharacter`: this character.
-/

namespace Published3

open QuantumGroup

/-- The **character in the group ring of the root lattice** of the irreducible representation whose
highest weight is the element `β` of the root lattice, for a Cartan datum `C` of finite type: the
coefficient of `e^γ` is the multiplicity of the weight `γ`.  It is the element that becomes Weyl's
character of the weight `β` when the root lattice is embedded into the weight lattice.

See more: standard textbooks
Convention: an element of the root lattice is given by its coefficients on the simple roots, a weight by its pairings with the simple coroots. The highest weight is dominant; for the other `β` the value is that of Weyl's formula, `0` or, up to sign, the character of another representation. -/
noncomputable def rootLatticeCharacter {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (β : I → ℤ) : AddMonoidAlgebra ℤ (I → ℤ) :=
  AddMonoidAlgebra.comapDomain C.toWeight hC.toWeight_injective (C.weylCharacter (C.toWeight β))

end Published3
