/-
The formal character of the adjoint representation.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The character of the adjoint representation

A semisimple Lie algebra acts on itself by the bracket.  The weights of this representation are `0`,
whose weight space is the Cartan subalgebra, and the roots, each of multiplicity one.

## Main definition

* `Published3.adjointCharacter`: the formal character of this representation.
-/

namespace Published3

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The **formal character of the adjoint representation** of the semisimple Lie algebra of a Cartan
datum `C` of finite type: the rank times `e^0` plus the sum of the `e^β` over all roots `β`. It lies
in the group ring `ℤ[I → ℤ]` of the weight lattice.

See more: standard textbooks
Convention: a weight is given by its coordinates `x i = ⟨x, α_i^∨⟩` in the fundamental weights.  A datum that is not of finite type is outside the domain: there the formula is read with the real roots, and the sum over infinitely many of them is `0`. -/
noncomputable def adjointCharacter : AddMonoidAlgebra ℤ (I → ℤ) :=
  AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) +
    ∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)

end Published3
