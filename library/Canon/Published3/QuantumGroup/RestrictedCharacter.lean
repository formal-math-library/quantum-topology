/-
The formal character of a module over the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Character.Basic

/-!
# Formal characters at a value of the parameter

Let `U` be the restricted quantum group, Lusztig's form with divided powers, at a unit `ζ` of a
field, which may be a root of unity. The formal character of a finite-dimensional `U`-module records
the dimensions of its weight spaces.

* `Published3.QuantumGroup.restrictedCharacter ρ`: the formal character of the module given by the
  representation `ρ`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **formal character** `∑ x, dim(V_x) e^x` of a finite-dimensional module `V` over the
restricted quantum group at a unit `ζ` of a field, given by its representation `ρ`: an element of
the group ring of the weight lattice. The sum runs over the weights `x`, and `V_x` is the weight
space of `x`, on which the elements `K_i` and their binomial elements act by the values of the
weight.

Original citation: Jantzen, Lectures on Quantum Groups; Lusztig, Introduction to Quantum Groups.
See more: standard notion (Andersen, BGG categories in prime characteristics, arXiv:2106.00057, Section 2.2
(after Remark 2.2))
Convention: weights are integer vectors, the coordinates in the fundamental weights, and are those of type one: the value is the usual character for modules of type one, and of no use for other modules or in infinite dimension. -/
def restrictedCharacter {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ} {V : Type*}
    [AddCommGroup V] [Module k V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) :
    AddMonoidAlgebra ℤ (I → ℤ) :=
  RestrictedUq.character ρ

end Published3.QuantumGroup

end
