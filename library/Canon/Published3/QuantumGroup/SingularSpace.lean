/-
The singular vectors of a given weight in a module over the restricted quantum group.
-/
import Canon.QuantumGroup.RestrictedWeight

/-!
# Singular vectors at a value of the parameter

Let `U` be the restricted quantum group, Lusztig's form with divided powers, at a unit `ζ` of a
commutative ring, which may be a root of unity.  A vector of a `U`-module is singular when all the
divided powers of the raising operators kill it.  At a root of unity it is not enough that the
raising operators themselves do.

## Main definition

* `Published3.QuantumGroup.singularSpace ρ x`: the space of the singular vectors of weight `x`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The space of the **singular vectors** of weight `x` in a module `V` over the restricted quantum
group `U`, which acts through `ρ`: the vectors of weight `x` that every divided power `E_i^(n)` with
`n ≥ 1` kills, for every `i`.  Such a vector is also called *primitive*, or, if it is not zero, a
*highest weight vector*.

See more: standard notion (Fiebig, Quantum tilting modules over local rings, arXiv:2207.14516, Proof of
Proposition 5.4; Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Definition 25.4; Kleshchev,
Lectures on Infinite Dimensional Lie Algebras)
Convention: weights are integer vectors, the coordinates in the fundamental weights. -/
noncomputable def singularSpace {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
    {V : Type*} [AddCommGroup V] [Module B V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (x : I → ℤ) :
    Submodule B V :=
  RestrictedUq.weightSpace ρ x ⊓
    ⨅ (i : I) (n : ℕ) (_ : 1 ≤ n), LinearMap.ker (ρ (RestrictedUq.E _ B ζ i n))

end Published3.QuantumGroup
