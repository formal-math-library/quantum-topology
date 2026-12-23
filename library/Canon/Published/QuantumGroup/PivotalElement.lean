/-
The pivotal element of Lusztig's quantum group at a root of unity.
-/
import Canon.QuantumGroup.Restricted
import Canon.QuantumInvariant.WeightForm

/-!
# The pivotal element of Lusztig's quantum group

Let `C` be a Cartan datum of finite type and let `2ρ = ∑ i, n_i α_i` be the sum of its positive
roots.  In Lusztig's integral form of the quantum group, and so in its specialisation at any
value `ζ` of the parameter, there is the group-like element `K_{2ρ} = ∏ i, K_i ^ n_i`.  The
conjugation by it is the square of the antipode, and the trace of its action on a module of
finite rank is the quantum dimension of the module.

## Main definition

* `Published.QuantumGroup.pivotalElement`: the element `K_{2ρ}` of the restricted quantum group
  `QuantumGroup.RestrictedUq` at `ζ`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- The **pivotal element** `K_{2ρ}`, also written `q^{2ρ}`, of Lusztig's quantum group at a unit
`ζ` of a commutative ring `B`, the specialisation of the integral form at `ζ`: the group-like
element `K_{2ρ} = ∏ i, K_i ^ n_i`, where `2ρ = ∑ i, n_i α_i` is the sum of the positive roots and
`K_i` is the group-like element of the simple root `α_i`.

See more: sawin-roots-of-unity p.9
Convention: the group-like elements `K_μ` may be indexed by any lattice datum `R` of `C`, and `ζ` may be any unit; the Cartan datum is meant to be of finite type, as in the source, and for one with infinitely many positive roots, where there is no `2ρ`, the value is `1`. -/
noncomputable def pivotalElement (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ) :
    RestrictedUq R B ζ :=
  RestrictedUq.K R B ζ (∑ i, C.twoRho i • R.root i)

end Published.QuantumGroup
