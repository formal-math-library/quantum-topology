/-
The canonical bases of the Weyl modules of a quantum group at a value of the parameter.
-/
import Canon.Tilting.WeylModule
import Canon.StandardForms.CanonicalBasis
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# The canonical basis of a Weyl module

The canonical basis `B` of the negative part of the quantum group over `ℚ(q)` lies in Lusztig's
integral form over `ℤ[q, q⁻¹]`.  So its elements act on the Weyl modules at every value of the
parameter, and those of them that do not kill the highest weight vector of the simple module over
`ℚ(q)` give a basis of each Weyl module.

## Main definition

* `Published3.QuantumGroup.weylCanonicalBasis C B ζ x`: the canonical basis of the Weyl module of
  highest weight `x` at the unit `ζ` of the commutative ring `B`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup StandardForms.CanonicalBasis

/-- The **canonical basis** (global basis) of the Weyl module `Δ(x)` of highest weight `x` at a unit
`ζ` of a commutative ring `B`, as a set of vectors: the vectors `b v`, where `v` is the highest
weight vector of `Δ(x)` and `b` runs through the elements of the canonical basis of the negative
part `U⁻` whose product with the highest weight vector of the simple module `V(x)` over `ℚ(q)` is
not zero. Here `b`, an element of Lusztig's integral form, acts on `Δ(x)` through its image `1 ⊗ b`
at the parameter `ζ`.

See more: khovanov-lauda-i p.2
See more: standard textbooks
See more: sawin-roots-of-unity p.9
Convention: the second source has the nonzero vectors `b v` of the simple module over `ℚ(q)`; these lie in the lattice whose base change along `q ↦ ζ` is the Weyl module, and their images are taken. The weight `x` is meant to be dominant, in fundamental weight coordinates. -/
def weylCanonicalBasis {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
    (x : I → ℤ) : Set (Tilting.WeylModule C B ζ x) :=
  {w | ∃ b : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
    b.1 ∈ negCanonicalBasis (RootDatum.rootLattice C) ∧
      b.1 • Tilting.WeylModule.genericVector C x ≠ 0 ∧
      w = RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ b •
        Tilting.WeylModule.highestWeightVector C B ζ x}

end Published3.QuantumGroup

end
