/-
Interactions of quantum lattice systems and their Hamiltonians in finite volumes.
-/
import Canon.Quantum.SiteOperator
import Mathlib.Analysis.Complex.Basic

/-!
# Interactions of quantum lattice systems

A quantum lattice system on a set `V` of sites attaches the space `ℂ ^ d x` to each site `x`. A
finite volume `Λ` has the tensor product of these spaces over its sites, and the operators of a
smaller volume act on it as `A ⊗ 1`. An interaction gives every finite set of sites an operator of
its own, and the Hamiltonian of a finite volume is the sum of the terms inside the volume.

## Main definitions

* `Quantum.Lattice.VolumeOp d Λ`: the operators of the finite volume `Λ`.
* `Quantum.Lattice.includeOp`: `A ↦ A ⊗ 1` from a volume to a larger one.
* `Quantum.Lattice.volumeHamiltonian`: the Hamiltonian of an interaction in a finite volume.
-/

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V]

/-- The algebra of observables of the finite volume `Λ`: the operators on the Hilbert space
`⊗_{x ∈ Λ} ℂ ^ d x`, whose standard basis is given by the configurations `∀ x : Λ, Fin (d x)`.

See more: bmns-automorphic-equivalence-within p.11
Convention: the local spaces are finite-dimensional, given with bases, and `1 ≤ d x` in use, as the source's spaces are not zero (a site with `d x = 0` makes the algebras over it trivial, a default outside its domain); the norm is the operator norm and the star the adjoint. -/
abbrev VolumeOp (d : V → ℕ) (Λ : Finset V) : Type _ :=
  EuclideanSpace ℂ (∀ x : Λ, Fin (d x)) →L[ℂ] EuclideanSpace ℂ (∀ x : Λ, Fin (d x))

variable {d : V → ℕ}

/-- An operator of the volume `X` as an operator of a larger volume `Λ`: it acts in the same way
on the sites of `X` and as the identity on the others.

See more: bmns-automorphic-equivalence-within p.11
Convention: the tensor products are written in the bases of configurations; an operator of `Λ` is supported in `X` when it is the image of an operator of `X`; the map is an identification, injective and isometric, where `1 ≤ d x` at every site, the source's case. -/
noncomputable def includeOp {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X) : VolumeOp d Λ :=
  localOpOn ({i | (i : V) ∈ X} : Finset Λ) (Matrix.of fun a b =>
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A
      (fun i => a ⟨⟨i, h i.2⟩, by simp⟩) (fun i => b ⟨⟨i, h i.2⟩, by simp⟩))

/-- The local Hamiltonian of the interaction `Φ` in the finite volume `Λ`: the sum of the terms
`Φ X ⊗ 1` over all subsets `X` of `Λ`.

See more: bmns-automorphic-equivalence-within p.14
Convention: the part `H_Λ(0)`, which the source adds separately, is taken into the interaction, as every family of volume Hamiltonians comes from one; the terms are self-adjoint in use; the empty set is allowed and gives a multiple of the identity; the local spaces are `ℂ ^ d x` with their standard bases. -/
noncomputable def volumeHamiltonian (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    VolumeOp d Λ :=
  ∑ X : Λ.powerset, includeOp (Finset.mem_powerset.1 X.2) (Φ X)

end Quantum.Lattice
