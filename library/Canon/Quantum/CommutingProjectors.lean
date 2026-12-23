import Canon.Quantum.SiteOperator
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hamiltonians made of commuting local projectors

A family of orthogonal projections `Q i`, each acting inside a region `R i` of sites and any two
commuting, has as its Hamiltonian the sum `∑ i, Q i`. The states that no term inside a set `S`
penalises form the local ground space of `S`; the family is frustration-free when the local
ground space of the whole system is nonzero.

## Main definitions

* `Quantum.IsCommutingLocalProjectors`: the families of commuting local projectors.
* `Quantum.localGroundSpace`: the common kernel of the terms that lie inside a set of sites.
-/

namespace Quantum

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] {ι : Type*}

/-- The operators `Q i` are commuting local projectors for the regions `R i`: each is an orthogonal
projection that acts only on the sites of its region, and any two of them commute. The Hamiltonian
of the family is the sum of the `Q i`.

See more: standard textbooks
Convention: local means supported in a given region `R i` for each index; frustration-freeness, that the projectors have a common zero vector, is asked separately where it is needed, as `localGroundSpace R Q Finset.univ ≠ ⊥`. -/
structure IsCommutingLocalProjectors {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*}
    [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] {ι : Type*} (R : ι → Finset X)
    (Q : ι → EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) : Prop where
  /-- every term is an orthogonal projection -/
  isStarProjection : ∀ i, IsStarProjection (Q i)
  /-- every term acts inside its region -/
  support_subset : ∀ i, support (Q i) ⊆ (R i : Set X)
  /-- any two terms commute -/
  commute : ∀ i j, Commute (Q i) (Q j)

/-- The local ground space of a set `S` of sites, for terms `Q i` with regions `R i`: the vectors
annihilated by every term whose region lies in `S`. For commuting projectors it is the range of
the product of the complementary projections `1 - Q i` over these terms; for `S` the set of all
sites it is the common kernel of all terms, the ground space of a frustration-free family.

See more: bhm-topological-quantum-order p.6
Convention: the regions may have any shape, the source taking squares of two by two sites; a set that contains no region has the whole space; the subspace stands also for the projector onto it. -/
noncomputable def localGroundSpace (R : ι → Finset X)
    (Q : ι → EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) (S : Finset X) :
    Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)) :=
  ⨅ i ∈ {i | R i ⊆ S}, LinearMap.ker (Q i).toLinearMap

end Quantum
