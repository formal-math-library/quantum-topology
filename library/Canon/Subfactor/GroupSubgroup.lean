import Canon.Subfactor.Conjugacy
import Canon.VonNeumann.Hyperfinite
import Mathlib.GroupTheory.Index

/-!
# Group–subgroup subfactors

A finite group `G` with a subgroup `S` and an outer action on the hyperfinite factor `R` of type
II₁ give the inclusion `R ^ G ⊆ R ^ S` of fixed point algebras.

## Main definitions

* `Subfactor.IsOuterAction R α`: no element but `1` acts by an inner automorphism.
* `Subfactor.IsFixedPointAlgebra R α S P`: `P` is the algebra of the points of `R` fixed by `S`.
* `Subfactor.IsGroupSubgroupSubfactor N M n`: `N ⊆ M` is a group–subgroup subfactor with
  `[G : S] = n`.
-/

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An action of a group on a von Neumann algebra `R` by star-automorphisms is outer: for `g ≠ 1`
no unitary of `R` implements the automorphism of `g`.

See more: jones-morrison-snyder-index-5 p.3 -/
def IsOuterAction (R : VonNeumannAlgebra H) {G : Type v} [Group G]
    (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) : Prop :=
  ∀ g, g ≠ 1 → ¬ ∃ u : R.toStarSubalgebra, star u * u = 1 ∧ u * star u = 1 ∧
    ∀ x, α g x = u * x * star u

/-- The von Neumann algebra `P` is the fixed point algebra `R ^ S` of a set `S` of elements of a
group acting on `R`: it consists of the elements of `R` fixed by every element of `S`.

See more: jones-morrison-snyder-index-5 p.36 -/
def IsFixedPointAlgebra (R : VonNeumannAlgebra H) {G : Type v} [Group G]
    (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) (S : Set G)
    (P : VonNeumannAlgebra H) : Prop :=
  P ≤ R ∧ ∀ x : R.toStarSubalgebra, (x : H →L[ℂ] H) ∈ P ↔ ∀ g ∈ S, α g x = x

/-- The inclusion `N ⊆ M` is a group–subgroup subfactor with `[G : S] = n`: it is conjugate to an
inclusion `R ^ G ⊆ R ^ S` for some finite group `G` with a subgroup `S` of index `n` and an outer
action of `G` on a hyperfinite factor `R` of type II₁.

See more: jones-morrison-snyder-index-5 p.36
Convention: fixed-point form R ^ G ⊆ R ^ S, by which the index-5 classification defines the term; R ⋊ S ⊆ R ⋊ G of p. 3 is its dual, and p. 36 takes these subfactors together with their duals. Up to conjugacy; G in the lowest universe, no loss for finite groups. -/
def IsGroupSubgroupSubfactor (N M : VonNeumannAlgebra H) (n : ℕ) : Prop :=
  N ≤ M ∧ ∃ (G : Type) (_ : Group G) (_ : Finite G) (S : Subgroup G) (K : Type u)
    (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (R P Q : VonNeumannAlgebra K) (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
    S.index = n ∧ R.IsIIOneFactor ∧ R.IsHyperfiniteB ∧ IsOuterAction R α ∧
      IsFixedPointAlgebra R α Set.univ P ∧ IsFixedPointAlgebra R α (S : Set G) Q ∧
      AreConjugate N M P Q

end Subfactor
