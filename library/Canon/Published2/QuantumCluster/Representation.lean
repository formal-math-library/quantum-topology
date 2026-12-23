/-
Irreducible representations of Heisenberg algebras, and the intertwiners of cluster mutations.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Published2.QuantumCluster.Lattice
import Canon.StateIntegral.FockGoncharovLine

/-!
# Representations of quantum cluster varieties

A real vector space `V` with a skew-symmetric form `(·,·)` has a Heisenberg algebra, with
self-adjoint generators `x v` for which `[x u, x v] = 2πiħ (u, v)`.  A representation is given by
the unitaries `W v = exp (i x v)`.  For a feed the space is `ℝ ^ I` with the form of its lattice,
for the symplectic double of the feed it is that of the double.

A mutation gives an operator from a representation of the mutated feed to one of the feed.  It is
the product of a unitary for the monomial part of the mutation and a function of the generators,
the quantum dilogarithm `Φ^ħ`.

## Main definitions

* `Published2.QuantumCluster.IsHeisenbergRepresentation`: the irreducible representations with a
  central character.
* `Published2.QuantumCluster.IsMutationIntertwiner`: the intertwiners of a mutation for the quantum
  cluster `X`-variety.
* `Published2.QuantumCluster.IsDoubleMutationIntertwiner`: those for the quantum double.
-/

noncomputable section

open Cluster

namespace Published2.QuantumCluster

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The operators `W v`, `v ∈ V`, of the complex Hilbert space `H` are an irreducible representation
of the Heisenberg algebra of the form `ω` with the central character `lam`: `W v = exp (i x v)` for
self-adjoint operators `x v` with `[x u, x v] = 2πiħ ω(u, v)`, which is the relation
`W u W v = exp (-πiħ ω(u, v)) W (u + v)`.  A vector `z` of the radical of `ω` acts by the scalar
`exp (i lam z)`, the space is not zero, and it has no closed invariant subspaces but zero and
itself.

See more: fock-goncharov-quantum-dilogarithm p.8
See more: fock-goncharov-quantum-dilogarithm p.45 -/
structure IsHeisenbergRepresentation [CompleteSpace H] (ω : LinearMap.BilinForm ℝ V) (ħ : ℝ)
    (lam : LinearMap.ker ω →ₗ[ℝ] ℝ) (W : V → H →L[ℂ] H) : Prop where
  /-- The space is not zero. -/
  nontrivial : Nontrivial H
  /-- The operators `W (t v) = exp (i t x v)` are a unitary group, of a self-adjoint `x v`. -/
  unitaryGroup : ∀ v, UnitaryGroup fun t : ℝ => W (t • v)
  /-- The commutation relations. -/
  map_mul : ∀ u v, W u * W v =
    Complex.exp ((-(Real.pi * ħ * ω u v) : ℝ) * Complex.I) • W (u + v)
  /-- The central character. -/
  map_radical : ∀ z : LinearMap.ker ω, W z = Complex.exp ((lam z : ℝ) * Complex.I) • 1
  /-- Irreducibility. -/
  irreducible : ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ v, ∀ x ∈ K, W v x ∈ K) →
    K = ⊥ ∨ K = ⊤

variable [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {I : Type*} [Fintype I] [DecidableEq I] {f : RationalFeed I} {ħ : ℝ}

/-- The operator `K` is an intertwiner of the mutation of the feed `f` in the direction `k`, from
the space of the representation `W'` of the mutated feed to that of the representation `W` of `f`:
it is `Φ^ħ(x k) K'` with the quantum dilogarithm `Φ^ħ` of parameter `ħ / d k` and a unitary `K'`
that carries each generator of the mutated feed to its image under the monomial part of the
mutation.

See more: fock-goncharov-quantum-dilogarithm p.9
See more: fock-goncharov-quantum-dilogarithm p.34
Convention: ħ > 0, else Φ is the constant 1. K' is unique up to a phase, and so is K. That W' is a representation of the mutated feed, with the same central character, follows from the existence of K'. -/
def IsMutationIntertwiner (k : I) {lam : LinearMap.ker (latticeForm ℝ f) →ₗ[ℝ] ℝ}
    {W : (I → ℝ) → H →L[ℂ] H} (hW : IsHeisenbergRepresentation (latticeForm ℝ f) ħ lam W)
    (W' : (I → ℝ) → H' →L[ℂ] H') (K : H' →L[ℂ] H) : Prop :=
  ∃ K' : H' ≃ₗᵢ[ℂ] H, (∀ v x, K' (W' v x) = W (monomialMap ℝ f.ε k v) (K' x)) ∧
    K = UnitaryGroup.functionalCalculus (hW.unitaryGroup (Pi.single k 1))
      (Complex.fockGoncharovPhiLine (ħ / f.d k)) ∘L K'.toLinearIsometry.toContinuousLinearMap

/-- The operator `K` is an intertwiner of the mutation of the feed `f` in the direction `k` for the
quantum double, from the space of the representation `W'` of the double of the mutated feed to that
of the representation `W` of the double of `f`: it is `Φ^ħ(x k) Φ^ħ(x̃ k)⁻¹ K'` with the quantum
dilogarithm `Φ^ħ` of parameter `ħ / d k` and a unitary `K'` that carries each generator of the
double of the mutated feed to its image under the monomial part of the mutation.

See more: fock-goncharov-quantum-dilogarithm p.10
See more: fock-goncharov-quantum-dilogarithm p.34
Convention: ħ > 0, else Φ is the constant 1. K' is unique up to a phase, and so is K; the source's K' is the pull-back on functions of the positive coordinates of the A-torus. |Φ| = 1 on ℝ, so that Φ⁻¹ is the conjugate of Φ. -/
def IsDoubleMutationIntertwiner (k : I) {lam : LinearMap.ker (doubleForm ℝ f) →ₗ[ℝ] ℝ}
    {W : (I → ℝ) × (I → ℝ) → H →L[ℂ] H}
    (hW : IsHeisenbergRepresentation (doubleForm ℝ f) ħ lam W)
    (W' : (I → ℝ) × (I → ℝ) → H' →L[ℂ] H') (K : H' →L[ℂ] H) : Prop :=
  ∃ K' : H' ≃ₗᵢ[ℂ] H, (∀ v x, K' (W' v x) = W (doubleMonomialMap ℝ f.ε k v) (K' x)) ∧
    K = UnitaryGroup.functionalCalculus (hW.unitaryGroup (Pi.single k 1, 0))
        (Complex.fockGoncharovPhiLine (ħ / f.d k)) ∘L
      UnitaryGroup.functionalCalculus (hW.unitaryGroup (oppositeVector ℝ f k))
        (star (Complex.fockGoncharovPhiLine (ħ / f.d k))) ∘L
      K'.toLinearIsometry.toContinuousLinearMap

end Published2.QuantumCluster
