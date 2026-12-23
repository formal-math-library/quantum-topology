/-
Local commuting projector Hamiltonians with a conserved on-site charge.
-/
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Algebra.Star.StarProjection

/-!
# Commuting projector Hamiltonians with a charge

A local commuting projector Hamiltonian is a sum of commuting projections, each acting on a set of
sites of small diameter. It has an on-site `U(1)` symmetry when every site carries a charge with
integer eigenvalues and every term conserves the total charge of the sites on which it acts. Kapustin
and Fidkowski show that such systems have no Hall conductance.

## Main definition

* `Published.QuantumLattice.IsChargedProjectorHamiltonian`: the terms and the charges form such a
  Hamiltonian on a quasi-local algebra.
-/

open Quantum.Lattice

namespace Published.QuantumLattice

/-- The terms `Φ X`, one for each finite set `X` of sites, and the charges `Q j` of the sites form a
**local commuting projector Hamiltonian with an on-site `U(1)` symmetry**, of range `R`, on the
quasi-local algebra of the embeddings `ι`: the terms are orthogonal projections, zero unless the
diameter of `X` is less than `R`, and commute with each other; the charges are self-adjoint with
integer eigenvalues; and each term commutes with the total charge of its set of sites.

See more: kapustin-fidkowski-local-commuting-projector p.4
See more: kapustin-fidkowski-local-commuting-projector p.3
See more: kapustin-fidkowski-local-commuting-projector p.2
Convention: the sites are the points of any metric space; the source's finitely many points of a torus are the case where the algebra of all the sites is the quasi-local one, and the plane lattice is the one in infinite volume; local spaces without grading. -/
structure IsChargedProjectorHamiltonian {V : Type*} [DecidableEq V] [PseudoMetricSpace V]
    {d : V → ℕ} {A : Type*} [CStarAlgebra A] (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (Q : ∀ j : V, VolumeOp d {j}) (R : ℝ) : Prop where
  /-- The embeddings present a quasi-local algebra. -/
  isQuasiLocalAlgebra : IsQuasiLocalAlgebra d ι
  /-- The terms are orthogonal projections. -/
  isStarProjection : ∀ X, IsStarProjection (Φ X)
  /-- They have the range `R`. -/
  diam_lt : ∀ X, Φ X ≠ 0 → Metric.diam (X : Set V) < R
  /-- They commute. -/
  commute : ∀ X Y, Commute (ι X (Φ X)) (ι Y (Φ Y))
  /-- The charges are self-adjoint. -/
  isSelfAdjoint_charge : ∀ j, IsSelfAdjoint (Q j)
  /-- Their eigenvalues are integers. -/
  spectrum_charge : ∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n
  /-- Every term conserves the charge of its sites. -/
  commute_charge : ∀ X, Commute (ι X (Φ X)) (regionCharge isQuasiLocalAlgebra Q X)

end Published.QuantumLattice
