/-
Lattice systems with an on-site charge, after A. Kapustin and L. Fidkowski.
-/
import Canon.Quantum.Lattice.Interaction
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Lattice systems with an on-site charge

The Hall conductance is defined for a quantum lattice system of finite range whose terms conserve
an on-site charge with integer values. The system consists of the terms `Φ(Γ)` of its Hamiltonian,
one for every finite set `Γ` of sites, and of the charges of the sites.

## Main definitions

* `Published.QuantumLattice.volumeCharge`: the charge of a finite set of sites.
* `Published.QuantumLattice.ChargedSystem`: lattice systems with an on-site charge.
-/

open Quantum.Lattice

namespace Published.QuantumLattice

variable {V : Type*} [DecidableEq V]

/-- The charge `Q(Γ)` of a finite set `Γ` of sites, an operator of this volume: the sum of the
charges `Q j` of its sites `j`.

See more: kapustin-fidkowski-local-commuting-projector p.3 -/
noncomputable def volumeCharge {d : V → ℕ} (Q : ∀ j : V, VolumeOp d {j}) (Γ : Finset V) :
    VolumeOp d Γ :=
  ∑ j : Γ, includeOp (Finset.singleton_subset_iff.2 j.2) (Q j)

/-- A quantum lattice system with an on-site `U(1)` symmetry on the sites `V`, with the space
`ℂ ^ d j` at the site `j`: self-adjoint terms `Φ(Γ)` of finite range and bounded norm, and
self-adjoint charges of the sites with integer eigenvalues, such that every term conserves the
charge of its sites.

See more: kapustin-fidkowski-local-commuting-projector p.2
See more: kapustin-fidkowski-local-commuting-projector p.3
Convention: the sites form any metric space, finite or not, the source's being a finite subset of a torus; the uniform bound of the terms, which the source adds and which is automatic for finitely many sites, is part of the notion; no grading. -/
structure ChargedSystem [PseudoMetricSpace V] (d : V → ℕ) where
  /-- The terms of the Hamiltonian. -/
  interaction : ∀ Γ : Finset V, VolumeOp d Γ
  isSelfAdjoint_interaction : ∀ Γ, IsSelfAdjoint (interaction Γ)
  /-- The range. -/
  range : ℝ
  /-- Only sets of diameter less than the range have terms. -/
  interaction_eq_zero : ∀ Γ : Finset V, range ≤ Metric.diam (Γ : Set V) → interaction Γ = 0
  /-- The terms are uniformly bounded. -/
  bounded : ∃ C : ℝ, ∀ Γ, ‖interaction Γ‖ ≤ C
  /-- The charges of the sites. -/
  charge : ∀ j : V, VolumeOp d {j}
  isSelfAdjoint_charge : ∀ j, IsSelfAdjoint (charge j)
  /-- The eigenvalues of the charges are integers. -/
  spectrum_charge : ∀ j, ∀ z ∈ spectrum ℂ (charge j), ∃ n : ℤ, z = n
  /-- Every term conserves the charge of its sites. -/
  commute : ∀ Γ, Commute (interaction Γ) (volumeCharge charge Γ)

end Published.QuantumLattice
