import Canon.Quantum.Lattice.QuasiLocal
import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

/-!
# Quasi-local observables

The terms of the Hamiltonian of a quantum lattice system are local: each of them acts on the sites
near a given one. More generally a term may act on all the sites if it nearly commutes with the
observables of far away sites, up to an error that decays faster than any power of the distance.
An element with this property is called quasi-local, or almost local.

## Main definition

* `Published.QuantumLattice.IsQuasiLocalAt`: the elements of a quasi-local algebra that are
  quasi-local at a site.
-/

open Asymptotics Filter Quantum.Lattice

namespace Published.QuantumLattice

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The element `h` of the quasi-local algebra of a quantum lattice system is quasi-local at the
site `j`: there is a function `u` that decays at infinity faster than any power, such that the
commutator of `h` with every observable `b` of norm at most one at a single site `k` has norm at
most `u |j - k|`, where `|j - k|` is the distance of the two sites. The element may act on all the
sites.

See more: kitaev-anyons p.60
See more: standard textbooks
Convention: the source has a spin one half at each site, with the three Pauli operators as the observables `b`; the sites may form any metric space with finite-dimensional local spaces; the element need not be self-adjoint, as the terms of a Hamiltonian are. -/
def IsQuasiLocalAt (_hι : IsQuasiLocalAlgebra d ι) (j : V) (h : A) : Prop :=
  ∃ u : ℝ → ℝ, SuperpolynomialDecay atTop id u ∧
    ∀ (k : V) (b : VolumeOp d {k}), ‖b‖ ≤ 1 → ‖h * ι {k} b - ι {k} b * h‖ ≤ u (dist j k)

end Published.QuantumLattice
