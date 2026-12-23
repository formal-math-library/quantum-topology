/-
The unitary propagator of a time-dependent interaction in a finite volume.
-/
import Canon.Quantum.Lattice.Interaction
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Propagators in finite volumes

A time-dependent interaction has in every finite volume a time-dependent Hamiltonian, and the
Schrödinger equation of this Hamiltonian is solved by a family `U t s` of unitary operators, the
evolution from the time `s` to the time `t`.

* `Published.Lattice.IsVolumePropagator Φ Λ U` says that `U` is this family for the volume `Λ`.
-/

namespace Published.Lattice

open Quantum Quantum.Lattice Set

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The family `U` is the *propagator of the time-dependent interaction `Φ` in the finite volume
`Λ`*: for all times `s` and `t` in `[0, 1]` the operator `U t s` is unitary, `U s s = 1`, and
the derivative of `U t s` in `t` is `-i H t * U t s`, where `H t` is the Hamiltonian of `Φ t` in `Λ`.

See more: bmns-automorphic-equivalence-within p.17
See more: ogata-h-3-g p.48
Convention: the final time is the first argument; derivatives are those of the norm, one-sided at the ends of `[0, 1]`, and times outside `[0, 1]` are not looked at. -/
def IsVolumePropagator (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) (Λ : Finset V)
    (U : ℝ → ℝ → VolumeOp d Λ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1,
    SpectralFlow.IsPropagator (fun t => volumeHamiltonian (Φ t) Λ) s fun t => U t s

end Published.Lattice
