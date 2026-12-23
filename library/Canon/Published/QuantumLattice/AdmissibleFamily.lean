/-
Admissible families of interactions.
-/
import Canon.Quantum.Lattice.Interaction
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Admissible families of interactions

Ground states of two interactions are compared along a path that joins them. The theorems on the
spectral flow and on automorphic equivalence ask of such a path that its interactions have one
finite range, that their terms are continuously differentiable in the parameter, and that the terms
and their derivatives have one bound.

## Main definitions

* `Published.QuantumLattice.IsAdmissibleFamily R C Φ`: the interactions `Φ s`, for `s` in `[0, 1]`,
  form such a path, of range at most `R` and with bound `C`.
-/

open Quantum.Lattice Set

namespace Published.QuantumLattice

/-- The interactions `Φ s` with `s` in `[0, 1]` form an *admissible family* of range `R` with the
bound `C`: the terms are self-adjoint, those on sets of diameter greater than `R` vanish, every term
is continuously differentiable in `s` for the norm, and the terms and their derivatives have norm at
most `C`.

See more: standard notion (Bachmann–Michalakis–Nachtergaele–Sims 2012, Automorphic equivalence within gapped phases of quantum lattice systems, for interactions of finite range)
Convention: one range and one bound take the place of the norms `‖Φ‖_a` and `‖∂Φ‖_a`, then finite on a cubic lattice; the sites are the points of any metric space; the parameter runs over `[0, 1]`, derivatives are within it, values outside are not looked at; the spectral gap is a separate hypothesis. -/
structure IsAdmissibleFamily {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ}
    (R C : ℝ) (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) : Prop where
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)
  /-- The terms on sets of diameter greater than `R` vanish. -/
  eq_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset V, R < Metric.diam (X : Set V) → Φ s X = 0
  /-- Every term is continuously differentiable. -/
  contDiffOn : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)
  /-- The terms are bounded by `C`. -/
  norm_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ C
  /-- The derivatives are bounded by `C`. -/
  norm_derivWithin_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
    ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ C

end Published.QuantumLattice
