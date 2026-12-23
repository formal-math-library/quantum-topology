/-
Time-dependent interactions whose terms are bounded uniformly in time.
-/
import Canon.Published.Lattice.BoundedPath

/-!
# Time-dependent interactions bounded uniformly in time

If an interaction on a quantum lattice system depends on time, its terms may reach their largest
norms at different times. So these largest norms can have an infinite sum, even if the `F`-norms
have a common bound. Here the `F`-norm of a time-dependent interaction is taken with the largest
norms of the terms.

* `Published.Lattice.IsUniformlyBoundedPath F Φ` says that the interaction `Φ`, which depends on a
  time in `[0, 1]`, is continuous and that this `F`-norm is finite.
-/

namespace Published.Lattice

open Quantum.Lattice Set StandardForms.SpectralFlow

variable {V : Type*} [MetricSpace V] [DecidableEq V] {d : V → ℕ}

/-- The time-dependent interaction `Φ` on `[0, 1]` is *continuous and bounded uniformly in time* for
the `F`-function `F`: it is continuous with bounded `F`-norms, and the suprema over all times of the
norms of its terms still have a finite `F`-norm.

See more: ogata-h-3-g p.48
Convention: times outside `[0, 1]` are not looked at. -/
structure IsUniformlyBoundedPath (F : ℝ → ℝ) (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) : Prop
    extends IsBoundedPath F Φ where
  /-- The suprema of the norms of the terms have a finite `F`-norm. -/
  interactionNorm_Icc_lt_top : interactionNorm F (Icc 0 1) Φ < ⊤

end Published.Lattice
