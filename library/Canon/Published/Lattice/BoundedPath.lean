/-
Time-dependent interactions of finite `F`-norm.
-/
import Canon.FurtherTheorems.AutomorphicEquivalence
import Canon.StandardForms.SpectralFlow
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Time-dependent interactions of finite `F`-norm

The terms of an interaction on a quantum lattice system that join two sites `x` and `y` have to
decay with the distance of the sites. The decay is compared with an `F`-function, by the norm
`StandardForms.SpectralFlow.interactionNorm`.

* `Published.Lattice.IsBoundedPath F Φ` says that the interaction `Φ`, which depends on a time in
  `[0, 1]`, is continuous with `F`-norms bounded uniformly in time.
-/

namespace Published.Lattice

open FurtherTheorems.AutomorphicEquivalence Quantum.Lattice Set StandardForms.SpectralFlow

variable {V : Type*} [MetricSpace V] [DecidableEq V] {d : V → ℕ}

/-- The time-dependent interaction `Φ` on `[0, 1]` is *continuous with bounded `F`-norm* for the
`F`-function `F`: at every time its terms are self-adjoint, every term is norm-continuous in time,
and one finite constant bounds the `F`-norms at all times.

See more: ogata-h-3-g p.48
Convention: times outside `[0, 1]` are not looked at. -/
structure IsBoundedPath (F : ℝ → ℝ) (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) : Prop where
  /-- The function `F` is an `F`-function on the sites. -/
  exists_isDecayFunction : ∃ C, IsDecayFunction V F C
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ t X)
  /-- Every term is norm-continuous in time. -/
  continuousOn : ∀ X, ContinuousOn (fun t => Φ t X) (Icc 0 1)
  /-- The `F`-norms are uniformly bounded. -/
  interactionNorm_lt_top : ⨆ t ∈ Icc (0 : ℝ) 1, interactionNorm F {t} Φ < ⊤

end Published.Lattice
