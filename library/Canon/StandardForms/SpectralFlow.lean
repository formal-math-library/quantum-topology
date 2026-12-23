/-
The norm of an interaction relative to a decay function.
-/
import Canon.Quantum.Lattice.Interaction
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The norm of an interaction

A family of interactions decays like a function `F` of the distance when, for all sites `x` and
`y`, the largest norms along the family of the terms on the sets containing both add up to at most
a multiple of `F (dist x y)`.  The least multiple is the norm of the family for `F`.

## Main definitions

* `StandardForms.SpectralFlow.interactionNorm`: the norm `‖Φ‖_F` of a family on a parameter set.
-/

open Quantum.Lattice
open scoped ENNReal

namespace StandardForms.SpectralFlow

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ}

/-- The norm `‖Φ‖_F` of a family of interactions `Φ s` on a set `S` of parameters: the supremum
over pairs of sites `x`, `y` of the sum over the finite sets `X` containing both of the supremum
over `s` in `S` of `‖Φ s X‖`, divided by `F (dist x y)`.  For a single parameter it is the norm of
that interaction.

See more: bmns-automorphic-equivalence-within p.14
Convention: values are extended non-negative reals, `⊤` where not finite; the norm at a fixed parameter is the case of a one-point set; `F` is positive in use, and at a distance where it is not the quotient is `0` or `⊤` as the sum is zero or not. -/
noncomputable def interactionNorm {κ : Type*} (F : ℝ → ℝ) (S : Set κ)
    (Φ : κ → ∀ X : Finset V, VolumeOp d X) : ℝ≥0∞ :=
  ⨆ (x : V) (y : V),
    (∑' X : {X : Finset V // x ∈ X ∧ y ∈ X}, ⨆ s ∈ S, ‖Φ s X.1‖ₑ) / ENNReal.ofReal (F (dist x y))

end StandardForms.SpectralFlow
