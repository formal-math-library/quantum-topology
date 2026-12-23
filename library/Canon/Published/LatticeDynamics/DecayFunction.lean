/-
The decay function of a distance used in Lieb–Robinson bounds.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The decay function of Lieb–Robinson bounds

The strength of an interaction on a lattice, as a function of the distance, is compared with the
function `r ↦ e^{-a r} / (1 + r)^p`: exponential decay with rate `a`, corrected by a power that
makes the function summable over the lattice.

## Main definitions

* `Published.LatticeDynamics.decayFunction a p r`: the value `e^{-a r} / (1 + r)^p`.
-/

namespace Published.LatticeDynamics

/-- The decay function `F(r) = e^{-a r} / (1 + r)^p` of a distance `r ≥ 0`, with the rate `a ≥ 0` of
its exponential factor and the exponent `p` of its power. On the lattice `ℤ^ν` one takes `p = ν + 1`,
or any `p > ν`.

See more: bmns-automorphic-equivalence-within p.14
See more: bmns-automorphic-equivalence-within p.13
See more: ogata-h-3-g p.51 -/
noncomputable def decayFunction (a p r : ℝ) : ℝ :=
  Real.exp (-a * r) / (1 + r) ^ p

end Published.LatticeDynamics
