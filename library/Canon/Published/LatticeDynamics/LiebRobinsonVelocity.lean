/-
The velocity in a Lieb–Robinson bound for the dynamics of a quantum lattice system.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Lieb–Robinson velocities

In a quantum lattice system with short-range interactions an observable spreads with a bounded speed
when it evolves: its commutators with the observables outside a cone in space and time are
exponentially small. The opening of the cone is a Lieb–Robinson velocity.

* `Published.LatticeDynamics.IsLiebRobinsonVelocity 𝔄 τ C a v`: the Lieb–Robinson bound with the
  velocity `v`, the rate of decay `a` and the constants `C`.
-/

namespace Published.LatticeDynamics

variable {V A : Type*} [PseudoMetricSpace V] [CStarAlgebra A]

/-- The number `v` is a *Lieb–Robinson velocity* of the time evolution `τ`, for observables that are
localised in finite sets of sites: the subalgebra `𝔄 X` has those of the set `X`. This is the
Lieb–Robinson bound
`‖[τ t b, c]‖ ≤ C ‖b‖ ‖c‖ exp (-a (r - v |t|))`
for all observables `b` of `X` and `c` of `Y`, where `r` is the distance of `X` and `Y`. The
commutator is small as long as `v |t|` is less than this distance.

See more: bmns-automorphic-equivalence-within p.11
Convention: the factor `C` may depend on the numbers of sites of `X` and `Y`, as in `C = min |X| |Y|`, and on nothing else; with `C ≥ 0` every larger number is a velocity too. -/
structure IsLiebRobinsonVelocity (𝔄 : Finset V → StarSubalgebra ℂ A) (τ : ℝ → A → A)
    (C : ℕ → ℕ → ℝ) (a v : ℝ) : Prop where
  /-- The commutators decay with the distance. -/
  rate_pos : 0 < a
  /-- A velocity is not negative. -/
  nonneg : 0 ≤ v
  /-- The Lieb–Robinson bound, for every lower bound `r` of the distances between the sites. -/
  norm_lie_le {X Y : Finset V} {r : ℝ} (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) {b c : A}
    (hb : b ∈ 𝔄 X) (hc : c ∈ 𝔄 Y) (t : ℝ) :
    ‖⁅τ t b, c⁆‖ ≤ C X.card Y.card * (‖b‖ * ‖c‖) * Real.exp (-a * (r - v * |t|))

end Published.LatticeDynamics
