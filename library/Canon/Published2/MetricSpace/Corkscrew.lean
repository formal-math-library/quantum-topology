import Mathlib.Topology.MetricSpace.Basic

/-!
# The corkscrew condition

A domain satisfies the interior corkscrew condition if near each boundary point, at each small
scale, it contains a ball of comparable size.

## Main definitions

* `Published2.MetricSpace.IsCorkscrew Ω S c R`: every ball of radius at most `R` centred in `S`
  contains a ball in `Ω` whose radius is smaller by the factor `c`.
-/

open Metric

namespace Published2.MetricSpace

variable {X : Type*} [MetricSpace X]

/-- The set `Ω` satisfies the **interior corkscrew condition** at the points of `S`, with the
constant `c > 0` and up to the scale `R > 0`: for every point `x` of `S` and every radius `r` with
`0 < r ≤ R`, the ball of radius `r` about `x` contains a ball of radius `c * r` which lies in `Ω`.

See more: standard textbooks
Convention: Jerison and Kenig take for `S` the boundary of a domain `Ω`; here `S` may be any set -/
def IsCorkscrew (Ω S : Set X) (c R : ℝ) : Prop :=
  0 < c ∧ 0 < R ∧ ∀ x ∈ S, ∀ r, 0 < r → r ≤ R → ∃ y, ball y (c * r) ⊆ ball x r ∩ Ω

end Published2.MetricSpace
