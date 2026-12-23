import Mathlib.Topology.UnitInterval

namespace Topology

/-- The unit interval `I`: the type of real numbers `t` with `0 ≤ t ≤ 1`, that is, the closed
interval `Set.Icc 0 1` of `ℝ` taken as a subtype. Its topology is the subspace topology of the
real line, which is what Mathlib's instance for subtypes gives. The underlying set is Mathlib's
`unitInterval`.
See more: standard textbooks -/
abbrev UnitInterval : Type :=
  Set.Icc (0 : ℝ) 1

end Topology
