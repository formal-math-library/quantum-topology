import Canon.Topology.Knot.Isotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

open Set

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ParametrizedKnot

/-- The complement `ℝ³ ∖ K` of the image `K` of a parametrized knot `k`: the set of the points of
`ℝ³` through which `k` does not pass. As a type it carries the subspace topology. -/
def complement (k : ParametrizedKnot) : Set ℝ³ := (range k)ᶜ

/-- The knot group `π(K) = π₁(ℝ³ ∖ K, x)` of a parametrized knot `k` with image `K`, at a base
point `x` of the complement: the fundamental group of the subspace `ℝ³ ∖ K` of `ℝ³` at `x`, with
Mathlib's group structure on homotopy classes of loops.

See more: cdm-vassiliev-book p.42
See more: gukov-a-polynomial p.13
Convention: the base point is an argument, where the source writes `π₁(ℝ³ ∖ K)` without one; a
path in the complement from one base point to another gives an isomorphism of the two groups. The
knot is given by a parametrization and enters only through its image. The ambient space is `ℝ³`,
as in the first source. -/
abbrev knotGroup (k : ParametrizedKnot) (x : k.complement) : Type := FundamentalGroup k.complement x

end ParametrizedKnot
