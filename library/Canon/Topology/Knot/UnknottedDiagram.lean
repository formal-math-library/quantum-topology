import Canon.Topology.Knot.Polynomial.SkeinRelations

/-!
# Unknotted diagrams

A plane diagram is unknotted when its link is ambient isotopic in `ℝ³` to the link of a diagram
that is a single loop without crossings.
-/

open Set

namespace Khovanov

/-- The diagram `D` is unknotted: an isotopy of `ℝ³`, a continuous family of homeomorphisms
starting at the identity, carries the link of `D` onto the link of a diagram `D'` that has one
component and no crossing, component by component and up to orientation-preserving
reparametrisation.

See more: hass-lagarias-pippenger-complexity p.8 -/
def PlaneDiagram.IsUnknotted (D : PlaneDiagram) : Prop :=
  ∃ D' : PlaneDiagram, D.IsotopicIn univ D' ∧ D'.IsTrivialKnot

end Khovanov
