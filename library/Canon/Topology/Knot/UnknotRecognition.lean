import Canon.Topology.Knot.Polynomial.Jones.Complexity
import Canon.Topology.Knot.Polynomial.Homfly
import Canon.Topology.Knot.UnknottedDiagram

/-!
# The unknotting problems

The decision problems of recognising the unknotted diagrams among the link diagrams or the knot
diagrams, given by their planar diagram codes, are sets of codes.
-/

open Set

noncomputable section

namespace Khovanov

/-- The planar diagram code `c` is the code of some unknotted diagram. -/
def PDCode.IsUnknot (c : PDCode) : Prop :=
  ∃ D : PlaneDiagram, c.Realizes D ∧ D.IsUnknotted

/-- The planar diagram codes of link diagrams. -/
abbrev LinkCode : Type := {c : PDCode // ∃ D : PlaneDiagram, c.Realizes D}

/-- The planar diagram codes of knot diagrams, the diagrams with one component. -/
abbrev KnotCode : Type := {c : PDCode // ∃ D : PlaneDiagram, c.Realizes D ∧ D.n = 1}

/-- The unknotting problem: the codes of link diagrams that are codes of an unknotted diagram. -/
def unknottingProblem : Set LinkCode :=
  {c | c.1.IsUnknot}

/-- Unknot recognition: the codes of knot diagrams that are codes of an unknotted diagram. -/
def unknotRecognition : Set KnotCode :=
  {c | c.1.IsUnknot}

/-- Knottedness: the codes of knot diagrams that are codes of a knot diagram which is not
unknotted. -/
def knottedness : Set KnotCode :=
  {c | ∃ D : PlaneDiagram, c.1.Realizes D ∧ D.n = 1 ∧ ¬ D.IsUnknotted}

end Khovanov
