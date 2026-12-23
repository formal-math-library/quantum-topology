import Canon.Topology.Knot.Khovanov.Cobordism

open Set

namespace Khovanov

/-- Knot classes: isotopy classes of one-component diagrams.
This carrier stands parallel to `KnotType` (classes of oriented knots under isotopy); the tests of
`KnotType` relate the two.
See more: Rasmussen, Khovanov homology and the slice genus, §1, unnumbered, prose (statement of
Theorem 2). -/
def KnotClass : Type :=
  {K : Quot (fun D D' : PlaneDiagram => D.IsotopicIn univ D') // ∃ D : PlaneDiagram,
    Quot.mk _ D = K ∧ D.n = 1}

end Khovanov
