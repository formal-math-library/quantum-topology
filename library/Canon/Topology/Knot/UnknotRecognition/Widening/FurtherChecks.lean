import Canon.Topology.Knot.UnknotRecognition

namespace Khovanov.UnknotRecognition.Lemmas

/-- A knot code that is not recognised as an unknot is knotted: it is realised by some diagram of
one component (the promise carried by the knot code), and no realiser of it is unknotted, so that
diagram is not.
Catalogue: qt-def-knottedness-problem. -/
theorem compl_unknotRecognition_subset_knottedness : unknotRecognitionᶜ ⊆ knottedness := by
  intro c hc
  obtain ⟨D, hD, hn⟩ := c.2
  show ∃ D : PlaneDiagram, c.1.Realizes D ∧ D.n = 1 ∧ ¬ D.IsUnknotted
  exact ⟨D, hD, hn, fun hU => hc (show c.1.IsUnknot from ⟨D, hD, hU⟩)⟩

end Khovanov.UnknotRecognition.Lemmas
