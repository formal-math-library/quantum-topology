import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open

/-!
# Mirror images of linear chord diagrams
-/

namespace Published2.LinearChord

/-- The mirror image of a linear chord diagram: the same chords over the line with its orientation
reversed, so that the last endpoint comes first. In a picture with the line drawn horizontally this
is the reflection that exchanges left and right.

See more: standard textbooks
See more: cdm-vassiliev-book p.139 -/
def mirror (D : LinearChordDiagram) : LinearChordDiagram := D.reverse

end Published2.LinearChord
