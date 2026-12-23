import Canon.ChordDiagram.ExpTheta

/-!
# The chord diagram with one chord

## Main definitions

* `Published2.SingleChord.theta`: the chord diagram `Θ` on a circle that has exactly one chord.
-/

namespace Published2.SingleChord

open ChordDiagram

/-- The chord diagram `Θ`: an oriented circle with exactly one chord.

See more: cdm-vassiliev-book p.109 -/
def theta : OnCircles 1 :=
  ChordDiagram.theta

end Published2.SingleChord
