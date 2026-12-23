import Canon.ChordDiagram.Circles
import Mathlib.Data.Fin.VecNotation

/-!
# The chord diagram with two crossing chords

Up to rotation there are two chord diagrams of order two on a circle: one with two parallel chords
and one with two crossing chords.

## Main definitions

* `Published2.CrossedChords.crossed`: the chord diagram with two crossing chords.
-/

namespace Published2.CrossedChords

open ChordDiagram

/-- The chord diagram of order two on a circle with two crossing chords: the ends of the chords `0`
and `1` alternate along the circle, `0 1 0 1`.

See more: cdm-vassiliev-book p.80 -/
def crossed : OnCircles 1 :=
  .mk ![[0, 1, 0, 1]] (by decide)

end Published2.CrossedChords
