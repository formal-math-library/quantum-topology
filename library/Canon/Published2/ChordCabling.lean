/-
Connected cabling of chord diagrams on circles.
-/
import Canon.Lemmas.Links2.ChordCover

/-!
# Connected cabling of chord diagrams

The `p`-sheeted connected covering of a circle is a circle that runs `p` times around the given one.
Lifting the ends of the chords of a chord diagram to it in all possible ways, and adding up the
diagrams obtained, gives the connected cabling operation `ψ^p`, the effect on chord diagrams of
replacing a knot by a knot that winds `p` times along it.

## Main definitions

* `Published2.ChordCabling.connectedCabling R i p`: the operation `ψ^p` along the `i`-th circle, on
  the space of chord diagrams modulo the four-term relations.
-/

noncomputable section

namespace Published2.ChordCabling

open ChordDiagram

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The *connected cabling* operation `ψ^p` along the `i`-th circle, on the space of chord diagrams
on `k` circles modulo the four-term relations.  It is the linear map that sends the class of a chord
diagram `D` to the sum of the classes of the diagrams obtained from `D` by replacing the `i`-th
circle by its `p`-sheeted connected covering and lifting the ends of the chords to it, over all
possible ways of lifting them.

On a Gauss code a lift gives every letter of the `i`-th word one of the `p` sheets, and the word
read on one trip around the covering lists first the letters on the sheet `0`, then those on the
sheet `1`, and so on.

See more: cdm-vassiliev-book p.265
See more: cdm-vassiliev-book p.267
Convention: the covering circle is oriented like the given one; the value at `p = 0`, where a diagram with a chord end on the circle has no lift and goes to `0` and any other diagram stays as it is, is a default outside the source. -/
def connectedCabling (i : Fin k) (p : ℕ) : Space R k →ₗ[R] Space R k :=
  (fourTerm R k).liftQ
    (Finsupp.linearCombination R fun D : OnCircles k => D.lift fun w =>
      ∑ s : Fin (w i).length → Fin p,
        Space.ofWords R (Function.update w i (coverWord (w i) s)))
    (fourTerm_le_ker_coverSum R i p)

end Published2.ChordCabling

end
