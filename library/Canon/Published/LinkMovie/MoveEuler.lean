/-
The Euler characteristic of the elementary cobordism of a step of a movie of link diagrams.
-/
import Canon.Knot.Movie

/-!
# The Euler characteristic of an elementary step of a movie

A movie of link diagrams cuts the surface of a link cobordism into elementary cobordisms, one for
each step.  The elementary cobordism of an isotopy of the plane or of a Reidemeister move consists
of annuli; a birth and a death add a disc to such annuli, and a saddle adds a pair of pants.  So
the Euler characteristic of the surface is the number of the births and deaths minus the number of
the saddles.

## Main definitions

* `Published.LinkMovie.moveEuler k`: the Euler characteristic of the elementary cobordism of a
  step of the kind `k`.
-/

namespace Published.LinkMovie

/-- The **Euler characteristic of an elementary cobordism**, by the kind of the step of a movie
that it belongs to: `0` for an isotopy of the plane and for a Reidemeister move, whose surfaces are
annuli; `1` for the birth and for the death of a circle, a `0`-handle and a `2`-handle; and `-1`
for a saddle, a `1`-handle.  It is the degree of the map that the elementary cobordism induces on
Khovanov homology, and in the filtered sense on Lee homology; the sum over the steps of a movie is
the Euler number of its surface, births plus deaths minus saddles.

See more: rasmussen-slice-genus p.10 ; boden-chrisman-virtual-concordance-generalized p.8 -/
def moveEuler : Knot.MoveKind → ℤ
  | .isotopy => 0
  | .reidemeister => 0
  | .birth => 1
  | .death => 1
  | .saddle => -1

end Published.LinkMovie
