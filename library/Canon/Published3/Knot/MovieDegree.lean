/-
The degree of a movie of link diagrams.
-/
import Canon.KhovanovRozansky.CobordismMap

/-!
# The degree of a movie

A movie of link diagrams presents a link cobordism, and the map that it induces on Khovanov
homology shifts the quantum degree by the Euler characteristic of that surface.  The surface is
built up by the elementary cobordisms of the steps of the movie: the birth and the death of a
circle attach a disc, a saddle attaches a band, and in the isotopies of the plane and the
Reidemeister moves the surface is a product.

## Main definitions

* `Published3.movieDegree m`: the degree of the movie `m`.
-/

namespace Published3

open Diagram

/-- The **degree of a movie** of link diagrams, the Euler characteristic of the link cobordism that
the movie presents: the number of births and deaths of circles among its steps, minus the number of
saddles.  It is the quantum degree of the map that the movie induces between the Khovanov complexes
of its two ends.  So a movie of one step has the degree `1` if the step is a birth or a death, `-1`
if it is a saddle, and `0` if it is an isotopy of the plane or a Reidemeister move.

See more: hayden-sundberg-khovanov-homology-exotic p.8
See more: standard textbooks
Convention: the value is read off the kinds of the steps, so it is defined for every chain of steps, one that presents no surface included. -/
def movieDegree {X : Σ P : PD, P.Orientation} :
    ∀ {Z : Σ P : PD, P.Orientation}, Knot.Movie X Z → ℤ
  | _, @Quiver.Path.nil _ Knot.movieQuiver _ => 0
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s =>
    movieDegree m + KhovanovRozansky.stepEulerCharacteristic s.kind

end Published3
