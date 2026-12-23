/-
The concatenation of movies of oriented link diagrams.
-/
import Canon.BarNatan.Movie

/-!
# Concatenation of movies

A movie presents a cobordism between links in `ℝ³ × [0, 1]`.  Two movies of which the second begins
with the last diagram of the first are shown one after the other; this is the composition of the
cobordisms that they present.

## Main definitions

* `Published3.Movie.concat m m'`: the movie `m` followed by the movie `m'`.
-/

namespace Published3

open BarNatan

variable {X Y Z : OrientedTangleDiagram []}

/-- The **concatenation** of the movie `m` from `X` to `Y` and the movie `m'` from `Y` to `Z` of
oriented link diagrams: the movie from `X` to `Z` with the steps of `m`, in their order, and after
them the steps of `m'`, in their order.

See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.31
Convention: movies of links are meant, tangle diagrams without ends; the last diagram of `m` and the first one of `m'` are equal as records of diagrams. -/
def Movie.concat (m : BarNatan.Movie X Y) (m' : BarNatan.Movie Y Z) : BarNatan.Movie X Z :=
  @Quiver.Path.comp _ movieQuiver _ _ _ m m'

end Published3
