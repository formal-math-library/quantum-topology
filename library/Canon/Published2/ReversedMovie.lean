import Canon.Knot.Movie
import Mathlib.Combinatorics.Quiver.Symmetric

/-!
# Movies read backwards

A movie that presents a link cobordism can be run backwards.  It then presents the cobordism turned
upside down: the diagrams come in the opposite order, a circle that was born now dies, and a circle
that died is born.

## Main definitions

* `Published2.ReversedMovie.step s`: the step `s` of a movie, read backwards.
* `Published2.ReversedMovie.movie m`: the movie `m`, read backwards.
-/

namespace Published2.ReversedMovie

open Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The step `s` of a movie **read backwards**, from its second diagram to its first.  A birth is
read as a death and a death as a birth, while an isotopy of the plane, a Reidemeister move and a
saddle are read as an isotopy, a Reidemeister move and a saddle; and a dart or a free loop of the
second diagram goes back to the darts and the free loops of the first that it came from.

See more: bar-natan-tangles-cobordisms p.30 -/
def step (s : MovieStep X Y) : MovieStep Y X :=
  (match s.kind with
    | .birth => .death
    | .death => .birth
    | kind => kind,
    fun d' d => s.dart d d', fun j' j => s.loop j j', fun j' d => s.dartLoop d j',
    fun d' j => s.loopDart j d')

/-- The movie `m` **read backwards**: its diagrams in the opposite order, with every step between
two of them read backwards.

See more: hayden-sundberg-khovanov-homology-exotic p.8 -/
def movie (m : Movie X Y) : Movie Y X :=
  @Quiver.Path.reverse _ movieQuiver (@Quiver.HasReverse.mk _ movieQuiver step) X Y m

end Published2.ReversedMovie
