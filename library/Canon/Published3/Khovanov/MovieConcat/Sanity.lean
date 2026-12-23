/-
Tests for the concatenation of movies.
-/
import Canon.BarNatan.MovieMap
import Canon.Published3.Khovanov.MovieConcat

/-!
# Tests for the concatenation of movies

The steps of the second movie come after those of the first one, and the Khovanov bracket sends the
concatenation of two movies to the composite of their chain maps.
-/

namespace Published3

namespace MovieConcatSanity

open BarNatan CategoryTheory

variable {X Y Z W : OrientedTangleDiagram []}

/-- Value. Followed by a movie of one step, a movie has this step as its last one. -/
theorem concat_step (m : BarNatan.Movie X Y) (σ : MovieStep Y Z) :
    Movie.concat m ((Movie.nil Y).snoc σ) = m.snoc σ :=
  rfl

/-- Value. The number of steps of a concatenation is the sum of the numbers of steps. -/
theorem length_concat (m : BarNatan.Movie X Y) (m' : BarNatan.Movie Y Z) :
    @Quiver.Path.length _ movieQuiver _ _ (Movie.concat m m') =
      @Quiver.Path.length _ movieQuiver _ _ m + @Quiver.Path.length _ movieQuiver _ _ m' :=
  @Quiver.Path.length_comp _ movieQuiver _ _ m _ m'

/-- Value. The movie without steps, before or after a movie, changes nothing. -/
theorem concat_nil (m : BarNatan.Movie X Y) :
    Movie.concat m (Movie.nil Y) = m ∧ Movie.concat (Movie.nil X) m = m :=
  ⟨rfl, @Quiver.Path.nil_comp _ movieQuiver _ _ m⟩

/-- Property. Concatenation is associative, so that the movies are the morphisms of a category. -/
theorem concat_assoc (m : BarNatan.Movie X Y) (m' : BarNatan.Movie Y Z) (m'' : BarNatan.Movie Z W) :
    Movie.concat (Movie.concat m m') m'' = Movie.concat m (Movie.concat m' m'') :=
  @Quiver.Path.comp_assoc _ movieQuiver _ _ _ _ m m' m''

/-- Property. The Khovanov bracket sends the concatenation of two movies to the composite of their
chain maps. -/
theorem map_concat
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (m : BarNatan.Movie X Y) (m' : BarNatan.Movie Y Z) :
    BarNatan.Movie.map so (Movie.concat m m') =
      BarNatan.Movie.map so m ≫ BarNatan.Movie.map so m' := by
  induction m' with
  | nil => exact (Category.comp_id _).symm
  | cons m' σ ih => exact (congrArg (· ≫ σ.map (so _) (so _)) ih).trans (Category.assoc _ _ _)

end MovieConcatSanity

end Published3
