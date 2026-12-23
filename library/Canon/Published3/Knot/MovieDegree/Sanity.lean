/-
Tests for the degree of a movie.
-/
import Canon.Published3.Knot.MovieDegree
import Canon.BarNatan.MovieCode
import Canon.BarNatan.MovieTheta
import Canon.Khovanov.BirthDeath.Sanity
import Canon.Khovanov.Saddle.Sanity
import Canon.Lemmas.Links3.Knot.MovieEuler

/-!
# Tests for `Published3.movieDegree`

* A movie of one step has the degree of its kind, and degrees of consecutive movies add up.
* The sphere, a birth followed by a death, has the degree `2`, the torus, with two saddles in
  between, the degree `0`.
* Khovanov's chain maps of a birth, a death and a saddle shift the quantum degree by the degree of
  the movie that consists of that step.
* For the movies of tangle diagrams without ends it is the Euler characteristic that the library
  has for them.
* A further step adds the Euler characteristic of its elementary cobordism.
-/

namespace Published3.MovieDegreeSanity

open Diagram Knot KhovanovB

variable {V W X Y Z : Σ P : PD, P.Orientation}

/-- Value. A birth and a death have degree `1`, a saddle has degree `-1`, an isotopy of the plane
and a Reidemeister move have degree `0`. -/
theorem movieDegree_single (s : MovieStep X Y) :
    movieDegree ((Movie.nil X).snoc s) =
      if s.kind = .birth ∨ s.kind = .death then 1 else if s.kind = .saddle then -1 else 0 := by
  have key : ∀ k : MoveKind, 0 + KhovanovRozansky.stepEulerCharacteristic k =
      if k = .birth ∨ k = .death then 1 else if k = .saddle then -1 else 0 := by
    intro k
    cases k <;> rfl
  exact key s.kind

/-- Law. The degrees of consecutive movies add up, and the movie without steps has degree `0`. -/
theorem movieDegree_comp (m : Movie X Y) (m' : Movie Y Z) :
    movieDegree (@Quiver.Path.comp _ movieQuiver _ _ _ m m') = movieDegree m + movieDegree m' := by
  induction m' with
  | nil => exact (add_zero _).symm
  | cons m' s ih => exact (congrArg (· + _) ih).trans (add_assoc ..)

/-- Example. The movie of a sphere, a birth followed by a death, has degree `2`. -/
theorem movieDegree_sphere (b : MovieStep X Y) (d : MovieStep Y X) (hb : b.kind = .birth)
    (hd : d.kind = .death) : movieDegree (((Movie.nil X).snoc b).snoc d) = 2 := by
  change 0 + KhovanovRozansky.stepEulerCharacteristic b.kind +
    KhovanovRozansky.stepEulerCharacteristic d.kind = 2
  rw [hb, hd]
  rfl

/-- Example. The movie of a torus, a birth, a saddle that splits the circle, a saddle that joins
the two circles, and a death, has degree `0`. -/
theorem movieDegree_torus (b : MovieStep X Y) (s : MovieStep Y Z) (s' : MovieStep Z Y)
    (d : MovieStep Y X) (hb : b.kind = .birth) (hs : s.kind = .saddle) (hs' : s'.kind = .saddle)
    (hd : d.kind = .death) :
    movieDegree (((((Movie.nil X).snoc b).snoc s).snoc s').snoc d) = 0 := by
  change 0 + KhovanovRozansky.stepEulerCharacteristic b.kind +
    KhovanovRozansky.stepEulerCharacteristic s.kind +
    KhovanovRozansky.stepEulerCharacteristic s'.kind +
    KhovanovRozansky.stepEulerCharacteristic d.kind = 0
  rw [hb, hs, hs', hd]
  rfl

/-- Property. Khovanov's chain map of a birth shifts the degree by the degree of that movie. -/
theorem birthMap_mem_bracketPiece {R : Type*} [CommRing R] (D : PD) (o : D.Orientation)
    (o' : D.addLoop.Orientation) (s : MovieStep ⟨D, o⟩ ⟨D.addLoop, o'⟩) (hs : s.kind = .birth)
    {y : EnhancedState D → R} {i j : ℤ} (hy : y ∈ bracketPiece R D i j) :
    birthMap R D y ∈ bracketPiece R D.addLoop i (j + movieDegree ((Movie.nil _).snoc s)) := by
  rw [movieDegree_single, if_pos (Or.inl hs)]
  exact BirthDeathSanity.birthMap_mem_bracketPiece D hy

/-- Property. Khovanov's chain map of a death shifts the degree by the degree of that movie. -/
theorem deathMap_mem_bracketPiece {R : Type*} [CommRing R] (D : PD) (o : D.Orientation)
    (o' : D.addLoop.Orientation) (s : MovieStep ⟨D.addLoop, o'⟩ ⟨D, o⟩) (hs : s.kind = .death)
    {y : EnhancedState D.addLoop → R} {i j : ℤ} (hy : y ∈ bracketPiece R D.addLoop i j) :
    deathMap R D y ∈ bracketPiece R D i (j + movieDegree ((Movie.nil _).snoc s)) := by
  rw [movieDegree_single, if_pos (Or.inr hs)]
  exact BirthDeathSanity.deathMap_mem_bracketPiece D hy

/-- Property. Khovanov's chain map of a saddle, from the `0`-smoothing of a crossing to its
`1`-smoothing, shifts the degree by the degree of that movie. -/
theorem saddleMap_mem_bracketPiece {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (o : (D.resolve c false).Orientation) (o' : (D.resolve c true).Orientation)
    (s : MovieStep ⟨D.resolve c false, o⟩ ⟨D.resolve c true, o'⟩) (hs : s.kind = .saddle)
    {y : EnhancedState (D.resolve c false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D.resolve c false) i j) :
    saddleMap R D c y ∈
      bracketPiece R (D.resolve c true) i (j + movieDegree ((Movie.nil _).snoc s)) := by
  rw [movieDegree_single, if_neg (by simp [hs]), if_pos hs]
  exact SaddleSanity.saddleMap_mem_bracketPiece D c hy

/-- Property. For a movie of tangle diagrams without ends, the degree of the movie of link
diagrams that underlies it is the Euler characteristic that the library has for it. -/
theorem movieDegree_toKnot {X Y : BarNatan.OrientedTangleDiagram []} (m : BarNatan.Movie X Y) :
    movieDegree m.toKnot = m.eulerChar := by
  induction m with
  | nil => rfl
  | cons m σ ih =>
    refine congrArg₂ (· + ·) ih ?_
    cases σ with
    | act D σ => cases σ <;> rfl
    | relabel => rfl

/-- A further step adds the Euler characteristic of its elementary cobordism to the degree. -/
theorem movieDegree_snoc_eq (m : Movie X Y) (s : MovieStep Y Z) :
    movieDegree (m.snoc s) = movieDegree m + Published.LinkMovie.moveEuler s.kind :=
  movieDegree_snoc m s

end Published3.MovieDegreeSanity
