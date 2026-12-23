/-
Tests for the Euler characteristic of the elementary steps of a movie.
-/
import Canon.Published.LinkMovie.MoveEuler
import Canon.BarNatan.MovieTheta
import Canon.BarNatan.MovieCode
import Canon.BarNatan.CobordismDegree.Sanity

/-!
# Tests for `Published.LinkMovie.moveEuler`

* The sum over a list of steps is births plus deaths minus saddles; a sphere has `2`, a torus `0`
  and a closed surface of genus `g` has `2 - 2 * g`.
* The values are the Euler characteristics of an annulus, a disc and a pair of pants, and the
  degrees of the disc and of the saddle as cobordisms between smoothings.
* They agree with the Euler characteristic of the movies of oriented link diagrams, by which the
  second degree of Khovanov homology is raised.
-/

namespace Published.LinkMovie

namespace MoveEulerSanity

open Knot (MoveKind)

open BarNatan BarNatan.CobordismSanity

/-- Property. Over a list of steps the Euler characteristics add up to the number of births plus
the number of deaths minus the number of saddles. -/
theorem sum_moveEuler (l : List MoveKind) :
    (l.map moveEuler).sum = l.count .birth + l.count .death - l.count .saddle := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases k <;> simp [moveEuler] <;> ring

/-- Example. The steps of a closed surface of genus `g`: a birth, `g` times a saddle that splits a
circle and one that merges the two parts, and a death; the sum is `2 - 2 * g`. -/
theorem sum_moveEuler_genus (g : ℕ) :
    ((MoveKind.birth :: (List.replicate (g + g) MoveKind.saddle ++ [.death])).map moveEuler).sum =
      2 - 2 * g := by
  have h (k : MoveKind) (hk : (MoveKind.saddle == k) = false) :
      (List.replicate (g + g) MoveKind.saddle).count k = 0 := by
    rw [List.count_replicate, hk]
    rfl
  rw [sum_moveEuler]
  simp [h .birth rfl, h .death rfl]
  ring

/-- Example. A sphere, made of a birth and a death, has Euler characteristic `2`, and a torus,
with two saddles in between, has `0`. -/
theorem moveEuler_sphere_torus : moveEuler .birth + moveEuler .death = 2 ∧
    moveEuler .birth + moveEuler .saddle + moveEuler .saddle + moveEuler .death = 0 := by
  decide

/-- Property. The steps without a handle are exactly those of Euler characteristic `0`. -/
theorem moveEuler_eq_zero_iff (k : MoveKind) :
    moveEuler k = 0 ↔ k = .isotopy ∨ k = .reidemeister := by
  cases k <;> decide

/-- Comparison. The values are the Euler characteristics of the surfaces that the steps add: an
annulus for an isotopy and a Reidemeister move, a disc for a birth and a death, and a pair of
pants, which joins two circles to one or one to two, for a saddle. -/
theorem moveEuler_eq_eulerChar :
    moveEuler .isotopy = (whole (loops 1) (loops 1)).eulerChar ∧
    moveEuler .reidemeister = (whole (loops 1) (loops 1)).eulerChar ∧
    moveEuler .birth = (whole (loops 0) (loops 1)).eulerChar ∧
    moveEuler .death = (whole (loops 1) (loops 0)).eulerChar ∧
    moveEuler .saddle = (whole (loops 2) (loops 1)).eulerChar ∧
    moveEuler .saddle = (whole (loops 1) (loops 2)).eulerChar := by
  decide

/-- Comparison. The value at a saddle is the degree of the saddle as a cobordism between the two
smoothings of a crossing: the Euler characteristic `1` of a square less half the number `4` of its
corners. -/
theorem moveEuler_saddle_eq_deg : moveEuler .saddle = saddle.deg := by
  decide

/-- Comparison. The Euler characteristic of an elementary string interaction between oriented
tangle diagrams is the value at its kind. -/
theorem eulerChar_localStep {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') : σ.eulerChar = moveEuler σ.kind := by
  cases σ <;> rfl

/-- Comparison. One more step changes the Euler characteristic of a movie of oriented link diagrams
by the value at its kind. -/
theorem eulerChar_snoc {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (σ : MovieStep Y Z) :
    (m.snoc σ).eulerChar = m.eulerChar + moveEuler σ.toKnot.kind := by
  cases σ with
  | act D σ T J ν hJ J' ν' hJ' => exact congrArg (m.eulerChar + ·) (eulerChar_localStep σ)
  | relabel e r π h => rfl

end MoveEulerSanity

end Published.LinkMovie
