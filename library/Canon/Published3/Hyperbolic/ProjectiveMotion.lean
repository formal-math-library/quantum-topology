/-
The isometries of hyperbolic 3-space as projective transformations of the unit ball.
-/
import Canon.Published3.Hyperbolic.LorentzAction

/-!
# The isometries in the projective model

In the projective (or Klein) model the points of hyperbolic 3-space are the points of the open unit
ball of `ℝ³`, and the sphere at infinity is the unit sphere. The point `x` stands for the ray of the
vector `(1, x)` of Minkowski space. The isometries, which act on Minkowski space by linear maps, are
the projective transformations that preserve the ball.

## Main definition

* `Published3.KleinModel.projectiveMotion f`: the isometry `f` as a map of the unit ball.
-/

noncomputable section

open Matrix Published3.HyperboloidModel

namespace Published3.KleinModel

/-- The **projective transformation of an isometry** `f` of hyperbolic 3-space, which is the map `f`
in the projective model: the point `x` of the unit ball goes to the point `y` for which the Lorentz
transformation of `f` carries the ray of `(1, x)` to the ray of `(1, y)`. A matrix `g` of `SL(2, ℂ)`
moves the model by its isometry `Hyperbolic.moebius g`.

See more: thurston-gt3m-notes p.26
Convention: the points of the unit sphere are moved as points at infinity; the formula is used on all of `ℝ³`, where the value is `0` at the points outside the ball that the projective transformation sends to infinity. -/
def projectiveMotion (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ((lorentzAction f).1.1 *ᵥ Fin.cons 1 x) i.succ /
    ((lorentzAction f).1.1 *ᵥ Fin.cons 1 x) 0

end Published3.KleinModel
