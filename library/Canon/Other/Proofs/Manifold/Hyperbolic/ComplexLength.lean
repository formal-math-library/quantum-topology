import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry

/-!
# Complex lengths of isometries of hyperbolic three-space

Cylindrical coordinates about a geodesic, isometries that translate along a geodesic and rotate
about it, and the complex lengths of a commuting pair of isometries, such as the holonomy of the
meridian and the longitude of a cusp torus.
-/

noncomputable section

namespace Canon

open scoped MatrixGroups

namespace UpperHalfSpace3

/-- Cylindrical coordinates about the geodesic from `0` to `∞`: the point at distance `r` from the
geodesic, at height `Re w` along it and at angle `Im w` around it. It is the point with horizontal
coordinate `exp w * tanh r` and height `exp (Re w) / cosh r`.


-/
def axisCoordinates (r : ℝ) (w : ℂ) : UpperHalfSpace3 where
  base := Complex.exp w * (Real.tanh r : ℂ)
  height := Real.exp w.re / Real.cosh r
  height_pos := div_pos (Real.exp_pos _) (Real.cosh_pos _)

end UpperHalfSpace3

open UpperHalfSpace3

/-- The isometry `f` has complex length `u` along the oriented geodesic `g (0, ∞)`: it translates
by `Re u` in the direction of the geodesic and rotates by the angle `Im u` around it.


-/
def HasComplexLengthAlong (g : SL(2, ℂ)) (f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (u : ℂ) : Prop :=
  ∀ (r : ℝ) (w : ℂ), f (g • axisCoordinates r w) = g • axisCoordinates r (w + u)

/-- The isometries `f` and `h` have complex lengths `u` and `v`: either they have them along one
oriented geodesic, or both fix one point at infinity as parabolic translations about it and the
lengths are zero.


-/
def HasComplexLengths (f h : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (u v : ℂ) : Prop :=
  (∃ g : SL(2, ℂ), HasComplexLengthAlong g f u ∧ HasComplexLengthAlong g h v) ∨
    (u = 0 ∧ v = 0 ∧ ∃ (g : SL(2, ℂ)) (a b : ℂ), ∀ p,
      f (g • p) = g • translationMatrix a • p ∧ h (g • p) = g • translationMatrix b • p)

end Canon

end
