import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# The infinitesimal twist along a family of geodesics

A Fenchel–Nielsen twist cuts a hyperbolic surface along a closed geodesic and glues the sides again
after a translation.  In the upper half-plane the lifts of the geodesic are the axes of hyperbolic
matrices, and the regions between them are moved against each other by translations along these
axes. The derivative of this movement is an element of the Lie algebra of `SL(2, ℝ)` for any two
points, the sum of the infinitesimal translations along the axes between them.

## Main definitions

* `Published2.Earthquake.generator A`: the infinitesimal translation along the axis of `A`.
* `Published2.Earthquake.twistCocycle A z w`: the infinitesimal twist between two points.
-/

open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Published2.Earthquake

/-- The *generator* of the translations along the axis of the hyperbolic matrix `A`: the element `X`
of the Lie algebra of `SL(2, ℝ)` for which `exp (t X)` translates the points of the axis by the
distance `t`, in the direction of `A` if the trace of `A` is positive.

Original citation: Wolpert, The Fenchel–Nielsen deformation.
See more: Bonsante and Schlenker, Fixed points of compositions of earthquakes, arXiv:0812.3471, Appendix
B (after Wolpert, 1982) -/
def generator (A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * √(A : Matrix (Fin 2) (Fin 2) ℝ).discr)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) ℝ) - (A⁻¹ : SL(2, ℝ)))

/-- The *infinitesimal twist cocycle* of a family of geodesics of the upper half-plane, the axes of
the hyperbolic matrices `A i`: for two points `z` and `w` the sum of the generators of the axes that
separate them, each taken with the direction in which an observer at `z` sees the points beyond the
axis move to the left.

The number `side i z` is `1` for the points on the left of the direction of the generator of `A i`,
it is `-1` on the right and `0` on the axis.

Original citation: Kerckhoff, The Nielsen realization problem; Wolpert, The Fenchel–Nielsen deformation.
See more: Bonsante, Schlenker, Fixed points of compositions of earthquakes, arXiv:0812.3471, Appendix B
(after Kerckhoff, 1983; Wolpert, 1982)
Convention: the twist is to the left, as in an earthquake to the left; an axis through one of the points counts half; only finitely many axes may separate two points. -/
def twistCocycle {ι : Type*} (A : ι → SL(2, ℝ)) (z w : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let side (i : ι) (z : ℍ) : ℝ :=
    SignType.sign (A i 1 0 * Complex.normSq z + (A i 1 1 - A i 0 0) * z.re - A i 0 1)
  ∑ᶠ i, ((side i z - side i w) / 2) • generator (A i)

end Published2.Earthquake
