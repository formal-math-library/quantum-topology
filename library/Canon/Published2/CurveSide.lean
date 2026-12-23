/-
The left side of a curve in an oriented surface.
-/
import Canon.Manifold.Orientation

/-!
# The left side of a curve

A parametrised curve in an oriented surface has a left and a right side at every point where its
velocity does not vanish.  The left side is also called the positive side.  Dehn twists are
described by it: a curve that meets a twisting curve turns to the left, or to the right.

## Main definitions

* `Published2.CurveSide.PointsLeft o γ t v`: the tangent vector `v` at the point `γ t` points to the
  left side of the curve `γ`.
-/

open scoped Manifold
open Module

namespace Published2.CurveSide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- Let `γ` be a parametrised curve in a surface `S` with orientation `o`.  The tangent vector `v`
of the surface at the point `γ t` **points to the left side**, or positive side, of the curve: the
velocity `γ'(t)` followed by `v` is a positively oriented basis of the tangent plane at `γ t`.  So
`v` is obtained from the direction of the curve by a turn through an angle between `0` and `π`,
counterclockwise for the orientation.

A closed curve `c : Circle → S` is the curve `t ↦ c (exp (i t))`.

See more: standard textbooks
Convention: the left, or positive, side is the one to which `v` points when the velocity followed by `v` is a positive basis; no vector points to the left where the velocity vanishes or where the dimension is not two. -/
def PointsLeft (o : Manifold.Orientation I S) (γ : ℝ → S) (t : ℝ) (v : TangentSpace I (γ t)) :
    Prop :=
  ∃ (h : 2 = finrank ℝ E) (b : Basis (Fin 2) ℝ (TangentSpace I (γ t))),
    (b.reindex (finCongr h)).orientation = o.toFun (γ t) ∧
      b 0 = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∧ b 1 = v

end Published2.CurveSide
