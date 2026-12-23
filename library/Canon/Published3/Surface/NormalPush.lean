/-
Unit normal fields of surfaces, and the push of a surface along a normal field.
-/
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The push of a surface along a unit normal field

A two-sided surface `F` of Euclidean space has a field `ν` of unit normal vectors, which spans its
normal bundle.  The exponential map of the normal bundle pushes the point `b` of the surface along
the normal line, to `b + t ν(b)`.  For small `t` this is a bicollar of the surface.

## Main definitions

* `Published3.UnitNormalField F`: the unit normal fields of `F`.
* `Published3.normalPush ν`: the push `(b, t) ↦ b + t ν(b)` along the field `ν`.

A bicollar of varying width `w`, as the inside of a Seifert surface needs near the boundary curve,
is `(b, s) ↦ normalPush ν (b, s * w b)`.
-/

namespace Published3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Set V}

/-- A **unit normal field** of the subset `F` of a Euclidean space `V`, in the sources a surface of
three-space: a continuous map from `F` to `V` whose value at each point `b` is a vector of length
one that is orthogonal to all vectors tangent to `F` at `b`.

See more: standard textbooks
Convention: a vector is tangent to the subset at a point when it is a limit of multiples of differences of points of the subset that tend to the point; at an edge of a surface these vectors span the tangent plane. -/
structure UnitNormalField (F : Set V) where
  /-- The normal vector at a point of the surface. -/
  toFun : F → V
  /-- The normal vector depends continuously on the point. -/
  continuous_toFun : Continuous toFun
  /-- The normal vectors have length one. -/
  norm_eq_one : ∀ b, ‖toFun b‖ = 1
  /-- The normal vectors are orthogonal to the surface. -/
  inner_eq_zero : ∀ b : F, ∀ v ∈ tangentConeAt ℝ F (b : V), inner ℝ (toFun b) v = 0

/-- The **normal push** of the surface `F` along its unit normal field `ν`: the map `F × ℝ → V`,
`(b, t) ↦ b + t ν(b)`, that pushes the point `b` by the distance `|t|` along the normal line, to the
positive side for `t > 0` and to the negative side for `t < 0`.  For small `t > 0` the map
`b ↦ b + t ν(b)` is the positive pushoff of the surface.

See more: livingston-survey-knot-concordance p.4
See more: cot-knot-concordance-whitney p.62
See more: schwede-global-homotopy-theory p.323
Convention: this is the exponential map `(b, v) ↦ b + v` of the normal bundle of a two-sided surface, whose normal vectors at `b` are the multiples `t ν(b)`. -/
def normalPush (ν : UnitNormalField F) (q : F × ℝ) : V :=
  q.1 + q.2 • ν.toFun q.1

end Published3
