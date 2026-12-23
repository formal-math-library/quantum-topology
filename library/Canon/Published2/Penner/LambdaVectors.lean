/-
Vectors of the plane that realise the lambda lengths of an ideal triangulation.
-/
import Canon.FareySet.IdealTriangulation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lambda lengths and vectors

A complete hyperbolic metric on a punctured surface, with a horocycle at every puncture, lifts to
the hyperbolic plane with a horocycle at every cusp of the universal cover.  A horocycle is a vector
of the real plane up to sign, and the lambda length of an edge is the absolute value of the
determinant of the vectors at the two ends of a lift.

## Main definitions

* `Published2.Penner.IsLambdaVectors T y v`: the vectors `v` of the cusps realise the lambda lengths
  `y` along the triangulation `T`.
-/

namespace Published2.Penner

open FareySet FareySet.IdealTriangulation Matrix

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The vectors `v c` of the real plane, one for every cusp `c` of the universal cover, *realise the
lambda lengths* `y` along the ideal triangulation `T`: they give the horocycles at the cusps of a
decorated hyperbolic metric with the lambda length `y i` on the edge `i`.  Two conditions say this.
For every lift of the edge `i` the vectors of its two ends have a determinant of absolute value
`y i`.  The three vertices of every lifted face, in counterclockwise order, have the vectors of
three points that follow each other counterclockwise on the boundary of the hyperbolic plane.

See more: fock-goncharov-moduli-local-systems p.168 ; penner-cell-decomposition-compactification p.8
Convention: the vector `(a, b)` gives the horocycle `Published2.Penner.horocycle` at `a / b`, and lambda lengths are `exp (δ / 2)` for the signed distance `δ`, without Penner's factor `√2`; the group of the surface acts on the vectors through matrices of determinant `1` up to sign, which the vectors determine. -/
def IsLambdaVectors (T : IdealTriangulation G p cusp ι) (y : ι → ℝ) (v : C → Fin 2 → ℝ) : Prop :=
  (∀ (a b : C) (i : ι), T.label s(a, b) = some i → |det (of ![v a, v b])| = y i) ∧
    ∀ a b c : C, sbtw a b c → T.IsEdge s(a, b) → T.IsEdge s(b, c) → T.IsEdge s(c, a) →
      0 < det (of ![v a, v b]) * det (of ![v b, v c]) * det (of ![v c, v a])

end Published2.Penner
