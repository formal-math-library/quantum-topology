/-
The blackboard framing of a curve in a thickened surface.
-/
import Canon.Manifold.CurveFraming

/-!
# The blackboard framing

A link or a tangle in a thickened surface `S × ℝ` is drawn by its projection to `S`, seen from
above.  Where the projection is an immersion, the tangle has a preferred framing, the blackboard
framing: at every point the framing vector is parallel to the factor `ℝ` and points upwards, towards
the eye.  The framed tangle is then recovered from its diagram, and no turns of the framing have to
be recorded.

## Main definitions

* `Published5.IsUpward`: a tangent vector of `S × ℝ` is vertical and points upwards.
* `Published5.IsBlackboardFraming I K v`: the field `v` along `K` is the blackboard framing of `K`.
-/

open scoped Manifold

namespace Published5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The tangent vector `w` of the thickened surface `S × ℝ` at the point `p` is *vertical and points
upwards*: its component along `S` is zero and its component along `ℝ` is positive. -/
def IsUpward {p : S × ℝ} (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) : Prop :=
  (w : E × ℝ).1 = 0 ∧ 0 < (w : E × ℝ).2

variable (I) [IsManifold I 1 S]

/-- The field `v` of tangent vectors along the curve, link or tangle `K` in the thickened surface
`S × ℝ` is the **blackboard framing** of `K`: it is a framing of `K`, and at every point of `K` the
framing vector is parallel to the factor `ℝ` and points in the positive direction of that factor,
towards the eye of somebody who looks at the surface from above.

See more: bonahon-wong-quantum-traces p.15
See more: douglas-quantum-traces-sl p.55
Convention: the framing vector is perpendicular to the page, as in the cited texts, and may have any length; other texts take a normal vector in the page, a quarter turn away; heights are arbitrary reals instead of numbers between 0 and 1; `K` is any subset and `S` any manifold. -/
def IsBlackboardFraming (K : Set (S × ℝ))
    (v : (p : K) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (p : S × ℝ)) : Prop :=
  Manifold.IsCurveFraming (I.prod 𝓘(ℝ, ℝ)) K v ∧ ∀ p, IsUpward (v p)

end Published5
