/-
Two maps of the ball onto the two parts of a fused ball.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.ConeMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Expressions

/-!
# Two balls in one

The ball is the union of two images of itself which meet in the images of a disc on the boundary
of each: the last disc of the row of the left ball and the first disc of the row of the right
ball, corresponding by the reflection of a gluing.  Both maps keep the sides of the plane of the
rows on the boundary and nothing moves near the other points of the rows.

## Main definitions

* `BordismPresentation.ModularFunctor.leftHole`, `rightHole`: the two glued discs in space.
* `BordismPresentation.ModularFunctor.BallPair`: the two maps.
-/

open scoped Topology
open Set Filter Function Metric
open DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The last disc of the row of the left ball, in space. -/
def leftHole (n : ℕ) (w : ℂ) : ℝ × ℝ × ℝ :=
  spacePoint (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) w))

/-- The first disc of the row of the right ball, in space. -/
def rightHole (m : ℕ) (w : ℂ) : ℝ × ℝ × ℝ :=
  spacePoint (spherePoint ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) w))

/-- The two maps of the ball. -/
structure BallPair (n m : ℕ) where
  /-- The map of the left ball. -/
  left : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The map of the right ball. -/
  right : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  continuousOn_left : ContinuousOn left (spaceBall 1)
  continuousOn_right : ContinuousOn right (spaceBall 1)
  injOn_left : InjOn left (spaceBall 1)
  injOn_right : InjOn right (spaceBall 1)
  cover : left '' spaceBall 1 ∪ right '' spaceBall 1 = spaceBall 1
  eq_iff : ∀ v ∈ spaceBall 1, ∀ v' ∈ spaceBall 1, left v = right v' ↔
    ∃ w ∈ closedBall (0 : ℂ) 1, v = leftHole n w ∧ v' = rightHole m (seamReflection w)
  left_sphere : ∀ v ∈ spaceBall 1,
    sqRadius (left v) = 1 ↔ sqRadius v = 1 ∧ v ∉ leftHole n '' ball 0 1
  right_sphere : ∀ v ∈ spaceBall 1,
    sqRadius (right v) = 1 ↔ sqRadius v = 1 ∧ v ∉ rightHole m '' ball 0 1
  left_side : ∀ v ∈ spaceBall 1, sqRadius v = 1 →
    (0 ≤ v.2.2 → 0 ≤ (left v).2.2) ∧ (v.2.2 ≤ 0 → (left v).2.2 ≤ 0)
  right_side : ∀ v ∈ spaceBall 1, sqRadius v = 1 →
    (0 ≤ v.2.2 → 0 ≤ (right v).2.2) ∧ (v.2.2 ≤ 0 → (right v).2.2 ≤ 0)
  left_mark : ∀ k < n,
    left =ᶠ[𝓝[spaceBall 1] spacePoint (spherePoint (frontPos k : ℂ))] id
  right_mark : ∀ k < m,
    right =ᶠ[𝓝[spaceBall 1] spacePoint (spherePoint (wordPos (k + 1) : ℂ))] id
  left_back : ∀ v ∈ spaceBall 1, 0 ≤ v.2.1 → left v = v

end BordismPresentation.ModularFunctor

end
