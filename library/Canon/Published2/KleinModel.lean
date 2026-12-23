import Canon.LinearAlgebra.BilinearForm.Minkowski
import Canon.Published2.LorentzModel.Hyperboloid
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The projective model of hyperbolic space

The projective model, or Klein model, of hyperbolic `n`-space is the image of the hyperboloid model
under the projection from the origin of Minkowski space to the hyperplane `x₀ = 1`. It is an open
ball of this hyperplane, in which the hyperbolic lines are the chords, and the bounding sphere is
the sphere at infinity.

## Main definitions

* `Published2.KleinModel.openBall n`: the projective model of hyperbolic `n`-space.
* `Published2.KleinModel.idealSphere n`: its sphere at infinity.
* `Published2.KleinModel.closedBall n`: the projective model with its sphere at infinity.
* `Published2.KleinModel.centralProjection x`: the projection from the origin to `x₀ = 1`.
* `Published2.KleinModel.kleinPoint p`: the passage from the upper half-space to the projective
  model of hyperbolic 3-space.
* `Published2.KleinModel.idealPoint x`: the same passage for the points at infinity.
-/

noncomputable section

open scoped OnePoint

namespace Published2.KleinModel

/-- The **projective model**, or Klein model, of hyperbolic `n`-space: the points inside the light
cone of Minkowski space with time coordinate one. In the other `n` coordinates this is the open
unit ball.

See more: thurston-gt3m-notes p.26 ; thurston-gt3m-notes p.22
Convention: the ball lies in the hyperplane `x₀ = 1` of Minkowski space, the time coordinate being the first of `n + 1`. -/
def openBall (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | 0 < MinkowskiSpace.form (n + 1) x x ∧ x 0 = 1}

/-- The **sphere at infinity** of the projective model of hyperbolic `n`-space: the null vectors of
Minkowski space with time coordinate one. Each ray of the future light cone contains exactly one of
them.

See more: thurston-gt3m-notes p.26 ; thurston-gt3m-notes p.20
Convention: the sphere lies in the hyperplane `x₀ = 1` of Minkowski space, the time coordinate being the first of `n + 1`. -/
def idealSphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | MinkowskiSpace.form (n + 1) x x = 0 ∧ x 0 = 1}

/-- The **closed ball** of the projective model of hyperbolic `n`-space: the points inside or on the
light cone of Minkowski space with time coordinate one, which are the points of hyperbolic space
and those of its sphere at infinity.

See more: thurston-gt3m-notes p.26 ; thurston-gt3m-notes p.20
Convention: the ball lies in the hyperplane `x₀ = 1` of Minkowski space, the time coordinate being the first of `n + 1`. -/
def closedBall (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | 0 ≤ MinkowskiSpace.form (n + 1) x x ∧ x 0 = 1}

/-- The **projection from the origin** of Minkowski space to the hyperplane `x₀ = 1`: the vector `x`
is sent to the point where the line through the origin and `x` meets this hyperplane.

See more: thurston-gt3m-notes p.26
Convention: a vector with `x₀ = 0`, whose line is parallel to the hyperplane, is sent to zero. -/
def centralProjection {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (x 0)⁻¹ • x

/-- The passage from the upper half-space model of hyperbolic 3-space to the **projective model**:
the point is sent to the hyperboloid model and from there projected to the hyperplane `x₀ = 1`.

See more: thurston-gt3m-notes p.26
Convention: the coordinates are those of `LorentzModel.hyperboloidPoint`, so the point `(0, 1)` is sent to the centre `(1, 0, 0, 0)` and the point at infinity lies at `(1, 0, 0, 1)`. -/
def kleinPoint (p : Hyperbolic.UpperHalfSpace) : Fin 4 → ℝ :=
  centralProjection (LorentzModel.hyperboloidPoint p)

/-- The passage from the upper half-space model of hyperbolic 3-space to the projective model for
the **points at infinity**: a point `z` of the boundary plane `ℂ` is sent to the limit of the points
`(z, t)` for `t → 0`, and the point `∞` to their limit for `t → ∞`. The image is the sphere at
infinity.

See more: thurston-gt3m-notes p.22 ; thurston-gt3m-notes p.26
Convention: the coordinates are those of `kleinPoint`, so the point `0` lies at `(1, 0, 0, -1)` and the point `∞` at `(1, 0, 0, 1)`. -/
def idealPoint : OnePoint ℂ → Fin 4 → ℝ
  | ∞ => ![1, 0, 0, 1]
  | (z : ℂ) => centralProjection ![Complex.normSq z + 1, 2 * z.re, 2 * z.im, Complex.normSq z - 1]

end Published2.KleinModel

end
