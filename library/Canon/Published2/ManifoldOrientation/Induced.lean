/-
The standard orientation of the closed half-space and the orientation of an open subset.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Pullback

/-!
# Orientations induced by an inclusion

Two domains inherit an orientation from the manifold that contains them: an open subset of an
oriented manifold, and the closed half-space of Euclidean space.

## Main definitions

* `Published2.ManifoldOrientation.restrict o U`: the orientation of the open subset `U`.
* `Published2.ManifoldOrientation.halfSpace n`: the standard orientation of the closed half-space.
-/

open scoped Manifold

noncomputable section

namespace Published2.ManifoldOrientation

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The orientation that an open subset `U` inherits from an oriented manifold `M`, which may have
boundary or corners: the pull-back of the orientation `o` of `M` along the inclusion of `U`.

See more: standard textbooks -/
def restrict (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M) :
    Manifold.Orientation I U :=
  o.comap Subtype.val contMDiff_subtype_val fun x => by
    rw [Manifold.mfderiv_opens_subtype_val]
    exact Function.bijective_id

/-- The standard orientation of the closed half-space `{x ∈ ℝⁿ | 0 ≤ x₀}`, a manifold with
boundary: at every point, those of the boundary included, the tangent space is `ℝⁿ` with its
standard orientation.

See more: standard textbooks
Convention: the half-space is where the first coordinate `x₀` is not negative, and the standard basis `e₀, …, eₙ₋₁` in this order is positive at every point. -/
def halfSpace (n : ℕ) [NeZero n] : Manifold.Orientation (𝓡∂ n) (EuclideanHalfSpace n) :=
  Manifold.Orientation.ofModel (𝓡∂ n) ((Manifold.Orientation.euclidean n).toFun 0)

end Published2.ManifoldOrientation
