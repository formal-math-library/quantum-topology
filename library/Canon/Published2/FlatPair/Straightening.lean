/-
Charts of an oriented 3-manifold that straighten a curve.
-/
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Straightening charts of a curve in a 3-manifold

A knot in an oriented 3-manifold looks locally like a coordinate axis of `ℝ³`, with its direction
and with the orientation of the manifold.  In such a chart the circles around the axis, run by the
right-hand rule, are the positive meridians of the knot.

## Main definition

* `Published2.FlatPair.IsStraightening o K γ φ`: the map `φ` from `ℝ³` carries the third axis onto a
  piece of `K`, in the direction of the curve `γ`.
-/

open scoped Manifold ContDiff

namespace Published2.FlatPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Let `K` be a subset of the 3-manifold `M` with the orientation `o`, for instance a link, and `γ`
a curve in `M`, for instance a component of the link.  The map `φ : ℝ³ → M` is a **straightening
chart** of `K` along `γ`: it is a diffeomorphism onto an open subset of `M`, it preserves the
orientation, the points that it sends into `K` are those of the third axis, and along the third axis
it runs through a piece of `γ` in the direction of `γ`.

See more: standard notion (D. Rolfsen, Knots and Links, 1976)
Convention: a diffeomorphism onto an open subset is given as an injective local diffeomorphism; the third axis may be run through at another speed than `γ`; `M` may have a boundary. -/
structure IsStraightening (o : Manifold.Orientation I M) (K : Set M) (γ : ℝ → M)
    (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  injective : Function.Injective φ
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) I ∞ φ
  preserves : (Manifold.Orientation.euclidean 3).Preserves o φ
  mem_iff : ∀ x, φ x ∈ K ↔ x 0 = 0 ∧ x 1 = 0
  exists_param : ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧ ∀ t, φ !₂[0, 0, t] = γ (τ t)

end Published2.FlatPair
