/-
Positively oriented local parametrisations of a manifold by open subsets of Euclidean space.
-/
import Canon.Manifold.Orientation.Euclidean

/-!
# Positive local parametrisations

Coordinates on an open part of an oriented `n`-manifold `M` can be given by a map into `M` from an
open subset of `ℝⁿ`, the inverse of a chart.  The parametrisation is positive when it carries the
standard orientation of `ℝⁿ` to that of `M`.

## Main definitions

* `Published2.LocalParametrisation.IsPositive o U φ`: the map `φ` is a positive parametrisation,
  with domain `U`, of an open part of a manifold oriented by `o`.
-/

open scoped Manifold ContDiff

namespace Published2.LocalParametrisation

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A positive local parametrisation of a manifold `M` with orientation `o`: a map `φ` which on an
open subset `U` of `ℝⁿ` is smooth and injective, and whose derivative at each point of `U` is an
isomorphism that sends the standard basis of `ℝⁿ` to a positive basis of the tangent space.

See more: standard textbooks
Convention: `φ` is defined on all of `ℝⁿ`, and its values outside `U` do not matter. -/
structure IsPositive (o : Manifold.Orientation I M) (U : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → M) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The parametrisation is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 n) I ∞ φ U
  /-- Different parameters have different points. -/
  injOn : Set.InjOn φ U
  /-- The derivative is an isomorphism and preserves orientation. -/
  preservesAt : ∀ x ∈ U, (Manifold.Orientation.euclidean n).PreservesAt o φ x

end Published2.LocalParametrisation
