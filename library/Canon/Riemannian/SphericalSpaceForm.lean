/-
Spherical space forms.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Spherical space forms

* `Riemannian.IsSphericalSpaceForm n M`: the smooth manifold `M` is the quotient of the round
  sphere `Sⁿ` by a finite group of isometries that acts freely.
-/

open scoped Manifold ContDiff

namespace Riemannian

/-- The smooth manifold `M` of dimension `n` is a spherical space form: it is, up to
diffeomorphism, the quotient `Sⁿ/Γ` of the round unit sphere of `ℝⁿ⁺¹` by a finite group `Γ` of
isometries acting freely.

The isometries of the sphere are written as the orthogonal maps of `ℝⁿ⁺¹`, so `Γ` is a finite
subgroup of the linear isometries of `ℝⁿ⁺¹` in which only the identity fixes a point of the
sphere. That `M` is the quotient is said by a map `π` from the sphere onto `M` that is a local
diffeomorphism and identifies two points exactly when an element of `Γ` carries the first to the
second; this fixes `M` up to diffeomorphism.

See more: standard textbooks
See more: afw-3-manifold-groups p.11
Convention: isometries of the round sphere are given as orthogonal maps of ℝⁿ⁺¹, their restrictions; the quotient is given by its projection from the sphere; n = 0 is allowed. -/
def IsSphericalSpaceForm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  ∃ Γ : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
    Finite Γ ∧
    (∀ γ ∈ Γ, ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      γ p = p → γ = 1) ∧
    ∃ π : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M,
      Function.Surjective π ∧ IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π ∧
      ∀ p q, π p = π q ↔ ∃ γ ∈ Γ, γ p = q

end Riemannian
