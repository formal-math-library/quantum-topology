/-
The Poincaré conjecture and elliptisation in the smooth category.
-/
import Canon.Manifold.Orientation
import Canon.Riemannian.SphericalSpaceForm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Poincaré conjecture and elliptisation

* `Riemannian.poincare_and_elliptisation`: closed orientable 3-manifolds with finite fundamental
  group are spherical space forms, and simply connected ones are spheres.
-/

open scoped Manifold ContDiff

universe u

namespace Riemannian

/-- **Elliptisation and the Poincaré conjecture.** A closed connected orientable smooth
3-manifold with finite fundamental group is diffeomorphic to the quotient of `S³` by a finite
group of isometries acting freely; if it is simply connected it is diffeomorphic to `S³`.

Catalogue: qt-thm-w-step-poincare-and-elliptisation -/
theorem poincare_and_elliptisation (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) (x : M) (hx : Finite (FundamentalGroup M x)) :
    IsSphericalSpaceForm 3 M ∧
      (SimplyConnectedSpace M →
        Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := sorry

end Riemannian
