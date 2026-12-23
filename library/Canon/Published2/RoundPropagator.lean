import Canon.Published2.LinkIntegral.Integral
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The standard propagator of the three-sphere

The two-form of Gauss on the pairs of distinct points of `ℝ³` is the standard propagator of `ℝ³`. In
coordinates that identify a three-manifold with `ℝ³`, up to a point at infinity, it gives a
propagator of this manifold. The main case is the three-sphere with the stereographic projection.

## Main definitions

* `Published2.RoundPropagator.inCoordinates φ`: the form of Gauss in the coordinates `φ`.
* `Published2.RoundPropagator.sphere`: the standard propagator of the three-sphere.
-/

noncomputable section

namespace Published2.RoundPropagator

open scoped Manifold

/-- The **two-form of Gauss in coordinates** `φ : M → ℝ³` of a three-manifold `M`: the pull-back of
the form of Gauss by the map that sends a pair of points of `M` to the pair of their coordinates. So
it is the pull-back of the rotation-invariant two-form of total integral one on the unit sphere by
the direction from the first point to the second, read in the coordinates.

See more: standard notion (C. Lescop, On the Kontsevich–Kuperberg–Thurston construction of a configuration-space invariant for rational homology 3-spheres)
Convention: the form is zero at the pairs where the coordinates of the two points agree or are not differentiable, such as a point at infinity. -/
def inCoordinates {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (φ : M → EuclideanSpace ℝ (Fin 3)) (p : M × M) :
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  (LinkIntegral.gaussForm (Prod.map φ φ p)).compContinuousLinearMap
    (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map φ φ) p)

/-- The **standard propagator of the three-sphere**: the two-form of Gauss in the coordinates of the
stereographic projection from the point `∞ = (0, 0, 0, 1)`.

See more: standard notion (C. Lescop, On the Kontsevich–Kuperberg–Thurston construction of a configuration-space invariant for rational homology 3-spheres)
Convention: the projection to the hyperplane of the first three coordinates; it preserves the orientation, the sphere being oriented as the boundary of the ball. The form is meant at the pairs of distinct points other than `∞`, and is zero at the other pairs. -/
def sphere : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  inCoordinates fun x => (1 - x.1 3)⁻¹ • !₂[x.1 0, x.1 1, x.1 2]

end Published2.RoundPropagator

end
