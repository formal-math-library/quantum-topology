/-
The projection of the unit quaternions onto a spherical space form.
-/
import Canon.Lemmas.Manifold.Parallelizable
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The projection onto a spherical space form

The unit quaternions form the sphere `S³`. A finite group `G` of unit quaternions acts on it by left
multiplication, and the orbit space `S³/G` is a spherical space form.

## Main definitions

* `Published3.SphericalSpaceForm.IsProjection G π`: the map `π` presents the smooth 3-manifold `M`
  as the spherical space form `S³/G`.
-/

open scoped Manifold ContDiff Quaternion

namespace Published3

namespace SphericalSpaceForm

attribute [local instance] Manifold.finrank_real_quaternion_fact

/-- The map `π` presents the smooth 3-manifold `M` as the **spherical space form** `S³/G`, the orbit
space of the sphere `S³` of the unit quaternions under left multiplication by the subgroup `G`: it
is a local diffeomorphism of the sphere onto `M`, and two unit quaternions have the same image
exactly when an element of `G` carries the first to the second.

See more: thurston-gt3m-notes p.337
Convention: the quotient is given by its projection from the sphere, which fixes its smooth structure; such a projection exists only for a finite subgroup `G`. -/
structure IsProjection {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)) (π : Metric.sphere (0 : ℍ[ℝ]) 1 → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π
  surjective : Function.Surjective π
  eq_iff (x y : Metric.sphere (0 : ℍ[ℝ]) 1) : π x = π y ↔ ∃ g ∈ G, y = g * x

end SphericalSpaceForm

end Published3
