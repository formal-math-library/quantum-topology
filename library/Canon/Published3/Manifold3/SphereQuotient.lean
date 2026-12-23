/-
Quotients of the 3-sphere by finite groups of unit quaternions: projection and orientation.
-/
import Canon.Lemmas.Manifold3.SphereQuotientOrientation

/-!
# Quotients of the 3-sphere by finite groups of unit quaternions

The unit sphere `S³` of `ℝ⁴` is the group of unit quaternions, the point `(x₀, x₁, x₂, x₃)` being
the quaternion `x₀ + x₁ i + x₂ j + x₃ k`. A finite subgroup `G` acts on it freely by left
multiplication, and the orbit space `S³/G` is a spherical space form covered by `S³`.

## Main definitions

* `Published3.sphereQuotientMap G`: the projection of `S³` onto `S³/G`, a continuous map.
* `Published3.sphereQuotientOrientation G`: the orientation of `S³/G` inherited from `S³`.
-/

open scoped Quaternion Manifold

namespace Published3

/-- The projection of the 3-sphere onto the orbit space `S³/G` of a group `G` of unit quaternions,
as a continuous map: a point `x` of the unit sphere of `ℝ⁴` is read as the unit quaternion
`x₀ + x₁ i + x₂ j + x₃ k` and goes to its orbit `G x`. For a finite group `G` this is the covering
of the spherical space form `S³/G` by the 3-sphere.

See more: standard textbooks
Convention: the group acts by multiplication on the left; it may be any subgroup, and only for a finite one the orbit space is a manifold. -/
noncomputable def sphereQuotientMap (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold3.SphereQuotient G) where
  toFun x := Manifold3.SphereQuotient.mk G (Quaternion.unitSphereHomeomorph.symm x)
  continuous_toFun :=
    (Manifold3.SphereQuotient.continuous_mk G).comp Quaternion.unitSphereHomeomorph.symm.continuous

/-- The orientation of the orbit space `S³/G` of a finite group `G` of unit quaternions that it
inherits from the 3-sphere: the only one for which the projection of the group of unit quaternions
onto `S³/G` preserves orientation. The unit quaternions are oriented by their coordinates, as the
boundary of the unit ball of `ℝ⁴`.

See more: standard textbooks -/
noncomputable def sphereQuotientOrientation (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1))
    [Finite G] : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient G) :=
  (Manifold3.SphereQuotient.existsUnique_preserves_mk G Quaternion.sphereOrientation).choose

end Published3
