/-
Tests for the unknots of the 3-sphere.
-/
import Canon.Published3.Knot.Unknotted
import Canon.Knot.Satellite.Sanity
import Canon.Lemmas.Knot.BentCircle
import Canon.Lemmas.Knot.SphereCable
import Canon.Topology.Knot.Sphere.Equivalence.Sanity

/-!
# Tests for the unknots of the 3-sphere

* Examples: the two great circles `x₂ = x₃ = 0` and `x₀ = x₁ = 0`; the image in the sphere of the
  plane circle of 3-space, and of every smooth knot of 3-space that is isotopic to it; a circle
  with a corner.
* Non-examples: the trefoil and the figure-eight knot, the empty set and a point.
* Properties: being unknotted is invariant under ambient isotopy; the mirror image of an unknot is
  an unknot; an unknot is a tame simple closed curve, and it is the image of an unknot in the sense
  of `SphereKnot.IsUnknot`, which is said of maps of the circle; a tame knot that is unknotted is
  not knotted in the sense of `Knot.IsKnotted`; the group of an unknot is commutative.
-/

namespace Published3

open Knot Set Metric
open scoped Manifold

variable {K K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-! ### Properties -/

/-- Property. Being unknotted is invariant under ambient isotopy. -/
theorem isUnknotted_iff_of_ambientIsotopic (h : AmbientIsotopic K K') :
    IsUnknotted K ↔ IsUnknotted K' :=
  ⟨h.symm.trans, h.trans⟩

/-- Property. Two unknots are ambient isotopic. -/
theorem IsUnknotted.ambientIsotopic (h : IsUnknotted K) (h' : IsUnknotted K') :
    AmbientIsotopic K K' :=
  AmbientIsotopic.trans h (AmbientIsotopic.symm h')

/-- Property. The image of an unknot under a homeomorphism `f` of the sphere is an unknot as soon
as `f` maps the great circle `x₂ = x₃ = 0` onto itself. -/
theorem IsUnknotted.image (h : IsUnknotted K)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : f '' sphereUnknot = sphereUnknot) : IsUnknotted (f '' K) := by
  have h' := AmbientIsotopic.image h f
  rwa [hf] at h'

/-- Property. The mirror image of an unknot, under the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere, is an unknot. -/
theorem IsUnknotted.mirror (h : IsUnknotted K) : IsUnknotted
    {x | ∃ y ∈ K, x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2 ∧ x.1 3 = -y.1 3} := by
  rw [← sphereMirror_image]
  refine h.image sphereMirror (Subset.antisymm ?_ fun x hx => ?_)
  · rintro _ ⟨x, ⟨h2, h3⟩, rfl⟩
    obtain ⟨-, -, hx2, hx3⟩ := sphereMirror_apply x
    exact ⟨hx2.trans h2, hx3.trans (neg_eq_zero.2 h3)⟩
  · obtain ⟨y, rfl⟩ := sphereMirror.surjective x
    obtain ⟨-, -, hy2, hy3⟩ := sphereMirror_apply y
    exact ⟨y, ⟨hy2.symm.trans hx.1, neg_eq_zero.1 (hy3.symm.trans hx.2)⟩, rfl⟩

/-- Property. An unknot is a tame knot. -/
theorem IsUnknotted.isTame (h : IsUnknotted K) : IsTame K := by
  have hu : IsTame sphereUnknot := by
    rw [← OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
    exact isTame_carrier_toSphere_unknot
  exact hu.of_ambientIsotopic (AmbientIsotopic.symm h)

/-- Property. An unknot is a simple closed curve. -/
theorem IsUnknotted.nonempty_homeomorph_circle (h : IsUnknotted K) : Nonempty (K ≃ₜ Circle) :=
  h.isTame.nonempty_homeomorph_circle

/-- Property. An unknot is not knotted, in the sense of `Knot.IsKnotted`. -/
theorem IsUnknotted.not_isKnotted (h : IsUnknotted K) : ¬ IsKnotted K := fun hK =>
  hK.not_ambientIsotopic h

/-- Property. The group of an unknot is commutative. -/
theorem IsUnknotted.fundamentalGroup_mul_comm (h : IsUnknotted K) (x : ↥Kᶜ)
    (a b : FundamentalGroup ↥Kᶜ x) : a * b = b * a := by
  by_contra hab
  exact h.not_isKnotted (isKnotted_of_exists_mul_ne_mul h.isTame ⟨x, a, b, hab⟩)

/-- Property. An unknot is the image of an unknot in the sense of `SphereKnot.IsUnknot`, a map of
the circle into the sphere. -/
theorem IsUnknotted.exists_isUnknot (h : IsUnknotted K) :
    ∃ f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, SphereKnot.IsUnknot f ∧ range f = K := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have hr : range (fun z : Circle => (e.symm z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = K := by
    ext x
    exact ⟨by rintro ⟨z, rfl⟩; exact (e.symm z).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
  refine ⟨fun z => e.symm z, SphereKnot.isUnknot_iff_knot_coarseEquivalent_sphereUnknot.2
    ⟨continuous_subtype_val.comp e.symm.continuous,
      Subtype.val_injective.comp e.symm.injective, ?_⟩, hr⟩
  rw [hr]
  exact AmbientIsotopic.coarseEquivalent h

/-! ### Examples -/

/-- Example. The great circle `x₂ = x₃ = 0` is an unknot. -/
theorem isUnknotted_sphereUnknot : IsUnknotted sphereUnknot :=
  AmbientIsotopic.refl _

/-- Example. The great circle `x₀ = x₁ = 0` is an unknot: a rotation of the sphere moves it onto
the great circle `x₂ = x₃ = 0`. -/
theorem isUnknotted_dualCircle :
    IsUnknotted {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} :=
  Pattern.ambientIsotopic_sphereUnknot_dualCircle.symm

/-- Example (trivial knots of 3-space). A smooth knot of 3-space that is isotopic to the circle of
radius `1` in the plane `z = 0` is an unknot of the 3-sphere. -/
theorem isUnknotted_carrier_toSphere_of_isUnknot {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : k.IsUnknot) : IsUnknotted k.toSphere.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := (Link.IsotopicB.toSphere hk).ambientIsotopic_carrier_sphere
  rwa [OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h

/-- Example (a corner). Some unknot is not the image of a smooth knot: a great circle can be bent so
that it has a corner. -/
theorem exists_isUnknotted_forall_carrier_ne :
    ∃ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsUnknotted K ∧
      ∀ k : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, k.carrier ≠ K := by
  have h := ambientIsotopic_greatCircle_bentCircle.symm
  rw [SphereTube.greatCircle_eq_unknot_toSphere,
    OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h
  exact ⟨bentCircle, h, fun k hk => not_exists_carrier_eq_bentCircle ⟨k, hk⟩⟩

/-! ### Non-examples -/

/-- Non-example. The trefoil, the curve `z ↦ (z², z³) / √2` on the Clifford torus of the unit sphere
of `ℂ² = ℝ⁴`, is not an unknot. -/
theorem not_isUnknotted_trefoil :
    ¬ IsUnknotted {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
      (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} := fun h =>
  h.not_isKnotted isKnotted_trefoil

/-- Non-example. The figure-eight knot is not an unknot. -/
theorem not_isUnknotted_figureEight : ¬ IsUnknotted figureEight.toSphere.carrier := fun h =>
  h.not_isKnotted isKnotted_figureEight

/-- Non-example. The empty set is not an unknot. -/
theorem not_isUnknotted_empty :
    ¬ IsUnknotted (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun h =>
  h.isTame.isConnected.nonempty.ne_empty rfl

/-- Non-example. A point is not an unknot. -/
theorem not_isUnknotted_singleton (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsUnknotted {x} := fun h => h.isTame.infinite (finite_singleton x)

end Published3
