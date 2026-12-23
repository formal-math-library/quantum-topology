/-
Tests for right multiplication on a spherical space form.
-/
import Canon.Published3.Manifold3.SphericalRightMultiplication
import Canon.Lemmas.Links3.Manifold3.SphericalProjection

/-!
# Tests for right multiplication on a spherical space form

* Right multiplication by `u` takes the class of `x` to the class of `x u`, and is the only such
  map.
* It is an action on the right, transitive on the spherical space form.
* For the trivial group it is right multiplication on the sphere. On real projective 3-space, the
  case `G = {1, -1}`, the quaternion `-1` acts trivially and `i` does not.
-/

namespace Published3

namespace SphericalSpaceForm

open Manifold3
open scoped Manifold ContDiff Quaternion

attribute [local instance] Manifold.finrank_real_quaternion_fact


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} {π : Metric.sphere (0 : ℍ[ℝ]) 1 → M}

/-- Right multiplication by `u` takes the class of `x` to the class of `x u`. -/
theorem mulRight_apply (h : IsProjection G π) (u x : Metric.sphere (0 : ℍ[ℝ]) 1) :
    mulRight h u (π x) = π (x * u) :=
  h.map_surjInv_mul u x

/-- Right multiplication by `u` is the only map that takes the class of `x` to that of `x u`. -/
theorem eq_mulRight (h : IsProjection G π) (u : Metric.sphere (0 : ℍ[ℝ]) 1) {f : M → M}
    (hf : ∀ x, f (π x) = π (x * u)) : f = mulRight h u := by
  funext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [hf, mulRight_apply]

/-- Right multiplication by `u v` is right multiplication by `u`, then by `v`. -/
theorem mulRight_mul (h : IsProjection G π) (u v : Metric.sphere (0 : ℍ[ℝ]) 1) :
    mulRight h (u * v) = (mulRight h u).trans (mulRight h v) := by
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [Diffeomorph.coe_trans, Function.comp_apply, mulRight_apply, mulRight_apply, mulRight_apply,
    mul_assoc]

/-- The right multiplications carry any point to any other. -/
theorem exists_mulRight_eq (h : IsProjection G π) (p q : M) : ∃ u, mulRight h u p = q := by
  obtain ⟨x, rfl⟩ := h.surjective p
  obtain ⟨y, rfl⟩ := h.surjective q
  exact ⟨x⁻¹ * y, by rw [mulRight_apply, mul_inv_cancel_left]⟩

/-- For the trivial group the spherical space form is the sphere, with its right multiplication. -/
theorem mulRight_id (u x : Metric.sphere (0 : ℍ[ℝ]) 1) : mulRight .refl u x = x * u :=
  mulRight_apply .refl u x

/-- On real projective 3-space the quaternion `-1` acts trivially. -/
theorem mulRight_neg_one_projective :
    mulRight (IsProjection.mk_orbit Quaternion.signSubgroup) (-1) = Diffeomorph.refl (𝓡 3) _ ∞ := by
  ext y
  obtain ⟨x, rfl⟩ := SphereQuotient.mk_surjective _ y
  refine (mulRight_apply _ _ x).trans (SphereQuotient.mk_signSubgroup_eq_mk_iff.2 (Or.inr ?_))
  rw [mul_neg_one, neg_neg]

/-- On real projective 3-space the quaternion `i` carries the class of `1` to another point. -/
theorem mulRight_i_projective {i : Metric.sphere (0 : ℍ[ℝ]) 1} (hi : (i : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩) :
    mulRight (IsProjection.mk_orbit Quaternion.signSubgroup) i (SphereQuotient.mk _ 1) ≠
      SphereQuotient.mk _ 1 := by
  rw [mulRight_apply, Ne, SphereQuotient.mk_signSubgroup_eq_mk_iff, one_mul]
  rintro (h | h)
  · have h' : (1 : ℍ[ℝ]).re = (i : ℍ[ℝ]).re := congrArg (fun q => (Subtype.val q).re) h
    simp [hi] at h'
  · have h' : (1 : ℍ[ℝ]).re = (-(i : ℍ[ℝ])).re := congrArg (fun q => (Subtype.val q).re) h
    rw [Quaternion.re_neg, hi] at h'
    simp at h'

end SphericalSpaceForm

end Published3
