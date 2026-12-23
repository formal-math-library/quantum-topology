/-
Right multiplication by a unit quaternion on a spherical space form.
-/
import Canon.Published3.Manifold3.SphericalProjection
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Right multiplication on a spherical space form

A finite group `G` of unit quaternions acts on the sphere `S³` of the unit quaternions by left
multiplication. Right multiplication by a unit quaternion commutes with this action, so it gives a
diffeomorphism of the orbit space `S³/G`, a spherical space form.

## Main definitions

* `Published3.SphericalSpaceForm.mulRight h u`: right multiplication by `u` on `S³/G`.
-/

open scoped Manifold ContDiff Quaternion

namespace Published3

namespace SphericalSpaceForm

attribute [local instance] Manifold.finrank_real_quaternion_fact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} {π : Metric.sphere (0 : ℍ[ℝ]) 1 → M}

namespace IsProjection

/-- Right multiplication by a unit quaternion respects the fibres of the projection. -/
theorem map_mul_eq (h : IsProjection G π) (u : Metric.sphere (0 : ℍ[ℝ]) 1)
    {x y : Metric.sphere (0 : ℍ[ℝ]) 1} (hxy : π x = π y) : π (x * u) = π (y * u) := by
  obtain ⟨g, hg, rfl⟩ := (h.eq_iff x y).1 hxy
  exact (h.eq_iff _ _).2 ⟨g, hg, mul_assoc _ _ _⟩

/-- The value of right multiplication on a class does not depend on the representative. -/
theorem map_surjInv_mul (h : IsProjection G π) (u x : Metric.sphere (0 : ℍ[ℝ]) 1) :
    π (Function.surjInv h.surjective (π x) * u) = π (x * u) :=
  h.map_mul_eq u (Function.surjInv_eq h.surjective (π x))

/-- Right multiplication by a unit quaternion is smooth on the orbit space. -/
theorem contMDiff_map_mul (h : IsProjection G π) (u : Metric.sphere (0 : ℍ[ℝ]) 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun y => π (Function.surjInv h.surjective y * u) := by
  have : LieGroup (𝓡 3) ∞ (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)
  rw [← h.isLocalDiffeomorph.contMDiff_comp_iff h.surjective]
  exact (h.isLocalDiffeomorph.contMDiff.comp (contMDiff_mul_right (I := 𝓡 3) (a := u))).congr
    fun x => h.map_surjInv_mul u x

end IsProjection

/-- **Right multiplication by the unit quaternion `u`** on the spherical space form `S³/G`, where
the group `G` of unit quaternions acts on the left: the diffeomorphism that takes the class of a
unit quaternion `x` to the class of `x u`.

See more: standard textbooks
Convention: the spherical space form is given as a smooth manifold `M` with its projection `π` from the sphere `S³` of the unit quaternions. -/
noncomputable def mulRight (h : IsProjection G π) (u : Metric.sphere (0 : ℍ[ℝ]) 1) :
    M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M where
  toFun y := π (Function.surjInv h.surjective y * u)
  invFun y := π (Function.surjInv h.surjective y * u⁻¹)
  left_inv y := by
    obtain ⟨x, rfl⟩ := h.surjective y
    simp only [h.map_surjInv_mul, mul_inv_cancel_right]
  right_inv y := by
    obtain ⟨x, rfl⟩ := h.surjective y
    simp only [h.map_surjInv_mul, inv_mul_cancel_right]
  contMDiff_toFun := h.contMDiff_map_mul u
  contMDiff_invFun := h.contMDiff_map_mul u⁻¹

end SphericalSpaceForm

end Published3
