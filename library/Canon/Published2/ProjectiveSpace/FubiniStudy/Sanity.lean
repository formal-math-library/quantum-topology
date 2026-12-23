import Canon.Published2.ProjectiveSpace.FubiniStudy
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Tests of the Fubini–Study form

* Value: the formula in an affine chart.
* Properties: the form depends only on the line and on the tangent vectors of the projective space;
  it is invariant under unitary maps, Hermitian and positive definite.
-/

namespace Published2.FubiniStudy.Sanity

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {v : V}

private theorem fubiniStudy_eq (hv : v ≠ 0) (ξ η : V) :
    fubiniStudy v ξ η = (‖v‖ ^ 2 * ⟪ξ, η⟫_ℂ - ⟪ξ, v⟫_ℂ * ⟪v, η⟫_ℂ) / (‖v‖ ^ 2) ^ 2 := by
  have h0 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  have h1 : ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := inner_self_eq_norm_sq_to_K v
  have h2 : (starRingEnd ℂ) ⟪v, ξ⟫_ℂ = ⟪ξ, v⟫_ℂ := inner_conj_symm ξ v
  rw [fubiniStudy, Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, Submodule.starProjection_singleton]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, map_div₀, h2]
  simp
  field_simp
  ring

/-- Value.  The form in an affine chart. -/
theorem fubiniStudy_affine (z u w : V) :
    fubiniStudy (WithLp.toLp 2 ((1 : ℂ), z)) (WithLp.toLp 2 (0, u)) (WithLp.toLp 2 (0, w)) =
      ((1 + ‖z‖ ^ 2) * ⟪u, w⟫_ℂ - ⟪u, z⟫_ℂ * ⟪z, w⟫_ℂ) / (1 + ‖z‖ ^ 2) ^ 2 := by
  have h1 : (‖WithLp.toLp 2 ((1 : ℂ), z)‖ : ℂ) ^ 2 = 1 + ‖z‖ ^ 2 := by
    exact_mod_cast (WithLp.prod_norm_sq_eq_of_L2 _).trans (by simp)
  rw [fubiniStudy_eq (fun h => by simpa using congrArg (fun q => q.fst) h), h1]
  simp

/-- Property.  Other homogeneous coordinates of the point and of the tangent vectors give the same
value. -/
theorem fubiniStudy_smul_add (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) (a b : ℂ) (ξ η : V) :
    fubiniStudy (c • v) (c • ξ + a • v) (c • η + b • v) = fubiniStudy v ξ η := by
  have h0 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  have h1 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
  have h2 : ∀ ζ : V, ∀ d : ℂ, (ℂ ∙ v)ᗮ.starProjection (c • ζ + d • v) =
      c • (ℂ ∙ v)ᗮ.starProjection ζ := fun ζ d => by
    have : (ℂ ∙ v)ᗮ.starProjection v = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self v))
    rw [map_add, map_smul, map_smul, this, smul_zero, add_zero]
  have h3 : c * (starRingEnd ℂ) c = ‖c‖ ^ 2 := Complex.mul_conj' c
  simp only [fubiniStudy, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc), h2, inner_smul_left,
    inner_smul_right, ← mul_assoc, norm_smul]
  push_cast
  field_simp
  rw [h3, mul_comm]

/-- Property.  Unitary maps preserve the form. -/
theorem fubiniStudy_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (U : V →ₗᵢ[ℂ] W) (v ξ η : V) : fubiniStudy (U v) (U ξ) (U η) = fubiniStudy v ξ η := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [fubiniStudy]
  · rw [fubiniStudy_eq hv, fubiniStudy_eq ((map_ne_zero_iff U U.injective).2 hv)]
    simp

/-- Property.  The form is Hermitian. -/
theorem conj_fubiniStudy (ξ η : V) :
    (starRingEnd ℂ) (fubiniStudy v ξ η) = fubiniStudy v η ξ := by
  simp [fubiniStudy]

/-- Property.  The form is positive in all directions that leave the line. -/
theorem fubiniStudy_self_pos_iff (hv : v ≠ 0) (ξ : V) :
    0 < (fubiniStudy v ξ ξ).re ↔ ξ ∉ ℂ ∙ v := by
  have h1 : fubiniStudy v ξ ξ = ((‖(ℂ ∙ v)ᗮ.starProjection ξ‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [fubiniStudy, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1, Complex.ofReal_re, div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.2 hv) 2), sq_pos_iff,
    norm_ne_zero_iff, Submodule.starProjection_orthogonal_val, sub_ne_zero, ne_comm, Ne,
    Submodule.starProjection_eq_self_iff]

/-- Property.  The directions of the line itself have length zero. -/
theorem fubiniStudy_self_self : fubiniStudy v v v = 0 := by
  have : (ℂ ∙ v)ᗮ.starProjection v = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2
    (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self v))
  simp [fubiniStudy, this]

end Published2.FubiniStudy.Sanity
