import Canon.Published2.ProjectiveSpace.FubiniStudy
import Canon.Published2.ProjectiveSpace.TangentHom
import Canon.Published2.TangentProjector
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Tests of the linear maps of tangent vectors of a projective space

* Values: the map sends `v` to the normal part of `ξ`, and the complement of the line to zero.
* Properties: the map depends only on the line and on the tangent vector of the projective space, it
  vanishes only for the zero tangent vector, and every map from the line to its complement arises.
* A moving line: the map is the part from the line to its complement of the velocity of the
  orthogonal projection onto the line.
* The trace form of these maps is the Fubini–Study form.
-/

namespace Published2.ProjectiveSpace.TangentHomSanity

open scoped InnerProductSpace

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {v : V}

private theorem tangentHom_apply (v ξ w : V) :
    tangentHom (𝕜 := 𝕜) v ξ w = (⟪v, w⟫_𝕜 / ‖v‖ ^ 2) • (𝕜 ∙ v)ᗮ.starProjection ξ := by
  rw [tangentHom, smul_apply, InnerProductSpace.rankOne_apply, smul_smul, div_eq_inv_mul]

private theorem starProjection_orthogonal_self :
    (𝕜 ∙ v)ᗮ.starProjection v = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2
    (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self v))

/-- Value.  The map sends `v` to the part of `ξ` normal to `v`. -/
theorem tangentHom_self (hv : v ≠ 0) (ξ : V) :
    tangentHom (𝕜 := 𝕜) v ξ v = (𝕜 ∙ v)ᗮ.starProjection ξ := by
  have h : (‖v‖ ^ 2 : 𝕜) ≠ 0 := pow_ne_zero 2 (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))
  rw [tangentHom_apply, inner_self_eq_norm_sq_to_K, div_self h, one_smul]

/-- Value.  The complement of the line goes to zero. -/
theorem tangentHom_of_mem_orthogonal (ξ : V) {w : V} (hw : w ∈ (𝕜 ∙ v)ᗮ) :
    tangentHom (𝕜 := 𝕜) v ξ w = 0 := by
  rw [tangentHom_apply, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, zero_div,
    zero_smul]

/-- Property.  Other homogeneous coordinates of the point and of the tangent vector give the same
map. -/
theorem tangentHom_smul_add {c : 𝕜} (hc : c ≠ 0) (a : 𝕜) (ξ : V) :
    tangentHom (𝕜 := 𝕜) (c • v) (c • ξ + a • v) = tangentHom v ξ := by
  have h1 : (‖c‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  have h2 : (starRingEnd 𝕜) c * c = ‖c‖ ^ 2 := RCLike.conj_mul c
  ext w
  simp only [tangentHom_apply, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc), map_add,
    map_smul, starProjection_orthogonal_self, smul_zero, add_zero, inner_smul_left, smul_smul,
    norm_smul]
  congr 1
  push_cast
  rw [mul_pow, div_mul_eq_mul_div, mul_right_comm, h2, mul_div_mul_left _ _ (pow_ne_zero 2 h1)]

/-- Property.  Only the directions of the line itself give the zero map. -/
theorem tangentHom_eq_zero_iff (hv : v ≠ 0) (ξ : V) :
    tangentHom (𝕜 := 𝕜) v ξ = 0 ↔ ξ ∈ 𝕜 ∙ v := by
  rw [← Submodule.orthogonal_orthogonal (𝕜 ∙ v), ← Submodule.starProjection_apply_eq_zero_iff]
  refine ⟨fun h => by rw [← tangentHom_self hv, h, zero_apply], fun h => ?_⟩
  ext w
  rw [tangentHom_apply, h, smul_zero, zero_apply]

/-- Property.  The projector onto the tangent space of a Grassmannian sends an endomorphism `X` to
the map of the tangent vector `X v`.  So all maps from the line to its complement arise. -/
theorem tangentProjector_eq_tangentHom (v : V) (X : V →L[𝕜] V) :
    Grassmannian.tangentProjector 𝕜 (𝕜 ∙ v).starProjection X = tangentHom v (X v) := by
  ext w
  change X ((𝕜 ∙ v).starProjection w) - (𝕜 ∙ v).starProjection (X ((𝕜 ∙ v).starProjection w)) = _
  rw [tangentHom_apply, ← Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, map_smul, map_smul, RCLike.ofReal_pow]

/-- A moving line.  If the line is spanned by a curve of vectors with the velocity `ξ`, then the
velocity of the orthogonal projection onto it has the map of `ξ` as its part from the line to the
complement. -/
theorem tangentProjector_of_hasDerivAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {γ : ℝ → V} {ξ : V} {t : ℝ} (hγ : HasDerivAt γ ξ t) {D : V →L[ℂ] V}
    (hD : HasDerivAt (fun s => (ℂ ∙ γ s).starProjection) D t) :
    Grassmannian.tangentProjector ℂ (ℂ ∙ γ t).starProjection D = tangentHom (γ t) ξ := by
  have h1 : HasDerivAt (fun s => (ℂ ∙ γ s).starProjection (γ s))
      (D (γ t) + (ℂ ∙ γ t).starProjection ξ) t := by
    have := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hD
    exact this.clm_apply hγ
  have h2 : D (γ t) = ξ - (ℂ ∙ γ t).starProjection ξ := by
    rw [eq_sub_iff_add_eq]
    refine h1.unique (hγ.congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self (γ s))
  rw [tangentProjector_eq_tangentHom, h2, ← Submodule.starProjection_orthogonal_val, tangentHom,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _), tangentHom]

/-- The trace form of the maps is the Fubini–Study form. -/
theorem trace_adjoint_comp_tangentHom {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (v ξ η : V) :
    LinearMap.trace ℂ V (LinearMap.adjoint (tangentHom v ξ).toLinearMap ∘ₗ
      (tangentHom v η).toLinearMap) = fubiniStudy v ξ η := by
  have h : LinearMap.adjoint (tangentHom v ξ).toLinearMap ∘ₗ (tangentHom v η).toLinearMap =
      (⟪(ℂ ∙ v)ᗮ.starProjection ξ, (ℂ ∙ v)ᗮ.starProjection η⟫_ℂ / (‖v‖ ^ 2) ^ 2) •
        (InnerProductSpace.rankOne ℂ v v).toLinearMap := by
    refine LinearMap.ext fun w => ext_inner_left ℂ fun z => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    simp only [ContinuousLinearMap.coe_coe, tangentHom_apply, inner_smul_left, inner_smul_right,
      LinearMap.smul_apply, InnerProductSpace.rankOne_apply, map_div₀, inner_conj_symm]
    simp
    ring
  rw [h, map_smul, InnerProductSpace.trace_rankOne, fubiniStudy, inner_self_eq_norm_sq_to_K,
    smul_eq_mul, sq ((‖v‖ : ℂ) ^ 2), div_mul_eq_div_div]
  rcases eq_or_ne ((‖v‖ : ℂ) ^ 2) 0 with h0 | h0
  · rw [h0]
    simp
  · exact div_mul_cancel₀ _ h0

end Published2.ProjectiveSpace.TangentHomSanity
