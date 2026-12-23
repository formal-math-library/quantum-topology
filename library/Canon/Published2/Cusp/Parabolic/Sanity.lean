import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Published2.Cusp.Parabolic
import Canon.Published2.Cusp.Translations

/-!
# Tests of the parabolic isometries of hyperbolic 3-space
-/

noncomputable section

open Hyperbolic Matrix UpperHalfSpace
open scoped MatrixGroups OnePoint

namespace Published2.ParabolicTests

open Parabolic

/-! ### Horizontal translations -/

/-- The horizontal translations are the translations of the upper half-space. -/
theorem isHorizontalTranslation_iff_exists (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    IsHorizontalTranslation γ ↔ ∃ w, γ = translation w := by
  refine exists_congr fun w => ⟨fun h => IsometryEquiv.ext fun p => ?_, fun h p => ?_⟩
  · exact UpperHalfSpace.ext ((h p).1.trans (translation_apply_z w p).symm)
      ((h p).2.trans (translation_apply_t w p).symm)
  · rw [h]
    exact ⟨translation_apply_z w p, translation_apply_t w p⟩

/-- The horizontal translations are the group of the translations by all complex numbers. -/
theorem isHorizontalTranslation_iff_mem_translations (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    IsHorizontalTranslation γ ↔ γ ∈ Cusp.translations ⊤ :=
  exists_congr fun w => ⟨fun h => ⟨trivial, fun p => UpperHalfSpace.ext (h p).1 (h p).2⟩,
    fun h p => by rw [h.2 p]; exact ⟨rfl, rfl⟩⟩

/-- Apart from the identity, the horizontal translations are the isometries of the parabolic
matrices that fix `∞`. -/
theorem isHorizontalTranslation_iff_isParabolic {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ≠ 1) :
    IsHorizontalTranslation γ ↔ ∃ g : SL(2, ℂ), γ = moebius g ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity g ∞ = ∞ := by
  constructor
  · rw [isHorizontalTranslation_iff_exists]
    rintro ⟨w, rfl⟩
    have hw : w ≠ 0 := fun h => hγ (by rw [h, translation_zero])
    refine ⟨translationMatrix w, (moebius_translationMatrix w).symm, ?_, ?_⟩
    · rw [Matrix.isParabolic_iff_of_upperTriangular (by simp [translationMatrix])]
      simp [translationMatrix, hw]
    · exact OnePoint.smul_infty_eq_self_iff.2 rfl
  · rintro ⟨g, rfl, hg, h⟩
    have hc : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 h
    have h1 := ((Matrix.isParabolic_iff_of_upperTriangular hc).1 hg).1
    have hd : g 1 1 * g 1 1 = 1 := by
      have := Geodesic.det_eq g
      rwa [hc, mul_zero, sub_zero, h1] at this
    have hn : ∀ p, denom g p = 1 := fun p => by
      have : Complex.normSq (g 1 1) = 1 := by
        have h2 := congrArg Complex.normSq hd
        rw [map_mul, map_one] at h2
        nlinarith [Complex.normSq_nonneg (g 1 1)]
      simp [denom, hc, this]
    refine ⟨g 0 1 * g 1 1, fun p => ⟨?_, ?_⟩⟩
    · have hs : (starRingEnd ℂ) (g 1 1) = g 1 1 := by
        rcases mul_self_eq_one_iff.1 hd with e | e <;> simp [e]
      rw [moebius_apply, smul_z, hn, hc, h1]
      simp [hs]
      linear_combination p.z * hd
    · rw [moebius_apply, smul_t, hn, div_one]

/-- A dilation is no translation. -/
theorem not_isHorizontalTranslation_of_t_ne {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {p : UpperHalfSpace} (h : (γ p).t ≠ p.t) : ¬ IsHorizontalTranslation γ :=
  fun ⟨_, hw⟩ => h (hw p).2

/-- The reflection `z ↦ conj z`, which preserves all heights, is no translation. -/
theorem not_isHorizontalTranslation_reflection : ¬ IsHorizontalTranslation reflection := by
  rintro ⟨w, hw⟩
  have h0 := (hw (mk 0 1 one_pos)).1
  have h1 := (hw (mk Complex.I 1 one_pos)).1
  simp only [reflection_apply_z, mk_z, map_zero, zero_add, Complex.conj_I] at h0 h1
  rw [← h0, add_zero] at h1
  norm_num [Complex.ext_iff] at h1

/-! ### Parabolic isometries with any fixed point -/

/-- In its coordinate the isometry is a translation. -/
theorem cuspTranslation_smul (g : SL(2, ℂ)) (w : ℂ) (p : UpperHalfSpace) :
    cuspTranslation g w (g • p) = g • mk (p.z + w) p.t p.t_pos := by
  change (g * translationMatrix w * g⁻¹) • g • p = _
  rw [smul_smul, inv_mul_cancel_right, mul_smul, ← moebius_apply (translationMatrix w),
    moebius_translationMatrix]
  rfl

/-- Translations in one coordinate compose by adding. -/
theorem cuspTranslation_add (g : SL(2, ℂ)) (v w : ℂ) :
    cuspTranslation g (v + w) = cuspTranslation g v * cuspTranslation g w := by
  refine IsometryEquiv.ext fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  rw [IsometryEquiv.mul_apply, cuspTranslation_smul, cuspTranslation_smul, cuspTranslation_smul]
  simp [add_assoc, add_comm v w]

/-- The isometry makes the point `g ∞` a parabolic fixed point of every group that contains it. -/
theorem isParabolicFixedPoint_of_cuspTranslation_mem (g : SL(2, ℂ)) {w : ℂ} (hw : w ≠ 0)
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : cuspTranslation g w ∈ Γ) :
    IsParabolicFixedPoint Γ (moebiusAtInfinity g ∞) := by
  refine ⟨g * translationMatrix w * g⁻¹, h, ?_, ?_⟩
  · refine (GeneralLinearGroup.isParabolic_conj_iff (SpecialLinearGroup.toGL g)
      (SpecialLinearGroup.toGL (translationMatrix w))).2 ?_
    change (translationMatrix w : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic
    rw [Matrix.isParabolic_iff_of_upperTriangular (by simp [translationMatrix])]
    simp [translationMatrix, hw]
  · have e : moebiusAtInfinity (translationMatrix w) ∞ = ∞ :=
      OnePoint.smul_infty_eq_self_iff.2 rfl
    rw [moebiusAtInfinity] at e
    rw [moebiusAtInfinity, moebiusAtInfinity, smul_smul, ← map_mul, inv_mul_cancel_right, map_mul,
      mul_smul, e]

/-- The horoballs about the fixed point are preserved. -/
theorem image_cuspTranslation_closedHoroball (g : SL(2, ℂ)) (w : ℂ) :
    cuspTranslation g w '' closedHoroball g = closedHoroball g := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨mk (q.z + w) q.t q.t_pos, hq, (cuspTranslation_smul g w q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨_, ⟨mk (q.z - w) q.t q.t_pos, hq, rfl⟩, ?_⟩
    simp only [cuspTranslation_smul, mk_z, mk_t, sub_add_cancel]
    rfl

/-- The parabolic isometry about `0` that the inversion `z ↦ -1 / z` makes of the translation by
one. -/
theorem cuspTranslation_value :
    cuspTranslation inversionMatrix 1 (mk 0 1 one_pos) = mk (-1 / 2) (1 / 2) one_half_pos := by
  have h : inversionMatrix • mk 0 1 one_pos = mk 0 1 one_pos := by
    refine UpperHalfSpace.ext ?_ ?_
    · simp [inversionMatrix_smul_z]
    · simp [inversionMatrix_smul_t]
  conv_lhs => rw [← h]
  rw [cuspTranslation_smul]
  refine UpperHalfSpace.ext ?_ ?_
  · norm_num [inversionMatrix_smul_z]
  · norm_num [inversionMatrix_smul_t]

/-! ### The horospherical distance -/

/-- Along a horosphere about `∞` it is the Euclidean distance divided by the height. -/
theorem horosphericalDist_mk (z w : ℂ) {t : ℝ} (ht : 0 < t) :
    horosphericalDist (mk z t ht) (mk w t ht) = dist z w / t := by
  change 2 * Real.sinh (HalfSpaceAux.rawDist z t w t / 2) = _
  rw [HalfSpaceAux.sinh_half_rawDist, sub_self, zero_pow two_ne_zero, add_zero,
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul_self ht.le, dist_eq_norm]
  field_simp

/-- Two points at the height one over the complex numbers zero and one. -/
theorem horosphericalDist_value :
    horosphericalDist (mk 0 1 one_pos) (mk 1 1 one_pos) = 1 := by
  rw [horosphericalDist_mk]
  simp

/-- Isometries preserve the horospherical distance. -/
theorem horosphericalDist_isometry (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p q : UpperHalfSpace) :
    horosphericalDist (γ p) (γ q) = horosphericalDist p q := by
  rw [horosphericalDist, γ.dist_eq, horosphericalDist]

/-- Any two points lie on a common horosphere. -/
theorem exists_common_horosphere (p q : UpperHalfSpace) :
    ∃ (g : SL(2, ℂ)) (z w : ℂ) (t : ℝ) (ht : 0 < t), p = g • mk z t ht ∧ q = g • mk w t ht := by
  obtain ⟨h, e⟩ : ∃ h : SL(2, ℂ), (h • p).t = (h • q).t := by
    rcases eq_or_ne p.t q.t with e | e
    · exact ⟨1, by rwa [one_smul, one_smul]⟩
    · have hp := p.t_pos
      have hq := q.t_pos
      have hk : (q.t - p.t) * (q.t - p.t)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 e.symm)
      generalize (q.t - p.t)⁻¹ = k at hk
      have hs : Real.sqrt (p.t * q.t * (Complex.normSq (p.z - q.z) * k ^ 2 + 1)) ^ 2 =
          p.t * q.t * (Complex.normSq (p.z - q.z) * k ^ 2 + 1) :=
        Real.sq_sqrt (mul_nonneg (mul_pos hp hq).le
          (add_nonneg (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) zero_le_one))
      generalize Real.sqrt (p.t * q.t * (Complex.normSq (p.z - q.z) * k ^ 2 + 1)) = s at hs
      have hn : ∀ y : ℝ, Complex.normSq (s - y * (p.z - q.z)) =
          s ^ 2 - 2 * s * y * (p.z - q.z).re + y ^ 2 * Complex.normSq (p.z - q.z) := fun y => by
        simp [Complex.normSq_apply]
        ring
      obtain ⟨d, hd⟩ : ∃ d : ℂ, q.z + d = s - (q.t * k : ℝ) * (p.z - q.z) :=
        ⟨_, add_sub_cancel _ _⟩
      have hd' : p.z + d = s - (p.t * k : ℝ) * (p.z - q.z) := by
        have hk' : ((q.t - p.t) * k : ℂ) = 1 := mod_cast hk
        push_cast at hd ⊢
        linear_combination hd - (p.z - q.z) * hk'
      have h1 : p.t * (Complex.normSq (q.z + d) + q.t ^ 2) =
          q.t * (Complex.normSq (p.z + d) + p.t ^ 2) := by
        rw [hd, hd', hn, hn]
        linear_combination (p.t - q.t) * hs
      let h : SL(2, ℂ) := ⟨!![0, -1; 1, d], by simp [det_fin_two]⟩
      refine ⟨h, ?_⟩
      rw [smul_t, smul_t, div_eq_div_iff (denom_pos _ _).ne' (denom_pos _ _).ne']
      simpa [denom, h] using h1
  refine ⟨h⁻¹, (h • p).z, (h • q).z, (h • p).t, (h • p).t_pos, ?_, ?_⟩
  · exact (inv_smul_smul h p).symm
  · exact eq_inv_smul_iff.2 (UpperHalfSpace.ext rfl e.symm)

end Published2.ParabolicTests

end
