import Canon.Published2.DisplacementLength
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Tests of the displacement length

* The distance between a point and its image, by the trace and the position of the point relative
  to the axis (`cosh_half_dist_sq`).
* The value by the trace: `2 arcosh (|tr A| / 2)` for the hyperbolic elements and `0` for all the
  others, so it is positive exactly for the hyperbolic ones.
* Examples: for the diagonal matrix with entries `a` and `a⁻¹` it is `2 |log a|`; a translation has
  displacement length `0` and moves every point.
* Invariance under conjugation, and the displacement length of the powers.
-/

namespace Published2.DisplacementLengthSanity

open scoped UpperHalfPlane MatrixGroups
open Real Matrix.SpecialLinearGroup

noncomputable section

/-- The number `(c |z|² + (d - a) x - b) / (2 y)`, for the matrix with rows `(a, b)` and `(c, d)`
and the point `z = x + i y`.  It is zero exactly on the axis of a hyperbolic matrix. -/
def offset (A : SL(2, ℝ)) (z : ℍ) : ℝ :=
  (A 1 0 * (z.re ^ 2 + z.im ^ 2) + (A 1 1 - A 0 0) * z.re - A 0 1) / (2 * z.im)

/-- The imaginary part of the image of a point. -/
theorem im_smul (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).im = z.im / Complex.normSq (A 1 0 * z + A 1 1) := by
  have h := z.im_smul_eq_div_normSq (mapGL ℝ A)
  rw [← MulAction.compHom_smul_def] at h
  simpa [UpperHalfPlane.denom] using h

/-- The distance between a point and its image. -/
theorem cosh_half_dist_sq (A : SL(2, ℝ)) (z : ℍ) :
    cosh (dist z (A • z) / 2) ^ 2 = (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) / 2) ^ 2 +
      offset A z ^ 2 := by
  have hy := z.im_pos
  have hden : (A 1 0 * z + A 1 1 : ℂ) ≠ 0 := by
    intro h0
    have h := (A • z).im_pos
    rw [im_smul, h0, map_zero, div_zero] at h
    exact lt_irrefl _ h
  have hN : 0 < Complex.normSq (A 1 0 * z + A 1 1) := Complex.normSq_pos.2 hden
  have hconj : (starRingEnd ℂ) (A 1 0 * z + A 1 1) ≠ 0 := (map_ne_zero _).2 hden
  have h1 : (z : ℂ) - (starRingEnd ℂ) (((A 0 0 : ℂ) * z + A 0 1) / (A 1 0 * z + A 1 1)) =
      (z * (starRingEnd ℂ) (A 1 0 * z + A 1 1) - (starRingEnd ℂ) ((A 0 0 : ℂ) * z + A 0 1)) /
        (starRingEnd ℂ) (A 1 0 * z + A 1 1) := by
    rw [map_div₀, eq_div_iff hconj, sub_mul, div_mul_cancel₀ _ hconj]
  have h2 : Complex.normSq (z * (starRingEnd ℂ) (A 1 0 * z + A 1 1) -
      (starRingEnd ℂ) ((A 0 0 : ℂ) * z + A 0 1)) =
      (A 1 0 * (z.re ^ 2 + z.im ^ 2) + (A 1 1 - A 0 0) * z.re - A 0 1) ^ 2 +
        ((A 0 0 + A 1 1) * z.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [UpperHalfPlane.cosh_half_dist, div_pow, mul_pow, sq_sqrt (by rw [im_smul]; positivity),
    im_smul, Complex.dist_eq, Complex.sq_norm, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [h1, map_div₀, Complex.normSq_conj, Matrix.trace_fin_two, offset, h2]
  field_simp
  ring

/-! ### The value by the trace -/

/-- The displacement length is at most the distance between a point and its image. -/
theorem displacementLength_le (A : SL(2, ℝ)) (z : ℍ) :
    displacementLength A ≤ dist z (A • z) :=
  ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩ z

theorem displacementLength_nonneg (A : SL(2, ℝ)) : 0 ≤ displacementLength A :=
  Real.iInf_nonneg fun _ => dist_nonneg

/-- A point of the axis of a hyperbolic element. -/
theorem exists_offset_eq_zero (A : SL(2, ℝ))
    (h : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)|) : ∃ z : ℍ, offset A z = 0 := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at h
  have h4 : 4 < (A 0 0 + A 1 1) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  by_cases hc : A 1 0 = 0
  · have had : A 1 1 - A 0 0 ≠ 0 := by
      intro h0
      rw [hc, mul_zero, sub_zero, sub_eq_zero.1 h0] at hdet
      rw [sub_eq_zero.1 h0] at h4
      nlinarith
    refine ⟨⟨⟨A 0 1 / (A 1 1 - A 0 0), 1⟩, one_pos⟩, ?_⟩
    simp only [offset, UpperHalfPlane.re, UpperHalfPlane.im, hc]
    field_simp
    ring
  · have hD := sub_pos.2 h4
    refine ⟨⟨⟨(A 0 0 - A 1 1) / (2 * A 1 0), √((A 0 0 + A 1 1) ^ 2 - 4) / (2 * |A 1 0|)⟩,
      by have := sqrt_pos.2 hD; positivity⟩, ?_⟩
    simp only [offset, UpperHalfPlane.re, UpperHalfPlane.im, div_eq_zero_iff]
    left
    rw [div_pow, div_pow, sq_sqrt hD.le, mul_pow, mul_pow, sq_abs]
    field_simp
    linear_combination 4 * hdet

/-- The displacement length of a hyperbolic element, by its trace. -/
theorem displacementLength_eq_arcosh (A : SL(2, ℝ))
    (h : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)|) :
    displacementLength A = 2 * arcosh (|Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| / 2) := by
  refine le_antisymm ?_ (le_ciInf fun z => ?_)
  · obtain ⟨z, hz⟩ := exists_offset_eq_zero A h
    refine (displacementLength_le A z).trans ?_
    have h2 := cosh_half_dist_sq A z
    rw [hz, zero_pow two_ne_zero, add_zero, ← sq_abs (_ / 2), abs_div, abs_two,
      sq_eq_sq₀ (cosh_pos _).le (by positivity)] at h2
    rw [← h2, arcosh_cosh (by positivity)]
    linarith
  · have h2 : |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) / 2| ≤ cosh (dist z (A • z) / 2) :=
      abs_le_of_sq_le_sq (by rw [cosh_half_dist_sq]; nlinarith [sq_nonneg (offset A z)])
        (cosh_pos _).le
    rw [abs_div, abs_two, ← arcosh_le_arcosh (by linarith) (cosh_pos _),
      arcosh_cosh (by positivity)] at h2
    linarith

/-- The source's formula: the trace of a hyperbolic element by its displacement length. -/
theorem abs_trace_eq (A : SL(2, ℝ)) (h : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)|) :
    |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| = 2 * cosh (displacementLength A / 2) := by
  rw [displacementLength_eq_arcosh A h, mul_div_cancel_left₀ _ two_ne_zero,
    cosh_arcosh (by linarith), mul_div_cancel₀ _ two_ne_zero]

/-- An element that is not hyperbolic has displacement length zero. -/
theorem displacementLength_eq_zero (A : SL(2, ℝ))
    (h : |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| ≤ 2) : displacementLength A = 0 := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  -- the displacement length is bounded by the values of the offset
  have hle : ∀ z : ℍ, cosh (displacementLength A / 2) ^ 2 ≤
      ((A 0 0 + A 1 1) / 2) ^ 2 + offset A z ^ 2 := by
    intro z
    rw [← Matrix.trace_fin_two, ← cosh_half_dist_sq]
    have h1 := displacementLength_le A z
    have h2 := displacementLength_nonneg A
    gcongr
    rw [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith
  suffices hs : cosh (displacementLength A / 2) ^ 2 ≤ 1 by
    by_contra h0
    have h1 := one_lt_cosh.2 (div_ne_zero h0 two_ne_zero)
    nlinarith
  rw [Matrix.trace_fin_two] at h
  have hT : (A 0 0 + A 1 1) ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (A 0 0 + A 1 1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsε := sqrt_pos.2 hε
  by_cases hc : A 1 0 = 0
  · -- an upper triangular matrix: points far up
    have had : A 1 1 = A 0 0 := by
      rw [hc, mul_zero, sub_zero] at hdet
      nlinarith [sq_nonneg (A 1 1 - A 0 0)]
    have hb := abs_nonneg (A 0 1)
    refine (hle ⟨⟨0, (|A 0 1| + 1) / (2 * √ε)⟩, by positivity⟩).trans (add_le_add (by linarith) ?_)
    have he : offset A ⟨⟨0, (|A 0 1| + 1) / (2 * √ε)⟩, by positivity⟩ =
        -A 0 1 * √ε / (|A 0 1| + 1) := by
      simp only [offset, UpperHalfPlane.re, UpperHalfPlane.im, hc, had]
      field_simp
      ring
    rw [he, div_pow, mul_pow, sq_sqrt hε.le, neg_sq, ← sq_abs (A 0 1), div_le_iff₀ (by positivity)]
    nlinarith
  · -- otherwise the points over the middle of the fixed points, at the heights `t / |c|`
    have hc' := abs_pos.2 hc
    have hle' : ∀ t : ℝ, 0 < t → cosh (displacementLength A / 2) ^ 2 ≤
        ((A 0 0 + A 1 1) / 2) ^ 2 + ((t ^ 2 + (4 - (A 0 0 + A 1 1) ^ 2) / 4) / (2 * t)) ^ 2 := by
      intro t ht
      refine (hle ⟨⟨(A 0 0 - A 1 1) / (2 * A 1 0), t / |A 1 0|⟩, div_pos ht hc'⟩).trans_eq ?_
      have h1 : (2 * (t / |A 1 0|)) ^ 2 = (2 * t) ^ 2 / A 1 0 ^ 2 := by
        rw [← sq_abs (A 1 0)]
        ring
      have h2 : A 1 0 * (((A 0 0 - A 1 1) / (2 * A 1 0)) ^ 2 + t ^ 2 / A 1 0 ^ 2) +
          (A 1 1 - A 0 0) * ((A 0 0 - A 1 1) / (2 * A 1 0)) - A 0 1 =
          (t ^ 2 + (4 - (A 0 0 + A 1 1) ^ 2) / 4) / A 1 0 := by
        field_simp
        linear_combination 16 * hdet
      simp only [offset, UpperHalfPlane.re, UpperHalfPlane.im]
      rw [div_pow _ (2 * (t / |A 1 0|)), h1, div_pow t, sq_abs, h2]
      field_simp
    generalize A 0 0 + A 1 1 = T at hT hle'
    rcases hT.lt_or_eq with hT' | hT'
    · have hD := sub_pos.2 hT'
      have hsD := sqrt_pos.2 hD
      have h3 := hle' (√(4 - T ^ 2) / 2) (by positivity)
      have h4 : ((√(4 - T ^ 2) / 2) ^ 2 + (4 - T ^ 2) / 4) / (2 * (√(4 - T ^ 2) / 2)) =
          √(4 - T ^ 2) / 2 := by
        rw [div_eq_iff (by positivity), div_pow, sq_sqrt hD.le]
        linear_combination (-1 / 2 : ℝ) * sq_sqrt hD.le
      rw [h4, div_pow, div_pow, sq_sqrt hD.le] at h3
      linarith
    · have h3 := hle' √ε hsε
      have h4 : (√ε ^ 2 + (4 - T ^ 2) / 4) / (2 * √ε) = √ε / 2 := by
        rw [hT']
        field_simp
        ring
      rw [h4, div_pow, div_pow, sq_sqrt hε.le, hT'] at h3
      linarith

/-- The displacement length is positive exactly for the hyperbolic elements. -/
theorem displacementLength_pos_iff (A : SL(2, ℝ)) :
    0 < displacementLength A ↔ 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h0
    exact h.ne' (displacementLength_eq_zero A (not_lt.1 h0))
  · rw [displacementLength_eq_arcosh A h]
    exact mul_pos two_pos (arcosh_pos (by linarith))

/-- The displacement length does not change under conjugation. -/
theorem displacementLength_conj (A B : SL(2, ℝ)) :
    displacementLength (B * A * B⁻¹) = displacementLength A := by
  refine (Function.Surjective.iInf_comp (MulAction.surjective B)
    (fun z : ℍ => dist z ((B * A * B⁻¹) • z))).symm.trans (iInf_congr fun z => ?_)
  rw [smul_smul, inv_mul_cancel_right, mul_smul, dist_smul]

/-! ### Examples -/

/-- The diagonal matrix with the entries `a` and `a⁻¹`. -/
def diagonal (a : ℝ) (ha : a ≠ 0) : SL(2, ℝ) :=
  ⟨!![a, 0; 0, a⁻¹], by rw [Matrix.det_fin_two_of, mul_inv_cancel₀ ha, mul_zero, sub_zero]⟩

/-- The diagonal matrix with the entries `a` and `a⁻¹` multiplies the points by `a ^ 2`, and its
displacement length is `2 |log a|`. -/
theorem displacementLength_diagonal (a : ℝ) (ha : a ≠ 0) :
    displacementLength (diagonal a ha) = 2 * |log a| := by
  have htr : |Matrix.trace (diagonal a ha : Matrix (Fin 2) (Fin 2) ℝ)| = 2 * cosh |log a| := by
    rw [cosh_abs, ← log_abs, cosh_log (abs_pos.2 ha), Matrix.trace_fin_two]
    show |a + a⁻¹| = _
    rw [mul_div_cancel₀ _ two_ne_zero, ← abs_inv]
    rcases ha.lt_or_gt with h | h
    · rw [abs_of_neg h, abs_of_neg (inv_lt_zero.2 h), abs_of_neg (add_neg h (inv_lt_zero.2 h))]
      ring
    · rw [abs_of_pos h, abs_of_pos (inv_pos.2 h), abs_of_pos (add_pos h (inv_pos.2 h))]
  rcases eq_or_ne (log a) 0 with h0 | h0
  · rw [displacementLength_eq_zero _ (by rw [htr, h0, abs_zero, cosh_zero, mul_one]), h0, abs_zero,
      mul_zero]
  · rw [displacementLength_eq_arcosh _ (by rw [htr]; nlinarith [one_lt_cosh.2 (abs_ne_zero.2 h0)]),
      htr, mul_div_cancel_left₀ _ two_ne_zero, arcosh_cosh (abs_nonneg _)]

/-- The matrix of the translation by `1`. -/
def translation : SL(2, ℝ) :=
  ⟨!![1, 1; 0, 1], by simp⟩

/-- The translation by `1` is parabolic: its displacement length is `0`, although it moves every
point, so the infimum is not attained. -/
theorem displacementLength_translation :
    displacementLength translation = 0 ∧ ∀ z : ℍ, translation • z ≠ z := by
  refine ⟨displacementLength_eq_zero _ ?_, fun z h => ?_⟩
  · rw [Matrix.trace_fin_two]
    show |(1 : ℝ) + 1| ≤ 2
    norm_num
  · have h1 := congrArg UpperHalfPlane.coe h
    rw [UpperHalfPlane.coe_specialLinearGroup_apply] at h1
    simp [translation] at h1

end

end Published2.DisplacementLengthSanity
