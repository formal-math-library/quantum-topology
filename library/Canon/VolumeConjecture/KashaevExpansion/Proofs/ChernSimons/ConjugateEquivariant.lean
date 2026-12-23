/-
Equivariant maps for conjugate actions.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Reversal

/-!
# Equivariant maps for conjugate actions

A map `g : H³ → SL(2, ℂ)` moved by the conjugate of a representation by an isometry `h` gives one
moved by the representation itself: `A g` when `h` is `moebius A⁻¹`, its entrywise conjugate when
`h` is `moebius A⁻¹` after the reflection.  Over every region the real part of the Chern–Simons
integral is the same, so a reflection needs not be excluded.

## Main results

* `VolumeConjecture.Expansion.exists_map_conj`
-/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

/-- The entries of `A g`. -/
theorem gaugeEntries_const_mul (A : SL(2, ℂ)) (g : UpperHalfSpace → SL(2, ℂ)) :
    gaugeEntries (fun p => A * g p) = mulLeftEntries A ∘ gaugeEntries g := by
  funext x
  by_cases hx : 0 < x.2
  · simp only [gaugeEntries, Function.comp_apply, dif_pos hx]
    rfl
  · simp only [gaugeEntries, Function.comp_apply, dif_neg hx]
    exact (map_zero _).symm

/-- The density does not change on multiplication from the left by a constant. -/
theorem chernSimonsDensity_const_mul (A : SL(2, ℂ)) (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) :
    chernSimonsDensity (fun p => A * g p) x = chernSimonsDensity g x := by
  rw [chernSimonsDensity_eq_det_mul A (ContinuousLinearMap.id ℝ (ℂ × ℝ))
    (congrFun (gaugeEntries_const_mul A g) x) fun v => by
      rw [gaugeEntries_const_mul, ContinuousLinearEquiv.comp_fderiv]; rfl]
  simp [ContinuousLinearMap.det]

/-- **Conjugation by an isometry.**  It is that by a matrix, followed by the entrywise conjugation
when it reverses the orientation; the matrix and the conjugation keep the real parts of the
integrals. -/
theorem exists_map_conj (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ (A : SL(2, ℂ)) (τ : ℂ →+* ℂ), (τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) ∧
      (∀ M, moebius (SpecialLinearGroup.map τ (A * M * A⁻¹)) = h⁻¹ * moebius M * h) ∧
      ∀ g : UpperHalfSpace → SL(2, ℂ), ContDiffOn ℝ ∞ (gaugeEntries g) {y | 0 < y.2} →
        ContDiffOn ℝ ∞ (gaugeEntries fun p => SpecialLinearGroup.map τ (A * g p)) {y | 0 < y.2} ∧
        ∀ F, (chernSimonsIntegral (fun p => SpecialLinearGroup.map τ (A * g p)) F).re =
          (chernSimonsIntegral g F).re := by
  obtain ⟨A, hh⟩ := exists_moebius_eq_or_eq_mul_reflection h
  have hdA : ∀ {g : UpperHalfSpace → SL(2, ℂ)}, ContDiffOn ℝ ∞ (gaugeEntries g) {y | 0 < y.2} →
      ContDiffOn ℝ ∞ (gaugeEntries fun p => A⁻¹ * g p) {y | 0 < y.2} := fun hg => by
    rw [gaugeEntries_const_mul]
    exact (mulLeftEntries A⁻¹).contDiff.comp_contDiffOn hg
  have hre : ∀ (g : UpperHalfSpace → SL(2, ℂ)) F,
      (chernSimonsIntegral (fun p => A⁻¹ * g p) F).re = (chernSimonsIntegral g F).re :=
    fun g F => by simp only [chernSimonsIntegral, chernSimonsDensity_const_mul]
  rcases hh with rfl | rfl
  · have hid : ∀ M : SL(2, ℂ), SpecialLinearGroup.map (RingHom.id ℂ) M = M := fun M =>
      Subtype.ext (by simp)
    refine ⟨A⁻¹, RingHom.id ℂ, .inl rfl, fun M => ?_, fun g hg => ?_⟩
    · simp only [hid, map_mul, map_inv, inv_inv]
    · simp only [hid]
      exact ⟨hdA hg, hre g⟩
  · refine ⟨A⁻¹, starRingEnd ℂ, .inr rfl, fun M => ?_, fun g hg => ⟨?_, fun F => ?_⟩⟩
    · rw [← reflection_mul_moebius_mul_reflection]
      simp only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, reflection_inv, mul_assoc]
    · rw [gaugeEntries_map_conj]
      exact conjMatrixEntries.contDiff.comp_contDiffOn (hdA hg)
    · rw [← hre g F, chernSimonsIntegral, chernSimonsIntegral]
      simp only [chernSimonsDensity_conj]
      rw [integral_conj, Complex.conj_re]

end VolumeConjecture.Expansion

end
