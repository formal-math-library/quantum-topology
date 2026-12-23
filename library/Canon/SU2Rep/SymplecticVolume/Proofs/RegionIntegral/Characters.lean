/-
Integrals of the characters of SU(2).
-/
import Canon.Lemmas.WittenVolume.SU2Orbits
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.ApproxUnit

/-!
# The characters of `SU(2)`

The character on binary forms of degree `j` is real, central and at most `j + 1`. The integrals
which evaluate a gluing are those of a conjugate in a product, of a central function against a
translate, and of the trace against two characters.

## Main definitions and statements

* `ConjectureProofs.SymplecticVolume.irrepChar`: the character.
* `ConjectureProofs.SymplecticVolume.integral_irrepChar_conj_mul`: a conjugate in a product.
* `ConjectureProofs.SymplecticVolume.integral_trace_mul_irrepChar_mul_irrepChar`: two characters
  against the trace.
-/

open Matrix MeasureTheory WittenVolume SU2Rep

noncomputable section

namespace ConjectureProofs.SymplecticVolume

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2

/-- The character of the representation on binary forms of degree `j`. -/
def irrepChar (j : ℕ) (z : (specialUnitaryGroup (Fin 2) ℂ)) : ℝ := (binaryForms j z).trace.re

/-- The trivial character. -/
@[simp] theorem irrepChar_zero (z : (specialUnitaryGroup (Fin 2) ℂ)) : irrepChar 0 z = 1 := by
  simp [irrepChar, binaryForms, formMatrix, formPoly, Matrix.trace]

/-- The character on linear forms is the trace. -/
theorem irrepChar_one_left (z : (specialUnitaryGroup (Fin 2) ℂ)) :
    irrepChar 1 z = z.1.trace.re := by
  simp [irrepChar, binaryForms, formMatrix, formPoly, Matrix.trace, Fin.sum_univ_two,
    Polynomial.coeff_C, Polynomial.coeff_X, add_comm]

/-- The characters are real. -/
theorem trace_binaryForms_eq (j : ℕ) (z : (specialUnitaryGroup (Fin 2) ℂ)) :
    (binaryForms j z).trace = (irrepChar j z : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  induction j using Nat.twoStepInduction with
  | zero => simp [binaryForms, formMatrix, formPoly, Matrix.trace]
  | one =>
    have : (binaryForms 1 z).trace = z.1.trace := by
      simp [binaryForms, formMatrix, formPoly, Matrix.trace, Fin.sum_univ_two,
        Polynomial.coeff_C, Polynomial.coeff_X, add_comm]
    rw [this, SU2Rep.trace_su2, Complex.conj_ofReal]
  | more j h₀ h₁ =>
    rw [eq_sub_of_add_eq (trace_mul_trace_binaryForms j z).symm, map_sub, map_mul, h₀, h₁,
      SU2Rep.trace_su2, Complex.conj_ofReal]

/-- The trace times a character. -/
theorem trace_mul_irrepChar (j : ℕ) (z : (specialUnitaryGroup (Fin 2) ℂ)) :
    z.1.trace.re * irrepChar (j + 1) z = irrepChar (j + 2) z + irrepChar j z := by
  have h := congrArg Complex.re (trace_mul_trace_binaryForms j z)
  simpa [trace_binaryForms_eq, SU2Rep.trace_su2] using h

/-- The characters are continuous. -/
@[fun_prop]
theorem continuous_irrepChar (j : ℕ) : Continuous (irrepChar j) :=
  Complex.continuous_re.comp (continuous_binaryForms j).matrix_trace

/-- The characters are central. -/
theorem irrepChar_conj (j : ℕ) (k z : (specialUnitaryGroup (Fin 2) ℂ)) :
    irrepChar j (k * z * k⁻¹) = irrepChar j z := by
  rw [irrepChar, irrepChar, map_mul, Matrix.trace_mul_comm, ← map_mul, ← mul_assoc,
    inv_mul_cancel, one_mul]

/-- The characters are unchanged by inversion. -/
@[simp] theorem irrepChar_inv (j : ℕ) (z : (specialUnitaryGroup (Fin 2) ℂ)) :
    irrepChar j z⁻¹ = irrepChar j z :=
  apply_inv_of_conj (irrepChar_conj j) z

/-- The value at the identity is the degree. -/
@[simp] theorem irrepChar_apply_one (j : ℕ) : irrepChar j 1 = (j : ℝ) + 1 := by
  simp [irrepChar]

/-- The characters are at most the degree. -/
theorem abs_irrepChar_le (j : ℕ) (z : (specialUnitaryGroup (Fin 2) ℂ)) :
    |irrepChar j z| ≤ (j : ℝ) + 1 :=
  (Complex.abs_re_le_norm _).trans
    ((norm_trace_le (continuous_binaryForms j) z).trans_eq (by push_cast; rfl))

/-- The trace is at most two. -/
theorem abs_re_trace_le (z : (specialUnitaryGroup (Fin 2) ℂ)) : |z.1.trace.re| ≤ 2 := by
  rw [← irrepChar_one_left]
  simpa [one_add_one_eq_two] using abs_irrepChar_le 1 z

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- The characters are orthonormal. -/
theorem integral_irrepChar_mul_irrepChar (i j : ℕ) :
    ∫ z, irrepChar i z * irrepChar j z ∂μ = if i = j then 1 else 0 := by
  have h : ((∫ z, irrepChar i z * irrepChar j z ∂μ : ℝ) : ℂ) =
      ∫ z, (binaryForms i z).trace * (binaryForms j z⁻¹).trace ∂μ := by
    rw [← integral_complex_ofReal]
    simp [trace_binaryForms_eq]
  refine Complex.ofReal_injective (h.trans ?_)
  split_ifs with hij
  · subst hij
    simpa using (matrixIrrep_binaryForms i).integral_trace_mul_trace_inv μ
  · simpa using (matrixIrrep_binaryForms i).integral_trace_mul_trace_inv_eq_zero μ
      (matrixIrrep_binaryForms j) fun M hM hb => hij (by
        simpa using (AreEquivalent.degree_eq (π := binaryForms i) (σ := binaryForms j)
          ⟨M, hM, hb⟩))

/-- **A conjugate in a product**, averaged over the conjugations, separates. -/
theorem integral_irrepChar_conj_mul (j : ℕ) (X R : (specialUnitaryGroup (Fin 2) ℂ)) :
    ∫ u, irrepChar j (u * X * u⁻¹ * R) ∂μ = irrepChar j X * irrepChar j R / ((j : ℝ) + 1) := by
  have hπ := matrixIrrep_binaryForms j
  have hc : Continuous fun u => binaryForms j u * binaryForms j X * binaryForms j u⁻¹ :=
    (hπ.continuous.matrix_mul continuous_const).matrix_mul (hπ.continuous.comp continuous_inv)
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal]
  simp only [← trace_binaryForms_eq, map_mul]
  rw [← trace_matrixAvg μ _ fun i => integrable_entry μ (hc.matrix_mul continuous_const) i i,
    matrixAvg_mul_const μ _ _ (integrable_entry μ hc), hπ.matrixAvg_conj μ, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, trace_binaryForms_eq, trace_binaryForms_eq, smul_eq_mul]
  push_cast
  ring

/-- A central function against a translated character is a multiple of the character. -/
theorem integral_mul_irrepChar_mul {ψ : (specialUnitaryGroup (Fin 2) ℂ) → ℝ} (hψ : Continuous ψ)
    (hcen : ∀ k z, ψ (k * z * k⁻¹) = ψ z) (j : ℕ) (R : (specialUnitaryGroup (Fin 2) ℂ)) :
    ∫ w, ψ w * irrepChar j (w * R) ∂μ =
      (∫ w, ψ w * irrepChar j w ∂μ) * irrepChar j R / ((j : ℝ) + 1) := by
  have hconj : ∀ k, ∫ w, ψ w * irrepChar j (k * w * k⁻¹ * R) ∂μ =
      ∫ w, ψ w * irrepChar j (w * R) ∂μ := fun k => by
    have hk := measurePreserving_translate μ k k⁻¹ true
    simp only [cond_true] at hk
    conv_rhs => rw [← hk.map_eq]
    rw [integral_map hk.measurable.aemeasurable (by fun_prop)]
    simp [hcen]
  have hint : Integrable (Function.uncurry fun k w => ψ w * irrepChar j (k * w * k⁻¹ * R))
      (μ.prod μ) :=
    Continuous.integrable_of_hasCompactSupport
      (by unfold Function.uncurry; fun_prop) (HasCompactSupport.of_compactSpace _)
  calc ∫ w, ψ w * irrepChar j (w * R) ∂μ
      = ∫ k, ∫ w, ψ w * irrepChar j (k * w * k⁻¹ * R) ∂μ ∂μ := by simp [hconj]
    _ = ∫ w, ψ w * irrepChar j w * (irrepChar j R / ((j : ℝ) + 1)) ∂μ := by
        rw [integral_integral_swap hint]
        refine integral_congr_ae (.of_forall fun w => ?_)
        simp only [integral_const_mul, integral_irrepChar_conj_mul]
        ring
    _ = _ := by rw [integral_mul_const, mul_div_assoc]

/-- **Two characters against the trace**: one if their degrees differ by one. -/
theorem integral_trace_mul_irrepChar_mul_irrepChar (i j : ℕ) :
    ∫ z, z.1.trace.re * irrepChar i z * irrepChar j z ∂μ =
      if |(i : ℤ) - j| = 1 then 1 else 0 := by
  rcases i with _ | k
  · simp only [irrepChar_zero, mul_one, ← irrepChar_one_left, integral_irrepChar_mul_irrepChar]
    refine if_congr ?_ rfl rfl
    rw [abs_eq zero_le_one]
    omega
  · simp only [trace_mul_irrepChar, add_mul]
    rw [integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)),
      integral_irrepChar_mul_irrepChar, integral_irrepChar_mul_irrepChar]
    have h : |((k + 1 : ℕ) : ℤ) - j| = 1 ↔ k + 2 = j ∨ k = j := by
      rw [abs_eq zero_le_one]
      omega
    simp only [h]
    split_ifs <;> first | omega | norm_num

end ConjectureProofs.SymplecticVolume
