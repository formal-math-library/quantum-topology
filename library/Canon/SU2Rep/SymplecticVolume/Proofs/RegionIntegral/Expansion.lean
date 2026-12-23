/-
The expansion of a convolution square in the characters of SU(2).
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Characters
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The expansion of a convolution square

The characters of `SU(2)` separate the continuous central functions, and the squares of the
integrals of such a function against them are summable. So the convolution of the function with
itself is the absolutely convergent series of the characters with these squares over the degrees
as coefficients.

## Main statements

* `ConjectureProofs.SymplecticVolume.eq_zero_of_integral_mul_irrepChar`: completeness.
* `ConjectureProofs.SymplecticVolume.summable_sq_integral_mul_irrepChar`: Bessel's inequality.
* `ConjectureProofs.SymplecticVolume.hasSum_convUnit`: the expansion.
-/

open Matrix MeasureTheory WittenVolume SU2Rep Polynomial

noncomputable section

namespace ConjectureProofs.SymplecticVolume

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {f : (specialUnitaryGroup (Fin 2) ℂ) → ℝ}
  (hf : Continuous f)
  (hcen : ∀ k z, f (k * z * k⁻¹) = f z)

omit [μ.IsHaarMeasure] in
/-- Continuous functions are integrable. -/
theorem integrable_su2 {u : (specialUnitaryGroup (Fin 2) ℂ) → ℝ} (hu : Continuous u) :
    Integrable u μ :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hf in
omit [μ.IsHaarMeasure] in
/-- A function orthogonal to the characters is orthogonal to their products with powers of the
trace. -/
theorem integral_mul_pow_trace_mul_irrepChar (h : ∀ j, ∫ z, f z * irrepChar j z ∂μ = 0) :
    ∀ k j : ℕ, ∫ z, f z * (z.1.trace.re ^ k * irrepChar j z) ∂μ = 0 := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hstep : ∀ (j : ℕ) z, f z * (z.1.trace.re ^ (k + 1) * irrepChar (j + 1) z) =
        f z * (z.1.trace.re ^ k * irrepChar (j + 2) z) +
          f z * (z.1.trace.re ^ k * irrepChar j z) := fun j z => by
      linear_combination (f z * z.1.trace.re ^ k) * trace_mul_irrepChar j z
    rintro (_ | j)
    · simpa [pow_succ, ← irrepChar_one_left] using ih 1
    · simp only [hstep]
      rw [integral_add (integrable_su2 (by fun_prop)) (integrable_su2 (by fun_prop)), ih, ih,
        add_zero]

include hf hcen in
/-- **The characters separate** the continuous central functions. -/
theorem eq_zero_of_integral_mul_irrepChar (h : ∀ j, ∫ z, f z * irrepChar j z ∂μ = 0)
    (z : (specialUnitaryGroup (Fin 2) ℂ)) :
    f z = 0 := by
  obtain ⟨F, hF, hfF⟩ := exists_comp_trace hf hcen
  obtain ⟨B, hB⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨1, rfl⟩)
  have hp : ∀ p : ℝ[X], ∫ y, f y * p.eval y.1.trace.re ∂μ = 0 := fun p => by
    simp only [eval_eq_sum_range, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_su2 (by fun_prop)]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_left_comm (f _), integral_const_mul]
    simpa using Or.inr (integral_mul_pow_trace_mul_irrepChar hf h i 0)
  have hsq : ∫ y, f y ^ 2 ∂μ ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨p, hpF⟩ := exists_polynomial_near_of_continuousOn (-2) 2 F hF.continuousOn
      (ε / (B + 1)) (by positivity)
    have hcp : Continuous fun y : (specialUnitaryGroup (Fin 2) ℂ) =>
        f y * p.eval y.1.trace.re := by fun_prop
    have hf2 : Continuous fun y : (specialUnitaryGroup (Fin 2) ℂ) => f y ^ 2 := hf.pow 2
    calc ∫ y, f y ^ 2 ∂μ = ∫ y, (f y ^ 2 - f y * p.eval y.1.trace.re) ∂μ := by
          rw [integral_sub (integrable_su2 hf2) (integrable_su2 hcp), hp, sub_zero]
      _ ≤ ∫ _y, B * (ε / (B + 1)) ∂μ := by
        refine integral_mono (integrable_su2 (hf2.sub hcp)) (integrable_const _)
          fun y => ?_
        have hy := abs_re_trace_le y
        rw [sq, ← mul_sub]
        refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
        refine mul_le_mul ?_ ?_ (abs_nonneg _) hB0
        · simpa using hB _ ⟨y, rfl⟩
        · rw [abs_sub_comm, hfF y]
          exact (hpF _ (abs_le.1 hy)).le
      _ ≤ 0 + ε := by
        rw [integral_const, probReal_univ, one_smul, zero_add, mul_div_assoc',
          div_le_iff₀ (by positivity)]
        nlinarith
  by_contra hz
  exact hsq.not_gt ((hf.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun y => sq_nonneg _) (x := z) (pow_ne_zero _ hz))

include hf in
/-- **Bessel's inequality** for the characters. -/
theorem summable_sq_integral_mul_irrepChar :
    Summable fun j => (∫ z, f z * irrepChar j z ∂μ) ^ 2 := by
  classical
  refine summable_of_sum_le (c := ∫ z, f z ^ 2 ∂μ) (fun j => sq_nonneg _) fun s => ?_
  set a := fun j => ∫ z, f z * irrepChar j z ∂μ
  set P := fun z => ∑ j ∈ s, a j * irrepChar j z
  have hP : Continuous P := by fun_prop
  have h₁ : ∫ z, f z * P z ∂μ = ∑ j ∈ s, a j ^ 2 := by
    simp only [P, Finset.mul_sum, mul_left_comm (f _)]
    rw [integral_finsetSum _ fun j _ => integrable_su2 (by fun_prop)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, sq]
  have h₂ : ∫ z, P z * P z ∂μ = ∑ j ∈ s, a j ^ 2 := by
    simp only [P, Finset.mul_sum, mul_left_comm _ (a _)]
    rw [integral_finsetSum _ fun j _ => integrable_su2 (by fun_prop)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [integral_const_mul, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => integrable_su2 (by fun_prop)]
    simp [integral_const_mul, integral_irrepChar_mul_irrepChar, hj, sq]
  have h := integral_nonneg (μ := μ) (f := fun z => (f z - P z) * (f z - P z)) fun z =>
    mul_self_nonneg (f z - P z)
  simp only [show ∀ z, (f z - P z) * (f z - P z) = f z ^ 2 - 2 * (f z * P z) + P z * P z
    from fun z => by ring] at h
  rw [integral_add (integrable_su2 (by fun_prop)) (integrable_su2 (by fun_prop)),
    integral_sub (integrable_su2 (by fun_prop)) (integrable_su2 (by fun_prop)),
    integral_const_mul, h₁, h₂] at h
  linarith

include hf hcen in
/-- The integrals of a convolution square against the characters. -/
theorem integral_convUnit_mul_irrepChar (j : ℕ) :
    ∫ m, convUnit μ f f m * irrepChar j m ∂μ =
      (∫ z, f z * irrepChar j z ∂μ) ^ 2 / ((j : ℝ) + 1) := by
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  simp only [convUnit, ← integral_mul_const]
  rw [integral_integral_swap (Continuous.integrable_of_hasCompactSupport
    (by unfold Function.uncurry; fun_prop) (HasCompactSupport.of_compactSpace _))]
  have h : ∀ z, ∫ m, f z * f (m * z⁻¹) * irrepChar j m ∂μ =
      f z * irrepChar j z * ((∫ w, f w * irrepChar j w ∂μ) / ((j : ℝ) + 1)) := fun z => by
    rw [← integral_mul_right_eq_self _ z]
    simp only [mul_inv_cancel_right]
    simp only [mul_assoc, integral_const_mul, integral_mul_irrepChar_mul μ hf hcen]
    ring
  simp only [h]
  rw [integral_mul_const, sq, mul_div_assoc]

omit [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
/-- A summand of the expansion is at most the square of the integral. -/
theorem abs_coeff_mul_irrepChar_le (j : ℕ) (z : (specialUnitaryGroup (Fin 2) ℂ)) :
    |(∫ y, f y * irrepChar j y ∂μ) ^ 2 / ((j : ℝ) + 1) * irrepChar j z| ≤
      (∫ y, f y * irrepChar j y ∂μ) ^ 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [abs_mul, abs_div, abs_of_pos hj, abs_sq, div_mul_eq_mul_div, div_le_iff₀ hj]
  exact mul_le_mul_of_nonneg_left (abs_irrepChar_le j z) (sq_nonneg _)

include hf hcen in
/-- **The expansion of a convolution square** in the characters. -/
theorem hasSum_convUnit (m : (specialUnitaryGroup (Fin 2) ℂ)) :
    HasSum (fun j => (∫ z, f z * irrepChar j z ∂μ) ^ 2 / ((j : ℝ) + 1) * irrepChar j m)
      (convUnit μ f f m) := by
  set a := fun j => (∫ z, f z * irrepChar j z ∂μ) ^ 2 / ((j : ℝ) + 1)
  have hb := summable_sq_integral_mul_irrepChar (μ := μ) hf
  have hle : ∀ j z, ‖a j * irrepChar j z‖ ≤ (∫ y, f y * irrepChar j y ∂μ) ^ 2 := fun j z =>
    abs_coeff_mul_irrepChar_le j z
  set S := fun z => ∑' j, a j * irrepChar j z
  have hsum : ∀ z, Summable fun j => a j * irrepChar j z := fun z =>
    Summable.of_norm_bounded hb fun j => hle j z
  have hS : Continuous S := continuous_tsum (fun j => by fun_prop) hb hle
  have hSint : ∀ i, ∫ z, S z * irrepChar i z ∂μ = a i := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_range (continuous_irrepChar i)).isBounded.exists_norm_le
    have h := hasSum_integral_of_dominated_convergence (μ := μ)
      (F := fun j z => a j * irrepChar j z * irrepChar i z)
      (f := fun z => S z * irrepChar i z)
      (fun j _ => (∫ y, f y * irrepChar j y ∂μ) ^ 2 * B)
      (fun j => (by fun_prop : Continuous fun z => a j * irrepChar j z * irrepChar i z)
        |>.aestronglyMeasurable)
      (fun j => .of_forall fun z => (norm_mul _ _).trans_le
        (mul_le_mul (hle j z) (hB _ ⟨z, rfl⟩) (norm_nonneg _) (sq_nonneg _)))
      (.of_forall fun _ => hb.mul_right B) (integrable_const _)
      (.of_forall fun z => (hsum z).hasSum.mul_right _)
    refine h.unique ?_
    simp only [mul_assoc, integral_const_mul, integral_irrepChar_mul_irrepChar, mul_ite, mul_one,
      mul_zero]
    exact hasSum_ite_eq i (a i) |>.congr_fun fun j => by split_ifs with h <;> simp [h]
  have hc : Continuous (convUnit μ f f) := continuous_convUnit μ hf hf
  have key := eq_zero_of_integral_mul_irrepChar (f := fun z => convUnit μ f f z - S z) (μ := μ)
    (hc.sub hS) (fun k z => by simp [S, irrepChar_conj, convUnit_conj μ hf hf hcen hcen])
    (fun j => by
      simp only [sub_mul]
      rw [integral_sub (integrable_su2 (by fun_prop)) (integrable_su2 (by fun_prop)), hSint,
        integral_convUnit_mul_irrepChar hf hcen]
      exact sub_self _) m
  rw [sub_eq_zero.1 key]
  exact (hsum m).hasSum

end ConjectureProofs.SymplecticVolume
