import Canon.Geometry.Hyperbolic.Lobachevsky
import Canon.Lemmas.Links.SixJ.RealPart
import Canon.Published.SixJ.PhaseFunction.Sanity
import Canon.Published.SixJ.TotalExponent

/-!
# The exponent of quantum `6j`-symbols: values and first properties

The exponent of a triangle coefficient is a sum of four values of the Lobachevsky function. Six
labels have at most one exponent. For the six labels `1 / 4`, the regular spherical tetrahedron with
right angles, it is `7 π i / 8`, that is, `i (∑ θₑ lₑ + V / π)` for the angles `θₑ = π / 2` and the
volume `V = π ^ 2 / 8`. Six labels `0` have no exponent.
-/

namespace Published.SixJ.TotalExponentSanity

open Set Complex PhaseFunctionSanity

open scoped Real

/-- Property. The exponent of a triangle coefficient in terms of the Lobachevsky function. -/
theorem triangleExponent_eq {a b c : ℝ} (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (h : a + b + c ≤ 1) : triangleExponent a b c =
      ((Real.quantumSixjVolumeTerm (π * a) (π * b) (π * c) / π : ℝ) : ℂ) := by
  have h₁ := logSineIntegral_eq_lobachevsky (x := -a + b + c) (by linarith) (by linarith)
  have h₂ := logSineIntegral_eq_lobachevsky (x := a - b + c) (by linarith) (by linarith)
  have h₃ := logSineIntegral_eq_lobachevsky (x := a + b - c) (by linarith) (by linarith)
  have h₄ := logSineIntegral_eq_lobachevsky (x := a + b + c) (by linarith) (by linarith)
  have e (u : ℝ) : Real.lobachevsky u = Hyperbolic.lobachevsky u := rfl
  push_cast at h₁ h₂ h₃ h₄
  rw [triangleExponent, h₁, h₂, h₃, h₄, Real.quantumSixjVolumeTerm, e, e, e, e,
    show π * b + π * c - π * a = π * (-a + b + c) by ring,
    show π * a + π * c - π * b = π * (a - b + c) by ring,
    show π * a + π * b - π * c = π * (a + b - c) by ring,
    show π * a + π * b + π * c = π * (a + b + c) by ring]
  push_cast
  ring

/-- Property. `S (x) + S (1 - x) = S (1)`. -/
theorem logSineIntegral_add_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logSineIntegral x + logSineIntegral (1 - x) = logSineIntegral 1 := by
  have h₁ := logSineIntegral_eq_lobachevsky (x := 1 - x) (by linarith) (by linarith)
  have h₂ := Hyperbolic.lobachevsky_add_pi (-(π * x))
  rw [Hyperbolic.lobachevsky_neg] at h₂
  rw [show π * (1 - x) = -(π * x) + π by ring, h₂] at h₁
  push_cast at h₁
  rw [logSineIntegral_eq_lobachevsky h0 h1, h₁, logSineIntegral_one]
  push_cast
  ring

/-- Value. A `6j`-symbol with a label `0` is `± 1 / √([2 b + 1] [2 c + 1])`, with the sign of
`exp (π i (a + b + c))`: Racah's sum has one term, and the exponent there is `π i (a + b + c)`. -/
theorem totalPhase_zero_label {a b c : ℝ} (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (h : a + b + c ≤ 1) :
    totalPhase ![a, b, c, 0, c, b] (a + b + c : ℝ) = π * I * (a + b + c : ℝ) := by
  have h₀ : logSineIntegral 0 = 0 := zero_mul _
  have h₁ := logSineIntegral_add_one_sub (x := a + b + c) (by linarith) h
  push_cast at h₁
  rw [totalPhase, phaseFunction, Fin.sum_univ_four, Fin.sum_univ_castSucc, Fin.sum_univ_three]
  simp only [triangleExponent, Fin.snoc_castSucc, Fin.snoc_last, faceSum, quadSum, Matrix.cons_val]
  push_cast
  ring_nf at h₁ ⊢
  rw [h₀]
  linear_combination -h₁

/-- The real part of the log-sine integral at the saddle point of the example. -/
theorem re_logSineIntegral_example :
    (logSineIntegral ((1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I)).re =
      -(5 * Real.log 2 / 32) - Hyperbolic.lobachevsky (π / 4) / π := by
  have h := re_sub_re_of_hasDerivAt (F := logSineIntegral) (x := 1 / 8) (by norm_num) (by norm_num)
    (fun v hv => hasDerivAt_logSineIntegral (by rw [hv]; norm_num) (by rw [hv]; norm_num))
    arg_sin_example
  have h₁ := logSineIntegral_eq_lobachevsky (x := 1 / 8) (by norm_num) (by norm_num)
  have h₂ := Hyperbolic.lobachevsky_two_mul (π / 8)
  have h₃ := Hyperbolic.lobachevsky_add_pi (-(3 * π / 8))
  rw [Hyperbolic.lobachevsky_neg] at h₃
  rw [h₁, ofReal_re, show π / 2 - π * (1 / 8) - π / 8 = π / 4 by ring,
    show π / 2 - π * (1 / 8) + π / 8 = π / 2 by ring, show π / 2 - π * (1 / 8) = 3 * π / 8 by ring,
    Hyperbolic.lobachevsky_pi_div_two] at h
  rw [show 2 * (π / 8) = π / 4 by ring, show π / 8 + π / 2 = -(3 * π / 8) + π by ring, h₃] at h₂
  have h₄ : Hyperbolic.lobachevsky (π / 8) =
      Hyperbolic.lobachevsky (π / 4) / 2 + Hyperbolic.lobachevsky (3 * π / 8) := by linarith
  rw [h, mul_one_div, h₄]
  field_simp
  ring

/-- The bounds for six labels `1 / 4`. -/
theorem bounds_quarter : faceSum (fun _ => (1 / 4 : ℝ)) = (fun _ => 3 / 4) ∧
    (Fin.snoc (quadSum (fun _ => (1 / 4 : ℝ))) 1 : Fin 4 → ℝ) = fun _ => 1 := by
  constructor
  · ext a
    fin_cases a <;> simp [faceSum] <;> norm_num
  · ext a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · exact Fin.snoc_last (α := fun _ => ℝ) _ _
    · rw [Fin.snoc_castSucc]
      fin_cases b <;> simp [quadSum] <;> norm_num

/-- Value. The phase function at the saddle point of the example. -/
theorem phaseFunction_example : phaseFunction (fun _ => 3 / 4) (fun _ => 1)
    ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) =
      ((Real.log 2 + 8 * Hyperbolic.lobachevsky (π / 4) / π : ℝ) : ℂ) + (7 * π / 8 : ℝ) * I := by
  have h := re_logSineIntegral_example
  set v : ℂ := (1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I with hv
  have h₁ : ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I - (3 / 4 : ℝ) : ℂ) = v := by
    rw [hv]
    push_cast
    ring
  have h₂ : ((1 : ℝ) - ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) : ℂ) =
      starRingEnd ℂ v := by
    rw [hv, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    push_cast
    ring
  have h₃ : (π * I * ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) : ℂ) =
      ((-(Real.log 2 / 4) : ℝ) : ℂ) + ((7 * π / 8 : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    linear_combination (8 * Real.log 2 : ℂ) * I_sq
  have h₅ := logSineIntegral_conj (v := v) (by rw [hv, im_add_mul_I]; exact log_two_div_pos.ne')
  have h₆ := add_conj (logSineIntegral v)
  rw [phaseFunction]
  simp only [h₁, h₂, h₃, h₅, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h] at h₆
  push_cast at h₆ ⊢
  linear_combination (-4 : ℂ) * h₆

/-- Example. The exponent for the six labels `1 / 4` is `7 π i / 8`. -/
theorem isExponent_quarter : IsExponent (fun _ => 1 / 4) ((7 * π / 8 : ℝ) * I) := by
  refine ⟨(7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I, ?_, ?_⟩
  · rw [bounds_quarter.1, bounds_quarter.2]
    exact isPhaseSaddle_example
  · have e (u : ℝ) : Real.lobachevsky u = Hyperbolic.lobachevsky u := rfl
    have h := triangleExponent_eq (a := 1 / 4) (b := 1 / 4) (c := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h₃ := Hyperbolic.lobachevsky_add_pi (-(π / 4))
    rw [Hyperbolic.lobachevsky_neg] at h₃
    simp only [Real.quantumSixjVolumeTerm, e] at h
    rw [show π * (1 / 4) + π * (1 / 4) - π * (1 / 4) = π / 4 by ring,
      show π * (1 / 4) + π * (1 / 4) + π * (1 / 4) = -(π / 4) + π by ring, h₃] at h
    rw [totalPhase, bounds_quarter.1, bounds_quarter.2, phaseFunction_example, h,
      logSineIntegral_one]
    push_cast
    ring

/-- Property. Six labels have at most one exponent, if the labels of each face satisfy the strict
triangle inequalities and their sum is less than `1`. -/
theorem isExponent_unique {l : Fin 6 → ℝ}
    (h : ∀ a b, (Fin.snoc (quadSum l) 1 : Fin 4 → ℝ) b - faceSum l a ∈ Ioo 0 1) {c d : ℂ}
    (hc : IsExponent l c) (hd : IsExponent l d) : c = d := by
  obtain ⟨w, hw, rfl⟩ := hc
  obtain ⟨z, hz, rfl⟩ := hd
  rw [isPhaseSaddle_unique (sum_bounds l) h hw hz]

/-- Failure. Six labels `0` have no exponent. -/
theorem not_isExponent_zero (c : ℂ) : ¬ IsExponent (fun _ => 0) c := by
  rintro ⟨w, ⟨-, hw, h⟩, -⟩
  have h₁ : logSine (-w) = logSine w - π * I := by
    rw [← logSine_add_one hw, ← logSine_one_sub (u := w + 1) (by simpa using hw.ne')]
    congr 1
    ring
  rw [(hasDerivAt_phaseFunction hw.ne').deriv, Fin.sum_univ_four, Fin.sum_univ_castSucc,
    Fin.sum_univ_three] at h
  simp only [Fin.snoc_castSucc, Fin.snoc_last, faceSum, quadSum, Matrix.cons_val, add_zero,
    ofReal_zero, ofReal_one, sub_zero, zero_sub, h₁, logSine_one_sub hw.ne'] at h
  have : (π : ℂ) * I = 0 := by linear_combination (-1 / 2 : ℂ) * h
  simp [Real.pi_ne_zero] at this

end Published.SixJ.TotalExponentSanity
