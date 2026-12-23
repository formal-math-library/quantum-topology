/-
Tests for the Fubini–Study form of a vector valued function.
-/
import Canon.Lemmas.Links3.Complex.FubiniStudyForm
import Canon.Lemmas.MeasureTheory.FubiniStudyArea
import Canon.Published3.Complex.FubiniStudyForm
import Canon.Published3.Complex.FubiniStudyPotential
import Canon.Published3.Riemannian.FubiniStudyMetric

/-!
# Tests for `Published3.fubiniStudyForm`

* The form depends only on the lines spanned by the vectors, and vanishes on constant lines.
* It commutes with the pull-back along holomorphic maps.
* In the coordinate `z` of the projective line, `[1 : z]`, it is the area form of the Fubini–Study
  metric divided by `π`, and its integral is one.
* It is nonnegative on complex directions, and vanishes on those in which the line does not move and
  on no others.
-/

namespace Published3

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open Complex (I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- **The form depends only on the lines**: it does not change when the vectors are multiplied by a
holomorphic function without zeros. -/
theorem fubiniStudyForm_smul {f : X → ℂ} {v : X → V} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) (hf0 : f x ≠ 0)
    (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x) (hv0 : v x ≠ 0) :
    fubiniStudyForm E (fun y => f y • v y) x = fubiniStudyForm E v x :=
  ComplexForm.fubiniStudyForm_smul hf hf0
    (ComplexForm.contMDiffAt_real_two hv) hv0

/-- **The form vanishes when the line is constant.** -/
theorem fubiniStudyForm_const_line {f : X → ℂ} {x : X} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x)
    (hf0 : f x ≠ 0) {w : V} (hw : w ≠ 0) : fubiniStudyForm E (fun y => f y • w) x = 0 := by
  refine (fubiniStudyForm_smul hf hf0 contMDiffAt_const hw).trans ?_
  refine ContinuousAlternatingMap.ext_fin_two (E := E) fun a b => ?_
  refine (ComplexForm.fubiniStudyForm_apply contMDiffAt_const hw (D := 0)
    (hasMFDerivAt_const (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, V)) w x) a b).trans ?_
  simp only [zero_apply, inner_zero_left, zero_mul, Complex.zero_im, zero_div, sub_zero]
  rfl

/-- **The pull-back along a holomorphic map** `f` of the form of `v` is the form of `v ∘ f`. -/
theorem fubiniStudyForm_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y] {f : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) {v : Y → V}
    (hv : ContMDiffAt 𝓘(ℂ, E') 𝓘(ℂ, V) ω v (f x)) (hv0 : v (f x) ≠ 0) (a : Fin 2 → E) :
    fubiniStudyForm E (v ∘ f) x a =
      fubiniStudyForm E' v (f x) fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (a i) :=
  DFunLike.congr_fun (ComplexForm.fubiniStudyForm_comp hf
    (ComplexForm.contMDiffAt_real_two hv) hv0) a

/-- **The projective line**: in the coordinate `z` of the point `[1 : z]` the form is the area form
of the Fubini–Study metric, divided by its total area `π`. -/
theorem fubiniStudyForm_projectiveLine (z a b : ℂ) :
    fubiniStudyForm ℂ (fun z : ℂ => !₂[(1 : ℂ), z]) z ![a, b] =
      fubiniStudyMetric z (I * a) b / Real.pi := by
  refine (congrArg ((4 * Real.pi)⁻¹ * ·) (ComplexForm.ddc_log_norm_sq_line z a b)).trans ?_
  have h : fubiniStudyMetric z (I * a) b = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (b * conj a).im := by
    refine congrArg (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ·) ?_
    change inner ℝ (I * a) b = _
    simp [Complex.inner]
    ring
  rw [h]
  field_simp

/-- **The potential**: in the coordinate `z` of the projective line the form is `dd^c / 4π` of the
Kähler potential `log (1 + |z|²)`. -/
theorem fubiniStudyForm_eq_ddc_potential (z : ℂ) :
    fubiniStudyForm ℂ (fun z : ℂ => !₂[(1 : ℂ), z]) z =
      (4 * Real.pi)⁻¹ • ddc ℂ fubiniStudyPotential z := by
  have h : (fun z : ℂ => Real.log (‖!₂[(1 : ℂ), z]‖ ^ 2)) = fubiniStudyPotential :=
    funext fun z => congrArg Real.log (by simp [EuclideanSpace.norm_sq_eq])
  rw [fubiniStudyForm, h]

/-- **A projective line has the area one.** -/
theorem integral_fubiniStudyForm :
    ∫ z : ℂ, fubiniStudyForm ℂ (fun z : ℂ => !₂[(1 : ℂ), z]) z ![(1 : ℂ), I] = 1 := by
  have h : ∀ z : ℂ, fubiniStudyForm ℂ (fun z : ℂ => !₂[(1 : ℂ), z]) z ![(1 : ℂ), I] =
      2 / (1 + ‖z‖ ^ 2) ^ 2 / (2 * Real.pi) := fun z => by
    rw [fubiniStudyForm_projectiveLine]
    change ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * inner ℝ (I * 1) I / Real.pi = _
    rw [mul_one, real_inner_self_eq_norm_sq, Complex.norm_I]
    field_simp
  simp_rw [h]
  rw [MeasureTheory.integral_div,
    (MeasureTheory.integrable_and_integral_eq_of_lintegral_ofReal (by fun_prop)
      (fun z => by positivity) (by positivity) Complex.lintegral_two_div_one_add_normSq_sq).2,
    div_self (by positivity)]

/-- The value on a complex direction `a`, where `D a` is the derivative of the vectors. -/
theorem fubiniStudyForm_complexDirection {v : X → V} {x : X}
    (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x) (h0 : v x ≠ 0) {D : E →L[ℂ] V}
    (hD : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, V) v x D) (a : E) :
    fubiniStudyForm E v x ![a, I • a] =
      ((‖v x‖ * ‖D a‖) ^ 2 - ‖⟪v x, D a⟫_ℂ‖ ^ 2) / (Real.pi * ‖v x‖ ^ 4) := by
  have h₁ : (⟪D a, I • D a⟫_ℂ).im = ‖D a‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h₂ : (⟪D a, v x⟫_ℂ * ⟪v x, I • D a⟫_ℂ).im = ‖⟪v x, D a⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, mul_left_comm, Complex.I_mul_im, ← inner_conj_symm (D a), mul_comm,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h₃ := norm_pos_iff.2 h0
  have h₄ := Real.pi_pos
  rw [ComplexForm.fubiniStudyForm_apply hv h0 hD a (I • a), map_smul, h₁, h₂]
  field_simp

/-- **The form is positive**: on complex directions it is nonnegative. -/
theorem fubiniStudyForm_nonneg {v : X → V} {x : X} (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x)
    (h0 : v x ≠ 0) (a : E) : 0 ≤ fubiniStudyForm E v x ![a, I • a] := by
  rw [fubiniStudyForm_complexDirection hv h0 (hv.mdifferentiableAt (by simp)).hasMFDerivAt]
  exact div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2))
    (mul_nonneg Real.pi_pos.le (by positivity))

/-- On a complex direction the form is zero if and only if the line does not move: the derivative of
the vectors lies in the line. -/
theorem fubiniStudyForm_eq_zero_iff {v : X → V} {x : X} (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x)
    (h0 : v x ≠ 0) {D : E →L[ℂ] V} (hD : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, V) v x D) (a : E) :
    fubiniStudyForm E v x ![a, I • a] = 0 ↔ ∃ r : ℂ, D a = r • v x := by
  have h₁ : Real.pi * ‖v x‖ ^ 4 ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (pow_ne_zero 4 (norm_ne_zero_iff.2 h0))
  have h₂ := (norm_inner_eq_norm_tfae ℂ (v x) (D a)).out 0 2
  rw [fubiniStudyForm_complexDirection hv h0 hD, div_eq_zero_iff, or_iff_left h₁, sub_eq_zero,
    pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero, eq_comm, h₂, or_iff_right h0]

end Published3
