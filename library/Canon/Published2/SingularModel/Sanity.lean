/-
Tests of the flat model connection with a singularity in codimension two.
-/
import Canon.Published2.GaugeTheory.PureGauge
import Canon.Published2.SingularModel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests of the model of a singular connection

* `connectionForm_polar`: where `f = r e^{iθ}` the form is `i diag(β) dθ`.
* `isPureGaugeOn`: there it is the pure gauge form of the unitary matrices `diag(e^{iβθ})`, so it is
  flat.
* `exists_int_of_isPureGaugeOn`: around the zero of `f = z` it has the holonomy `diag(e^{2πiβ})`.
* `connectionForm_space`: the model of the source, around a plane in `ℝ⁴`.
-/

namespace Published2.SingularModelSanity

open SingularModel GaugeTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [DecidableEq ι]

/-- On a normed space the derivative of a function is the usual one. -/
theorem mvfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x v : E) :
    mvfderiv 𝓘(ℝ, E) f x v = fderiv ℝ f x v := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The form on a normed space. -/
theorem connectionForm_apply (f : E → ℂ) (β : ι → ℝ) (x v : E) :
    connectionForm 𝓘(ℝ, E) f β x ![v] =
      Matrix.diagonal fun k => β k * ((f x)⁻¹ * fderiv ℝ f x v).im * Complex.I := by
  change ((f x)⁻¹ * mvfderiv 𝓘(ℝ, E) f x v).im • Matrix.diagonal (fun k => β k * Complex.I) = _
  rw [mvfderiv_apply, ← Matrix.diagonal_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

/-- The derivative of a function of a real function on a manifold. -/
theorem mvfderiv_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : M → ℝ}
    {g : ℝ → F} {g' : F} {x : M} (hθ : MDifferentiableAt I 𝓘(ℝ, ℝ) θ x)
    (hg : HasDerivAt g g' (θ x)) (v : TangentSpace I x) :
    mvfderiv I (fun y => g (θ y)) x v = mvfderiv I θ x v • g' := by
  have h := (hg.hasFDerivAt.hasMFDerivAt.comp x hθ.hasMFDerivAt).mfderiv
  change mfderiv I 𝓘(ℝ, F) (g ∘ θ) x v = _
  rw [h]
  rfl

/-- Where `f = r e^{iθ}` for real functions `r` and `θ`, the form is `i diag(β) dθ`. -/
theorem connectionForm_polar {f : M → ℂ} {r θ : M → ℝ} {x : M}
    (hr : MDifferentiableAt I 𝓘(ℝ, ℝ) r x) (hθ : MDifferentiableAt I 𝓘(ℝ, ℝ) θ x) (h0 : r x ≠ 0)
    (hf : ∀ᶠ y in nhds x, f y = r y * Complex.exp (θ y * Complex.I)) (β : ι → ℝ)
    (v : TangentSpace I x) : connectionForm I f β x ![v] =
      mvfderiv I θ x v • Matrix.diagonal fun k => β k * Complex.I := by
  have hd1 (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hd2 (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simpa using ((hd1 t).mul_const Complex.I).cexp
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (r y : ℂ)) x :=
    (hd1 (r x)).differentiableAt.mdifferentiableAt.comp x hr
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => Complex.exp (θ y * Complex.I)) x :=
    (hd2 (θ x)).differentiableAt.mdifferentiableAt.comp x hθ
  have h3 : mvfderiv I f x v = r x * mvfderiv I (fun y => Complex.exp (θ y * Complex.I)) x v +
      mvfderiv I (fun y => (r y : ℂ)) x v * Complex.exp (θ x * Complex.I) := by
    have h := ((h1.hasMFDerivAt.mul' h2.hasMFDerivAt).congr_of_eventuallyEq hf).mfderiv
    change mfderiv I 𝓘(ℝ, ℂ) f x v = _
    rw [h]
    rfl
  change ((f x)⁻¹ * mvfderiv I f x v).im • Matrix.diagonal (fun k => β k * Complex.I) = _
  rw [h3, mvfderiv_comp_apply hr (hd1 _), mvfderiv_comp_apply hθ (hd2 _), hf.self_of_nhds]
  have h4 : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  have h5 (a b : ℝ) {e : ℂ} (he : e ≠ 0) :
      ((r x * e)⁻¹ * (r x * b • (e * Complex.I) + a • (1 : ℂ) * e)).im = b := by
    have h6 : (r x * e)⁻¹ * (r x * b • (e * Complex.I) + a • (1 : ℂ) * e) =
        (a / r x : ℝ) + b * Complex.I := by
      simp only [Complex.real_smul]
      push_cast
      field_simp
      ring
    rw [h6]
    simp
  rw [h5 _ _ (Complex.exp_ne_zero _)]

/-- The diagonal matrix with the entries `e^{iβₖt}`. -/
noncomputable def rotation (β : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun k => Complex.exp (β k * t * Complex.I)

variable [Fintype ι]

theorem hasDerivAt_rotation (β : ι → ℝ) (t : ℝ) : HasDerivAt (rotation β)
    (rotation β t * Matrix.diagonal fun k => β k * Complex.I) t := by
  have h1 (k : ι) : HasDerivAt (fun s : ℝ => Complex.exp (β k * s * Complex.I))
      (Complex.exp (β k * t * Complex.I) * (β k * Complex.I)) t := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (β k : ℂ)).mul_const
      Complex.I).cexp
  have h2 := (LinearMap.toContinuousLinearMap
    (Matrix.diagonalLinearMap ι ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 h1)
  rw [rotation, Matrix.diagonal_mul_diagonal]
  exact h2

theorem contDiff_rotation (β : ι → ℝ) : ContDiff ℝ ∞ (rotation β) :=
  (LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap ι ℝ ℂ)).contDiff.comp
    (contDiff_pi.2 fun _ => Complex.contDiff_exp.comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const))

theorem rotation_mem (β : ι → ℝ) (t : ℝ) : rotation β t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rotation,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  simp

/-- On an open set where `f = r e^{iθ}` the form is the pure gauge form of the unitary matrices
`diag(e^{iβθ})`.  So it is a flat unitary connection there. -/
theorem isPureGaugeOn {f : M → ℂ} {r θ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ r U) (hθ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ θ U) (h0 : ∀ x ∈ U, r x ≠ 0)
    (hf : ∀ x ∈ U, f x = r x * Complex.exp (θ x * Complex.I)) (β : ι → ℝ) :
    IsPureGaugeOn I (Matrix.unitaryGroup ι ℂ) (connectionForm I f β) U
      (fun x => rotation β (θ x)) where
  isOpen := hU
  contMDiffOn := (contDiff_rotation β).contMDiff.comp_contMDiffOn hθ
  isUnit x _ := ⟨Unitary.toUnits ⟨_, rotation_mem β (θ x)⟩, rfl⟩
  mem x _ := rotation_mem β (θ x)
  inverse_mem x _ := by
    have := Ring.inverse_unit (Unitary.toUnits ⟨_, rotation_mem β (θ x)⟩)
    exact this ▸ Unitary.star_mem (rotation_mem β (θ x))
  eq_pureGauge x hx := by
    have hx' := hU.mem_nhds hx
    have h1 := (hθ.contMDiffAt hx').mdifferentiableAt (by simp)
    have h2 : IsUnit (rotation β (θ x)) := ⟨Unitary.toUnits ⟨_, rotation_mem β (θ x)⟩, rfl⟩
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [hw, connectionForm_polar ((hr.contMDiffAt hx').mdifferentiableAt (by simp)) h1 (h0 x hx)
      (Filter.eventually_of_mem hx' hf)]
    change _ = Ring.inverse (rotation β (θ x)) * mvfderiv I (fun y => rotation β (θ y)) x (w 0)
    rw [mvfderiv_comp_apply h1 (hasDerivAt_rotation β _), mul_smul_comm, ← mul_assoc,
      Ring.inverse_mul_cancel _ h2, one_mul]

/-- Around the zero of `f = z` in the plane the holonomy is `diag(e^{2πiβ})`: the form is pure gauge
on no open set that contains the unit circle, unless the numbers `β` are integers. -/
theorem exists_int_of_isPureGaugeOn {β : ι → ℝ} {G : Submonoid (Matrix ι ι ℂ)} {U : Set ℂ}
    {g : ℂ → Matrix ι ι ℂ} (h : IsPureGaugeOn 𝓘(ℝ, ℂ) G (connectionForm 𝓘(ℝ, ℂ) id β) U g)
    (hU : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ U) (k : ι) : ∃ m : ℤ, β k = m := by
  set D : Matrix ι ι ℂ := Matrix.diagonal fun k => β k * Complex.I with hD
  set c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with hc
  have h1 (t : ℝ) : HasDerivAt c (c t * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have h2 (t : ℝ) : HasDerivAt (fun t => g (c t)) (g (c t) * D) t := by
    have h3 : DifferentiableAt ℝ g (c t) :=
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hU t))).mdifferentiableAt
        (by simp)).differentiableAt
    have h4 := h3.hasFDerivAt.comp_hasDerivAt t (h1 t)
    have h5 : connectionForm 𝓘(ℝ, ℂ) id β (c t) ![c t * Complex.I] = D := by
      rw [connectionForm_apply, fderiv_id]
      refine congrArg Matrix.diagonal (funext fun k => ?_)
      change β k * (((c t)⁻¹ * (c t * Complex.I)).im : ℝ) * Complex.I = _
      rw [inv_mul_cancel_left₀ (Complex.exp_ne_zero _), Complex.I_im, Complex.ofReal_one, mul_one]
    have h6 : Ring.inverse (g (c t)) * fderiv ℝ g (c t) (c t * Complex.I) = D := by
      rw [← h5, h.eq_pureGauge _ (hU t), ← mvfderiv_apply]
      rfl
    rw [← h6, ← mul_assoc, Ring.mul_inverse_cancel _ (h.isUnit _ (hU t)), one_mul]
    exact h4
  have h3 (t : ℝ) : HasDerivAt (fun t => g (c t) * rotation β (-t)) 0 t := by
    have h4 := (hasDerivAt_rotation β (-t)).scomp t (hasDerivAt_neg t)
    have h5 := (h2 t).mul h4
    have h6 : rotation β (-t) * D = D * rotation β (-t) := by
      rw [hD, rotation, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp only [mul_comm]
    refine h5.congr_deriv ?_
    rw [← hD, h6, neg_one_smul, mul_neg, Function.comp_apply, mul_assoc, add_neg_cancel]
  have h4 : g (c (2 * Real.pi)) * rotation β (-(2 * Real.pi)) = g (c 0) * rotation β (-0) :=
    is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) _ _
  have h5 : c (2 * Real.pi) = c 0 := by
    simp [hc, Complex.exp_two_pi_mul_I]
  rw [h5] at h4
  have h6 := congrFun (congrFun ((h.isUnit _ (hU 0)).mul_left_cancel h4) k) k
  simp only [rotation, Matrix.diagonal_apply_eq, neg_zero, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero] at h6
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h6
  refine ⟨-m, ?_⟩
  have h7 : ((β k : ℂ) + m) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast at hm
    linear_combination -hm
  have h8 := (mul_eq_zero.1 h7).resolve_right Complex.two_pi_I_ne_zero
  have h9 : (β k + m : ℝ) = 0 := by exact_mod_cast h8
  push_cast
  linarith

/-- The model of the source: on `ℝ⁴` with the angle `θ` in the plane of the last two coordinates and
`β = (α, -α)` the form is `i diag(α, -α) dθ`, where `dθ = (x₃ dx₄ - x₄ dx₃) / (x₃² + x₄²)`. -/
theorem connectionForm_space (α : ℝ) (x v : Fin 4 → ℝ) :
    connectionForm 𝓘(ℝ, Fin 4 → ℝ) (fun x => x 2 + x 3 * Complex.I) ![α, -α] x ![v] =
      ((x 2 * v 3 - x 3 * v 2) / (x 2 ^ 2 + x 3 ^ 2)) •
        !![α * Complex.I, 0; 0, -α * Complex.I] := by
  have h1 : fderiv ℝ (fun x : Fin 4 → ℝ => x 2 + x 3 * Complex.I) x v = v 2 + v 3 * Complex.I :=
    DFunLike.congr_fun (ContinuousLinearMap.fderiv
      (Complex.ofRealCLM ∘L ContinuousLinearMap.proj 2 +
        (Complex.ofRealCLM ∘L ContinuousLinearMap.proj 3).smulRight Complex.I)) v
  have h2 : ((x 2 + x 3 * Complex.I)⁻¹ * (v 2 + v 3 * Complex.I)).im =
      (x 2 * v 3 - x 3 * v 2) / (x 2 ^ 2 + x 3 ^ 2) := by
    simp [Complex.normSq_apply]
    ring
  rw [connectionForm_apply, h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Published2.SingularModelSanity
