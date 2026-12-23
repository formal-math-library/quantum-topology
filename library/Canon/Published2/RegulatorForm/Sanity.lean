/-
Tests for `Canon.Published2.RegulatorForm`: the regulator form and the variation of the volume.
-/
import Canon.APolynomial.Sanity
import Canon.Knot.APolynomialVolume
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.RealDilogarithm
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom
import Canon.Lemmas.Knot.FigureEightAPolynomial
import Canon.Published2.IdealTetrahedron.BlochWigner
import Canon.Published2.RegulatorForm
import Canon.RingTheory.KTheory.PreBloch.Sanity
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the regulator form

* With the principal branches of the arguments it is the form of the definition in words
  (`regulatorForm_eq_arg`). It changes its sign when the functions are exchanged and turns products
  into sums.
* The differential of the Bloch–Wigner dilogarithm is `η[z, 1 - z]`, at every complex number except
  `0` and `1` (`hasFDerivAt_blochWigner`).
* The library's generalized volume at the end of a path on the A-polynomial curve is the volume of
  the knot plus the integral of the variation (`generalizedVolume_eq_add_integral`).
* The volume of the unknot does not vary (`volumeVariation_greatCircle`), that of the figure-eight
  knot does (`exists_volumeVariation_figureEight`).
-/

namespace Published2.RegulatorForm.Sanity

open Complex MvPolynomial
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of the form at a vector. -/
theorem regulatorForm_apply (f g : E → ℂ) (x v : E) : regulatorForm f g x v =
    Real.log ‖f x‖ * (fderiv ℝ g x v / g x).im - Real.log ‖g x‖ * (fderiv ℝ f x v / f x).im := by
  simp [regulatorForm, div_eq_inv_mul]

/-- The differential of the logarithm of the absolute value is the real part of `dz / z`. -/
theorem hasFDerivAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w‖) (reCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
  have h1 : HasDerivAt (fun w : ℂ => log (w / z)) z⁻¹ z := by
    have h := ((hasDerivAt_id z).div_const z).clog (by simp [div_self hz])
    simpa [div_self hz] using h
  have h2 : HasFDerivAt (fun w : ℂ => Real.log ‖z‖ + (log (w / z)).re)
      (reCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
    refine HasFDerivAt.const_add _ ?_
    refine (reCLM.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => congrArg re (mul_comm v z⁻¹)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hw) (norm_ne_zero_iff.2 hz)]
  ring

/-- The differential of the principal branch of the argument is the imaginary part of `dz / z`. -/
theorem hasFDerivAt_arg {z : ℂ} (hz : z ∈ slitPlane) :
    HasFDerivAt arg (imCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
  have h1 := (hasDerivAt_log hz).hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun w : ℂ => (log w).im)
      (imCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (imCLM.hasFDerivAt.comp z h1).congr_fderiv <|
      ContinuousLinearMap.ext fun v => congrArg im (mul_comm v z⁻¹)
  simpa only [log_im] using h2

/-- If the values of the functions do not lie on the half-line of the negative numbers, the form is
`log |f| d(arg g) - log |g| d(arg f)` with the principal branches. -/
theorem regulatorForm_eq_arg {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hf0 : f x ∈ slitPlane) (hg0 : g x ∈ slitPlane) :
    regulatorForm f g x = Real.log ‖f x‖ • fderiv ℝ (fun y => arg (g y)) x -
      Real.log ‖g x‖ • fderiv ℝ (fun y => arg (f y)) x := by
  have h {k : E → ℂ} (hk : DifferentiableAt ℝ k x) (hk0 : k x ∈ slitPlane) :
      fderiv ℝ (fun y => arg (k y)) x = imCLM.comp ((k x)⁻¹ • fderiv ℝ k x) :=
    ((hasFDerivAt_arg hk0).comp x hk.hasFDerivAt).fderiv
  rw [h hf hf0, h hg hg0, regulatorForm]

/-- The form changes its sign when the two functions are exchanged. -/
theorem regulatorForm_swap (f g : E → ℂ) (x : E) : regulatorForm g f x = -regulatorForm f g x := by
  rw [regulatorForm, regulatorForm, neg_sub]

/-- A product of functions in the first place gives the sum of the forms. -/
theorem regulatorForm_mul {f₁ f₂ g : E → ℂ} {x : E} (h₁ : DifferentiableAt ℝ f₁ x)
    (h₂ : DifferentiableAt ℝ f₂ x) (n₁ : f₁ x ≠ 0) (n₂ : f₂ x ≠ 0) :
    regulatorForm (fun y => f₁ y * f₂ y) g x = regulatorForm f₁ g x + regulatorForm f₂ g x := by
  have hm : HasFDerivAt (fun y => f₁ y * f₂ y) (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
    h₁.hasFDerivAt.mul h₂.hasFDerivAt
  ext v
  have e : (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) v / (f₁ x * f₂ x) =
      fderiv ℝ f₁ x v / f₁ x + fderiv ℝ f₂ x v / f₂ x := by
    show (f₁ x * fderiv ℝ f₂ x v + f₂ x * fderiv ℝ f₁ x v) / (f₁ x * f₂ x) = _
    field_simp
    ring
  show _ = regulatorForm f₁ g x v + regulatorForm f₂ g x v
  rw [regulatorForm_apply, regulatorForm_apply, regulatorForm_apply, hm.fderiv, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 n₁) (norm_ne_zero_iff.2 n₂), e, add_im]
  ring

/-- The form `η[z, 1 - z]`. -/
theorem regulatorForm_one_sub (z v : ℂ) : regulatorForm id (fun w => 1 - w) z v =
    Real.log ‖z‖ * (-v / (1 - z)).im - Real.log ‖1 - z‖ * (v / z).im := by
  have hs : HasFDerivAt (fun w : ℂ => 1 - w) (-ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_sub 1
  rw [regulatorForm_apply, hs.fderiv, fderiv_id]
  rfl

/-- The differential of the Bloch–Wigner dilogarithm off the half-line from `1` to infinity. -/
theorem hasFDerivAt_blochWigner_of_mem {z : ℂ} (h0 : z ≠ 0) (h1 : 1 - z ∈ slitPlane) :
    HasFDerivAt IdealTetrahedron.blochWigner (regulatorForm id (fun w => 1 - w) z) z := by
  have hd := imCLM.hasFDerivAt.comp z
    ((hasDerivAt_dilog_of_one_sub_mem_slitPlane h0 h1).hasFDerivAt.restrictScalars ℝ)
  have hs : HasFDerivAt (fun w : ℂ => 1 - w) (-ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_sub 1
  have ha := (hasFDerivAt_arg h1).comp z hs
  refine (hd.add (ha.mul (hasFDerivAt_log_norm h0))).congr_fderiv ?_
  ext v
  have e : v * (-log (1 - z) / z) = -(log (1 - z) * (v / z)) := by ring
  rw [regulatorForm_one_sub]
  show (v * (-log (1 - z) / z)).im +
      ((1 - z).arg * (z⁻¹ * v).re + Real.log ‖z‖ * ((1 - z)⁻¹ * -v).im) =
    Real.log ‖z‖ * (-v / (1 - z)).im - Real.log ‖1 - z‖ * (v / z).im
  rw [e, neg_im, mul_im, log_re, log_im, div_eq_inv_mul v z, div_eq_inv_mul (-v) (1 - z)]
  ring

/-- The Bloch–Wigner dilogarithm has the same value at `z` and at `1 - 1 / z`. -/
theorem blochWigner_one_sub_inv {z : ℂ} (h0 : z ≠ 0) :
    IdealTetrahedron.blochWigner (1 - z⁻¹) = IdealTetrahedron.blochWigner z := by
  have key : ∀ s : PreBloch.Shape, 1 - s.1 ∈ slitPlane →
      IdealTetrahedron.blochWigner s.1 = FiniteTypeFoundations.wignerShape s := fun s hs => by
    rw [FiniteTypeFoundations.wignerShape_eq_dilog s hs, log_re, log_im, mul_comm]
    rfl
  by_cases him : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, ext rfl him.symm⟩
    have h := FurtherTheory.QuadType.blochWigner_ofReal (1 - x⁻¹)
    push_cast at h
    exact h.trans (FurtherTheory.QuadType.blochWigner_ofReal x).symm
  · have h1 : z ≠ 1 := fun h => him (by simp [h])
    have h2 : 1 - z⁻¹ ≠ 0 := sub_ne_zero.2 fun h => h1 (inv_eq_one.1 h.symm)
    have h3 : 1 - z⁻¹ ≠ 1 := by simpa using h0
    have hs := (PreBlochSanity.symbol_invsim ⟨z, h0, h1⟩).1
    rw [PreBlochSanity.symbolExt, dif_pos ⟨h2, h3⟩] at hs
    have h := congrArg FiniteTypeFoundations.blochWignerHom hs
    rw [FiniteTypeFoundations.blochWignerHom_symbol, FiniteTypeFoundations.blochWignerHom_symbol,
      ← key, ← key] at h
    · exact h
    · exact mem_slitPlane_iff.2 (.inr (by simpa using him))
    · refine mem_slitPlane_iff.2 (.inr ?_)
      simpa [inv_im] using ⟨him, h0⟩

/-- **The differential of the Bloch–Wigner dilogarithm** `D(z)` is `η[z, 1 - z]`. -/
theorem hasFDerivAt_blochWigner {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    HasFDerivAt IdealTetrahedron.blochWigner (regulatorForm id (fun w => 1 - w) z) z := by
  by_cases h : 1 - z ∈ slitPlane
  · exact hasFDerivAt_blochWigner_of_mem h0 h
  have hi : (z⁻¹ : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    simp only [sub_re, one_re, sub_im, one_im] at h
    refine mem_slitPlane_iff.2 (.inl ?_)
    rw [inv_re]
    exact div_pos (by linarith [h.1]) (normSq_pos.2 h0)
  have h2 : 1 - z⁻¹ ≠ 0 := sub_ne_zero.2 fun h => h1 (inv_eq_one.1 h.symm)
  have h3 : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
  have hd := ((hasDerivAt_inv h0).const_sub 1).hasFDerivAt.restrictScalars ℝ
  have hc := (hasFDerivAt_blochWigner_of_mem h2 (by rwa [sub_sub_cancel])).comp z hd
  refine (hc.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    show regulatorForm id (fun w => 1 - w) (1 - z⁻¹) (v * -(-(z ^ 2)⁻¹)) = _
    rw [regulatorForm_one_sub, regulatorForm_one_sub, sub_sub_cancel]
    have e1 : -(v * -(-(z ^ 2)⁻¹)) / z⁻¹ = -(v / z) := by field_simp
    have e2 : v * -(-(z ^ 2)⁻¹) / (1 - z⁻¹) = -v / (1 - z) - v / z := by
      have : z - 1 ≠ 0 := sub_ne_zero.2 h1
      field_simp
      ring
    have e3 : Real.log ‖1 - z⁻¹‖ = Real.log ‖1 - z‖ - Real.log ‖z‖ := by
      rw [← Real.log_div (norm_ne_zero_iff.2 h3) (norm_ne_zero_iff.2 h0), ← norm_div,
        ← norm_neg (1 - z⁻¹)]
      congr 2
      field_simp
      ring
    rw [e1, e2, e3, norm_inv, Real.log_inv, neg_im, sub_im]
    ring
  · filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    exact (blochWigner_one_sub_inv hw).symm

/-! ### The variation of the volume -/

section Curve

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every A-polynomial of a knot cuts out the same curve. -/
theorem mem_eigenvalueCurve_iff {A : MvPolynomial (Fin 2) ℤ} (hA : Knot.IsAPolynomial K A)
    (q : Fin 2 → ℂ) : q ∈ eigenvalueCurve K ↔ aeval q A = 0 := by
  refine ⟨fun ⟨B, hB, h⟩ => ?_, fun h => ⟨A, hA, h⟩⟩
  obtain rfl | rfl := hA.eq_or_eq_neg hB
  · exact h
  · rwa [map_neg, neg_eq_zero] at h

/-- Along a differentiable path with logarithms `u` of `l` and `v` of `m` the variation of the
volume is `2 (-Re u d(Im v) + Re v d(Im u))`. -/
theorem volumeVariation_exp {p : ℝ → eigenvalueCurve K} {u v : ℝ → ℂ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s)
    (hp : ∀ᶠ r in 𝓝 s, (p r).1 = ![exp (u r), exp (v r)]) :
    volumeVariation p s 1 =
      2 * (-(u s).re * deriv (fun r => (v r).im) s + (v s).re * deriv (fun r => (u r).im) s) := by
  have h {w : ℝ → ℂ} (hw : DifferentiableAt ℝ w s) :
      (fderiv ℝ (fun r => exp (w r)) s 1 / exp (w s)).im = deriv (fun r => (w r).im) s := by
    have h1 : HasDerivAt (fun r => (w r).im) (deriv w s).im s :=
      imCLM.hasFDerivAt.comp_hasDerivAt s hw.hasDerivAt
    rw [fderiv_apply_one_eq_deriv, hw.hasDerivAt.cexp.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _),
      h1.deriv]
  have h0 : (fun r => (p r).1 0) =ᶠ[𝓝 s] fun r => exp (u r) := hp.mono fun r hr => congrFun hr 0
  have h1 : (fun r => (p r).1 1) =ᶠ[𝓝 s] fun r => exp (v r) := hp.mono fun r hr => congrFun hr 1
  show 2 • regulatorForm (fun r => (p r).1 1) (fun r => (p r).1 0) s 1 = _
  rw [regulatorForm_apply, h0.fderiv_eq, h1.fderiv_eq, h0.eq_of_nhds, h1.eq_of_nhds, h hu, h hv,
    norm_exp, norm_exp, Real.log_exp, Real.log_exp]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **The volume is an integral of its variation.** Let `γ` be a path on the curve that starts from
the complete hyperbolic structure and deforms it, in logarithmic coordinates. The library's
generalized volume at its end is the volume of the knot plus the integral of the form. -/
theorem generalizedVolume_eq_add_integral (γ : LogHolonomyPath K) {p : ℝ → eigenvalueCurve K}
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p t).1 = ![exp (γ.toFun t).1, exp (γ.toFun t).2]) :
    γ.generalizedVolume = (Hyperbolic.volume ↥K.complement).toReal +
      ∫ s in (0 : ℝ)..1, volumeVariation p s 1 := by
  obtain ⟨n, c, -, h0, h1, hsm⟩ := γ.piecewise_smooth
  rw [LogHolonomyPath.generalizedVolume, LogHolonomyPath.volumeIntegral,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hc : ∀ᵐ s : ℝ, s ∉ Set.range c :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.1 ((Set.finite_range c).measure_zero _)
  filter_upwards [hc] with s hs hI
  rw [Set.uIoc_of_le zero_le_one] at hI
  have hs1 : s < 1 := hI.2.lt_of_ne fun h => hs ⟨_, h1.trans h.symm⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), s ∈ Set.Ioo (c i.castSucc) (c i.succ) := by
    by_contra h
    push Not at h
    have hall : ∀ k : Fin (n + 2), c k < s := by
      intro k
      induction k using Fin.induction with
      | zero => exact h0 ▸ hI.1
      | succ i ih =>
        exact (not_lt.1 fun hl => h i ⟨ih, hl⟩).lt_of_ne fun he => hs ⟨_, he⟩
    exact (hall (Fin.last _)).not_gt (h1 ▸ hs1)
  have hd : DifferentiableAt ℝ γ.toFun s :=
    ((hsm i).contDiffAt (Icc_mem_nhds hi.1 hi.2)).differentiableAt (by simp)
  refine (volumeVariation_exp hd.fst hd.snd ?_).symm
  filter_upwards [Ioo_mem_nhds hI.1 hs1] with r hr using hp r ⟨hr.1.le, hr.2.le⟩

/-- The volume of the unknot does not vary: its curve is the line `l = 1`. -/
theorem volumeVariation_greatCircle (p : E → eigenvalueCurve Knot.SphereTube.greatCircle) (x : E) :
    volumeVariation p x = 0 := by
  have h (y : E) : (p y).1 0 = 1 := by
    simpa [sub_eq_zero] using
      (mem_eigenvalueCurve_iff Knot.isAPolynomial_greatCircle (p y).1).1 (p y).2
  ext v
  show 2 • regulatorForm (fun y => (p y).1 1) (fun y => (p y).1 0) x v = 0
  simp [regulatorForm_apply, h]

/-- The curve of the figure-eight knot. -/
theorem mem_eigenvalueCurve_figureEight (l m : ℂ) :
    ![l, m] ∈ eigenvalueCurve Knot.figureEight.toSphere ↔
      l = 1 ∨ m ^ 4 * l ^ 2 - (m ^ 8 - m ^ 6 - 2 * m ^ 4 - m ^ 2 + 1) * l + m ^ 4 = 0 := by
  rw [mem_eigenvalueCurve_iff Knot.isAPolynomial_figureEight_toSphere]
  simp [sub_eq_zero]

/-- The curve of the figure-eight knot has a path with `l = exp (it)` on which `m` is the golden
ratio for `t = 0`. The volume grows there with the speed `2 log m`. -/
theorem exists_volumeVariation_figureEight :
    ∃ p : ℝ → eigenvalueCurve Knot.figureEight.toSphere,
      DifferentiableAt ℝ (fun t => (p t).1) 0 ∧ (∀ t, (p t).1 0 = exp (t * I)) ∧
        (p 0).1 1 = Real.goldenRatio ∧ volumeVariation p 0 1 = 2 * Real.log Real.goldenRatio := by
  let s (t : ℝ) : ℝ := (1 + √(17 + 8 * Real.cos t)) / 2
  let M (t : ℝ) : ℝ := (s t + √(s t ^ 2 - 4)) / 2
  have hs (t : ℝ) : s t ^ 2 - s t - 4 = 2 * Real.cos t := by
    have h := Real.sq_sqrt (show 0 ≤ 17 + 8 * Real.cos t by linarith [Real.neg_one_le_cos t])
    simp only [s]
    linear_combination h / 4
  have hs2 (t : ℝ) : 2 ≤ s t := by
    have h : 3 ≤ √(17 + 8 * Real.cos t) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.neg_one_le_cos t])
    simp only [s]
    linarith
  have hM (t : ℝ) : M t ^ 2 - s t * M t + 1 = 0 := by
    have h := Real.sq_sqrt (show 0 ≤ s t ^ 2 - 4 by nlinarith [hs2 t])
    simp only [M]
    linear_combination h / 4
  have hM0 (t : ℝ) : 0 < M t := by
    have := hs2 t
    have := Real.sqrt_nonneg (s t ^ 2 - 4)
    simp only [M]
    linarith
  have hmem (t : ℝ) : ![exp (t * I), ((√(M t) : ℝ) : ℂ)] ∈
      eigenvalueCurve Knot.figureEight.toSphere := by
    refine (mem_eigenvalueCurve_figureEight _ _).2 (Or.inr ?_)
    have h1 : ((√(M t) : ℝ) : ℂ) ^ 2 = M t := by exact_mod_cast Real.sq_sqrt (hM0 t).le
    have h2 : (M t : ℂ) ^ 2 - s t * M t + 1 = 0 := by exact_mod_cast hM t
    have h3 : (s t : ℂ) ^ 2 - s t - 4 = 2 * cos t := by exact_mod_cast hs t
    have h4 : exp (t * I) ^ 2 - 2 * cos t * exp (t * I) + 1 = 0 := by
      rw [two_cos, neg_mul, exp_neg]
      have := exp_ne_zero (t * I)
      field_simp
      ring
    rw [show ((√(M t) : ℝ) : ℂ) ^ 8 = (((√(M t) : ℝ) : ℂ) ^ 2) ^ 4 by ring,
      show ((√(M t) : ℝ) : ℂ) ^ 6 = (((√(M t) : ℝ) : ℂ) ^ 2) ^ 3 by ring,
      show ((√(M t) : ℝ) : ℂ) ^ 4 = (((√(M t) : ℝ) : ℂ) ^ 2) ^ 2 by ring, h1]
    have h5 : (M t : ℂ) ^ 4 - M t ^ 3 - 2 * M t ^ 2 - M t + 1 = M t ^ 2 * (2 * cos t) := by
      rw [← h3]
      linear_combination ((M t : ℂ) ^ 2 + s t * M t + 1 - M t) * h2
    rw [h5]
    linear_combination (M t : ℂ) ^ 2 * h4
  have hs0 : s 0 = 3 := by
    have : √25 = (5 : ℝ) := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; simp
    simp only [s, Real.cos_zero]
    norm_num [this]
  have hm0 : √(M 0) = Real.goldenRatio := by
    rw [Real.sqrt_eq_iff_mul_self_eq (hM0 0).le Real.goldenRatio_pos.le, ← sq, Real.goldenRatio_sq]
    simp only [M, hs0, Real.goldenRatio]
    norm_num
    ring
  refine ⟨fun t => ⟨_, hmem t⟩, ?_, fun t => rfl, congrArg ofReal hm0, ?_⟩
  · refine differentiableAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact (ofRealCLM.differentiableAt.mul_const I).cexp
    · have h1 : DifferentiableAt ℝ s 0 :=
        (((Real.differentiable_cos.differentiableAt.const_mul 8).const_add 17).sqrt
          (by norm_num)).const_add 1 |>.div_const 2
      have h2 : DifferentiableAt ℝ M 0 :=
        (h1.add (((h1.pow 2).sub_const 4).sqrt (by rw [Pi.pow_apply, hs0]; norm_num))).div_const 2
      exact ofRealCLM.differentiableAt.comp 0 (h2.sqrt (hM0 0).ne')
  · have hl : fderiv ℝ (fun t : ℝ => exp (t * I)) 0 1 = I := by
      rw [fderiv_apply_one_eq_deriv]
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp.deriv
    show 2 • regulatorForm (fun t : ℝ => ((√(M t) : ℝ) : ℂ)) (fun t : ℝ => exp (t * I)) 0 1 = _
    rw [regulatorForm_apply, hl, hm0, norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le]
    simp

end Curve

end Published2.RegulatorForm.Sanity
