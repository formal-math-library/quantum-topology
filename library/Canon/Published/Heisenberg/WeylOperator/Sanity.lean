import Canon.Published.Heisenberg.WeylOperator
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.SchrodingerGenerator
import Mathlib

/-!
# Tests for Weyl operators

* The operator of `(p, q)` sends `f` to `x ↦ exp (2πi q · x + πi p · q) f (x + p)`. It is unitary,
  with the operator of `(-p, -q)` as its inverse.
* The product of the operators of `(p, q)` and `(p', q')` is `exp (πi (p · q' - p' · q))` times that
  of `(p + p', q + q')`. In particular translations and characters commute up to `exp (2πi p · q)`.
  In one variable the operators of `(1, 0)` and `(0, 1 / 2)` do not commute.
* The operators of `(0, t e_i / 2π)` and `(t e_i / 2π, 0)` are the unitary groups of the position
  `X i` and of the momentum `D i`. The operators of `(t p, t q)` form a unitary group, whose
  generator is `2π (p · D + q · X)` on Schwartz functions.
* In one variable the operator of `(1, 0)` moves the indicator of `[0, 1]` to that of `[-1, 0]`.
-/

noncomputable section

open MeasureTheory Real
open scoped SchwartzMap Topology

namespace Published.Heisenberg

namespace WeylOperatorSanity

open _root_.Schrodinger

variable {I : Type*} [Fintype I]

/-- **Value.** The operator of `(p, q)` sends `f` to `x ↦ exp (2πi q · x + πi p · q) f (x + p)`. -/
theorem coeFn_weylOperator (p q : I → ℝ) (f : L2 I) :
    (weylOperator p q f : (I → ℝ) → ℂ) =ᵐ[volume] fun x =>
      Complex.exp (2 * π * Complex.I * ∑ i, (q i : ℂ) * x i +
        π * Complex.I * ∑ i, (p i : ℂ) * q i) * f (x + p) := by
  rw [weylOperator, mul_apply_eq_comp]
  filter_upwards [coeFn_phase ⟨fun x => 2 * π * (q ⬝ᵥ x) + π * (p ⬝ᵥ q), by fun_prop⟩
    (translation p f), coeFn_translation p f] with x h1 h2
  rw [h1, h2]
  congr 2
  simp only [ContinuousMap.coe_mk, dotProduct]
  push_cast
  ring

/-- **Product.** The product of two Weyl operators is a Weyl operator up to a phase. -/
theorem weylOperator_mul (p q p' q' : I → ℝ) :
    weylOperator p q * weylOperator p' q' =
      Complex.exp (π * Complex.I * ∑ i, ((p i : ℂ) * q' i - p' i * q i)) •
        weylOperator (p + p') (q + q') := by
  ext f : 1
  refine Lp.ext ?_
  rw [mul_apply_eq_comp, smul_apply]
  have hq := (measurePreserving_add_right (volume : Measure (I → ℝ)) p).quasiMeasurePreserving
  filter_upwards [coeFn_weylOperator p q (weylOperator p' q' f),
    hq.ae_eq_comp (coeFn_weylOperator p' q' f),
    Lp.coeFn_smul (Complex.exp (π * Complex.I * ∑ i, ((p i : ℂ) * q' i - p' i * q i)))
      (weylOperator (p + p') (q + q') f),
    coeFn_weylOperator (p + p') (q + q') f] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, add_assoc x p p']
  congr 2
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- **Unit.** The operator of the origin is the identity. -/
theorem weylOperator_zero : weylOperator (0 : I → ℝ) 0 = 1 := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_weylOperator (0 : I → ℝ) 0 f] with x h1
  rw [h1]
  simp

/-- **Inverse.** The operators of `(p, q)` and `(-p, -q)` are inverse to each other. -/
theorem weylOperator_mul_neg (p q : I → ℝ) : weylOperator p q * weylOperator (-p) (-q) = 1 := by
  rw [weylOperator_mul, add_neg_cancel, add_neg_cancel, weylOperator_zero]
  simp [mul_comm]

/-- **Isometry.** The operators preserve the norm; being invertible, they are unitary. -/
theorem norm_weylOperator_apply (p q : I → ℝ) (f : L2 I) : ‖weylOperator p q f‖ = ‖f‖ := by
  rw [weylOperator, mul_apply_eq_comp, norm_phase_apply, norm_translation_apply]

/-- **Canonical commutation relation.** Translations and characters commute up to
`exp (2πi p · q)`. -/
theorem weylOperator_mul_comm (p q : I → ℝ) :
    weylOperator p 0 * weylOperator 0 q =
      Complex.exp (2 * π * Complex.I * ∑ i, (p i : ℂ) * q i) •
        (weylOperator 0 q * weylOperator p 0) := by
  rw [weylOperator_mul, weylOperator_mul, smul_smul, ← Complex.exp_add, zero_add, add_zero,
    zero_add, add_zero]
  congr 2
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.zero_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- **One-parameter group.** The operators of `(t p, t q)` form a strongly continuous unitary group.
-/
theorem unitaryGroup_weylOperator (p q : I → ℝ) :
    UnitaryGroup fun t : ℝ => weylOperator (t • p) (t • q) := by
  have h := unitaryGroup_phase_translation (∑ i, (2 * π * q i) •
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)) p (π * (p ⬝ᵥ q)) (by
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
  refine (funext fun t => ?_ : _ = fun t : ℝ => weylOperator (t • p) (t • q)) ▸ h
  rw [weylOperator]
  congr 2
  ext x
  simp only [ContinuousMap.coe_mk, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Pi.smul_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- A linear form, as a function with complex values, has temperate growth. -/
theorem hasTemperateGrowth_sum (q : I → ℝ) :
    (fun x : I → ℝ => 2 * π * Complex.I * ∑ i, (q i : ℂ) * x i).HasTemperateGrowth := by
  have h : (fun x : I → ℝ => 2 * π * Complex.I * ∑ i, (q i : ℂ) * x i) =
      ((2 * π * Complex.I) • ∑ i, (q i : ℂ) • Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ) : (I → ℝ) →L[ℝ] ℂ) := by
    ext x
    simp
  rw [h]
  exact ContinuousLinearMap.hasTemperateGrowth _

/-- **Exponential.** On Schwartz functions the derivative at `t = 0` of the operators of `(t p, t
q)` is `∂_p + 2πi q · x`, which is `2πi (p · D + q · X)` for `D i = (2πi)⁻¹ ∂/∂x i`. -/
theorem hasDerivAt_weylOperator (p q : I → ℝ) (f : 𝓢(I → ℝ, ℂ)) :
    HasDerivAt (fun t : ℝ => weylOperator (t • p) (t • q) (f.toLp 2 volume))
      ((LineDeriv.lineDerivOp p f).toLp 2 volume +
        (SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => 2 * π * Complex.I * ∑ i, (q i : ℂ) * x i)
          f).toLp 2 volume) 0 := by
  set φ : C(I → ℝ, ℝ) := ⟨fun x => 2 * π * (q ⬝ᵥ x), by fun_prop⟩ with hφ
  set g : (I → ℝ) → ℂ := fun x => 2 * π * Complex.I * ∑ i, (q i : ℂ) * x i with hg
  have hgφ : ∀ x, g x = Complex.I * (φ x : ℂ) := fun x => by
    simp only [hg, hφ, ContinuousMap.coe_mk, dotProduct]
    push_cast
    ring
  have hgt : g.HasTemperateGrowth := hasTemperateGrowth_sum q
  set f₀ : L2 I := f.toLp 2 volume with hf₀
  set a : L2 I := (LineDeriv.lineDerivOp p f).toLp 2 volume with ha
  set b : L2 I := (SchwartzMap.smulLeftCLM ℂ g f).toLp 2 volume with hb
  set P : ℝ → L2 I →L[ℂ] L2 I := fun t => phase ⟨fun x => t * φ x, by fun_prop⟩ with hP
  have hP' : HasDerivAt (fun t : ℝ => P t f₀) b 0 := by
    refine hasDerivAt_phase (b := -(SchwartzMap.smulLeftCLM ℂ g
      (SchwartzMap.smulLeftCLM ℂ g f)).toLp 2 volume) ?_ ?_
    · filter_upwards [(SchwartzMap.smulLeftCLM ℂ g f).coeFn_toLp 2 volume,
        f.coeFn_toLp 2 volume] with x h1 h2
      rw [hb, h1, hf₀, h2, SchwartzMap.smulLeftCLM_apply_apply hgt, hgφ, smul_eq_mul]
    · filter_upwards [Lp.coeFn_neg ((SchwartzMap.smulLeftCLM ℂ g
        (SchwartzMap.smulLeftCLM ℂ g f)).toLp 2 volume), (SchwartzMap.smulLeftCLM ℂ g
        (SchwartzMap.smulLeftCLM ℂ g f)).coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, Pi.neg_apply, h2, hf₀, h3, SchwartzMap.smulLeftCLM_apply_apply hgt,
        SchwartzMap.smulLeftCLM_apply_apply hgt, hgφ, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_mul_mul_comm, Complex.I_mul_I]
      ring
  have hP0 : P 0 = 1 := by
    ext u : 1
    refine Lp.ext ?_
    filter_upwards [coeFn_phase ⟨fun x => (0 : ℝ) * φ x, by fun_prop⟩ u] with x h1
    rw [hP, h1]
    simp
  have hPc : Filter.Tendsto (fun t => P t a) (𝓝[≠] 0) (𝓝 a) := by
    have h : Continuous fun t => P t a := Lp.continuous_circleMul
      (h := fun t : ℝ => Circle.exp.comp ⟨fun x => t * φ x, by fun_prop⟩)
      (fun x => Circle.exp.continuous.comp (by fun_prop : Continuous fun t : ℝ => t * φ x)) a
    have := h.tendsto 0
    simp only [hP0, one_apply_eq_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hT := hasDerivAt_translation f p
  have hPT : HasDerivAt (fun t : ℝ => P t (translation (t • p) f₀)) (a + b) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hT hP' ⊢
    have h1 : Filter.Tendsto (fun t : ℝ => P t (t⁻¹ • (translation ((0 + t) • p) f₀ -
        translation ((0 : ℝ) • p) f₀))) (𝓝[≠] 0) (𝓝 a) := by
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hT).add
        (tendsto_iff_norm_sub_tendsto_zero.1 hPc)
      rw [add_zero] at h2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h2
      calc _ = ‖P t (t⁻¹ • (translation ((0 + t) • p) f₀ - translation ((0 : ℝ) • p) f₀) - a) +
            (P t a - a)‖ := by rw [map_sub]; congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_phase_apply _ _).le le_rfl)
    refine (h1.add hP').congr fun t => ?_
    have hT0 : translation ((0 : ℝ) • p) f₀ = f₀ := by
      refine Lp.ext ?_
      filter_upwards [coeFn_translation ((0 : ℝ) • p) f₀] with x h1
      rw [h1]
      simp
    rw [zero_add, hT0, hP0, one_apply_eq_self, (P t).map_smul_of_tower, map_sub, ← smul_add]
    congr 1
    abel
  have hs : HasDerivAt (fun t : ℝ => Complex.exp (((t ^ 2 * (π * (p ⬝ᵥ q)) : ℝ) : ℂ) * Complex.I))
      0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * (π * (p ⬝ᵥ q))) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (π * (p ⬝ᵥ q))
    simpa using (h1.ofReal_comp.mul_const Complex.I).cexp
  have h := hs.fun_smul hPT
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_smul, zero_smul, add_zero] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  refine Lp.ext ?_
  filter_upwards [coeFn_phase
      ⟨fun x => 2 * π * ((t • q) ⬝ᵥ x) + π * ((t • p) ⬝ᵥ (t • q)), by fun_prop⟩
      (translation (t • p) f₀), Lp.coeFn_smul (Complex.exp (((t ^ 2 * (π * (p ⬝ᵥ q)) : ℝ) : ℂ) *
      Complex.I)) (P t (translation (t • p) f₀)), coeFn_phase ⟨fun x => t * φ x, by fun_prop⟩
      (translation (t • p) f₀)] with x h1 h2 h3
  rw [weylOperator, mul_apply_eq_comp, h1, h2, Pi.smul_apply, smul_eq_mul, hP, h3, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  simp only [hφ, ContinuousMap.coe_mk, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

variable [DecidableEq I]

/-- **Position.** The operator of `(0, t e_i / 2π)` is `exp (i t X i)`, the multiplication by
`exp (i t x_i)`. -/
theorem weylOperator_zero_single (i : I) (t : ℝ) :
    weylOperator 0 (Pi.single i (t / (2 * π))) = positionGroup i t := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_weylOperator 0 (Pi.single i (t / (2 * π))) f,
    coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ f] with x h1 h2
  rw [h1, positionGroup, h2, add_zero, Finset.sum_eq_single i]
  · have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    congr 2
    simp
    field_simp
  · intro j _ hj
    simp [hj]
  · simp

/-- **Momentum.** The operator of `(t e_i / 2π, 0)` is `exp (i t D i)`, the translation of `x_i` by
`t / 2π`. -/
theorem weylOperator_single_zero (i : I) (t : ℝ) :
    weylOperator (Pi.single i (t / (2 * π))) 0 = momentumGroup i t := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_weylOperator (Pi.single i (t / (2 * π))) 0 f,
    coeFn_translation (Pi.single i (t / (2 * π))) f] with x h1 h2
  rw [h1, momentumGroup, h2]
  simp

omit [Fintype I] [DecidableEq I] in
/-- **Commuting points.** In one variable the operators of `(1, 0)` and `(0, 1)` commute. -/
theorem weylOperator_one_comm :
    weylOperator (1 : Unit → ℝ) 0 * weylOperator 0 1 = weylOperator 0 1 * weylOperator 1 0 := by
  rw [weylOperator_mul_comm]
  simp [Complex.exp_two_pi_mul_I]

omit [Fintype I] [DecidableEq I] in
/-- **Anticommuting points.** In one variable the operators of `(1, 0)` and `(0, 1 / 2)` do not
commute: the two products differ by a sign. -/
theorem weylOperator_half_ne :
    weylOperator (1 : Unit → ℝ) 0 * weylOperator 0 (fun _ => 1 / 2) ≠
      weylOperator 0 (fun _ => 1 / 2) * weylOperator (1 : Unit → ℝ) 0 := by
  intro h
  have h1 := weylOperator_mul_comm (1 : Unit → ℝ) fun _ => 1 / 2
  rw [h, show 2 * π * Complex.I * ∑ i : Unit, ((1 : Unit → ℝ) i : ℂ) * ((1 / 2 : ℝ) : ℂ) =
    π * Complex.I by simp; ring, Complex.exp_pi_mul_I, neg_one_smul, eq_neg_iff_add_eq_zero,
    ← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h1
  set f : L2 Unit := indicatorConstLp 2
    (measurableSet_Icc (a := (0 : Unit → ℝ)) (b := 1)) isCompact_Icc.measure_ne_top (1 : ℂ) with hf
  have h2 : ‖f‖ = 0 := by
    rw [← norm_weylOperator_apply 1 0 f, ← norm_weylOperator_apply 0 (fun _ => 1 / 2),
      ← mul_apply_eq_comp, h1]
    simp
  rw [hf, norm_indicatorConstLp (by norm_num) (by norm_num)] at h2
  simp [measureReal_def, Real.volume_Icc_pi] at h2

omit [Fintype I] [DecidableEq I] in
/-- **Example.** In one variable the operator of `(1, 0)` sends the indicator of `[0, 1]` to that of
`[-1, 0]`. -/
theorem weylOperator_one_zero_indicator :
    (weylOperator (1 : Unit → ℝ) 0 (indicatorConstLp 2
        (measurableSet_Icc (a := (0 : Unit → ℝ)) (b := 1)) isCompact_Icc.measure_ne_top (1 : ℂ))) =
      indicatorConstLp 2 (measurableSet_Icc (a := (-1 : Unit → ℝ)) (b := 0))
        isCompact_Icc.measure_ne_top (1 : ℂ) := by
  refine Lp.ext ?_
  have hq := (measurePreserving_add_right (volume : Measure (Unit → ℝ)) 1).quasiMeasurePreserving
  filter_upwards [coeFn_weylOperator (1 : Unit → ℝ) 0 (indicatorConstLp 2
      (measurableSet_Icc (a := (0 : Unit → ℝ)) (b := 1)) isCompact_Icc.measure_ne_top (1 : ℂ)),
    hq.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure (Unit → ℝ)))
      (hs := measurableSet_Icc (a := (0 : Unit → ℝ)) (b := 1))
      (hμs := isCompact_Icc.measure_ne_top) (c := (1 : ℂ))),
    indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure (Unit → ℝ)))
      (hs := measurableSet_Icc (a := (-1 : Unit → ℝ)) (b := 0))
      (hμs := isCompact_Icc.measure_ne_top) (c := (1 : ℂ))] with x h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  have hx : x + 1 ∈ Set.Icc (0 : Unit → ℝ) 1 ↔ x ∈ Set.Icc (-1 : Unit → ℝ) 0 := by
    simp only [Set.mem_Icc, add_le_iff_nonpos_left, neg_le_iff_add_nonneg]
  by_cases h : x ∈ Set.Icc (-1 : Unit → ℝ) 0
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hx.2 h)]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hx.1 h)]

end WeylOperatorSanity

end Published.Heisenberg

end
