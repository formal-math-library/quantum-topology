import Canon.Quantum.Lattice.SpectralFlow
import Canon.Quantum.GroundSpace
import Canon.Lemmas.Analysis.FilterFunction
import Canon.Lemmas.Analysis.StretchedExpWeight
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Lemmas.Quantum.Lattice.Weights
import Canon.Lemmas.Analysis.WeightPrimitive
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.SpectralFlowBasics
import Canon.Lemmas.Quantum.Lattice.SpectralProjection
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Tests for the spectral flow

Weights exist and changed ones fail; weights need not be even; the tail function of box functions
is computed and, for an even weight, has transform `i / ω` outside the band; so the generator
divides an off-diagonal element by its frequency; the propagator is ordered as `U' = -i D U`, is
unitary, unique and there exactly for self-adjoint generators; every solution of the equation is
one; the flow is the conjugation `a ↦ U* a U` for `-i U' = D U`, so a cocycle of automorphisms, and
for the function of a weight it carries the projection below a gap back to its initial value; the projection below a gap has
the derivative `i [D, P]`; the spectral projection is that of a closed half-line.
-/

namespace Quantum.SpectralFlow.Sanity

open MeasureTheory Set Complex

/-- Weights exist at every gap. -/
theorem exists_isWeight {γ : ℝ} (hγ : 0 < γ) : ∃ w, IsWeight γ w ∧ ∀ t, w (-t) = w t := by
  obtain ⟨g, hc, he, -, hm, h1, hf⟩ := exists_even_kernel_fourier_eq_zero hγ
  refine ⟨g, ⟨(hm 0).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => by simp), h1,
    fun ω hω => ?_⟩, he⟩
  rw [← hf (-ω) (by rwa [abs_neg])]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  push_cast
  ring_nf

/-- The zero function is no weight. -/
theorem not_isWeight_zero (γ : ℝ) : ¬ IsWeight γ 0 := fun h => by simpa using h.integral_eq_one

/-- A weight moved in time is a weight, so weights need not be even. -/
theorem isWeight_translate {γ : ℝ} {w : ℝ → ℝ} (h : IsWeight γ w) (a : ℝ) :
    IsWeight γ fun t => w (t - a) := by
  refine ⟨h.integrable.comp_sub_right a, ?_, fun ω hω => ?_⟩
  · rw [integral_sub_right_eq_self w a]
    exact h.integral_eq_one
  · have e : ∀ t : ℝ, (w (t - a) : ℂ) * exp (-(I * ω * t)) =
        (fun u : ℝ => exp (-(I * ω * a)) * ((w u : ℂ) * exp (-(I * ω * u)))) (t - a) := fun t => by
      simp only
      rw [mul_left_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [integral_congr_ae (ae_of_all _ e), integral_sub_right_eq_self (fun u : ℝ =>
      exp (-(I * ω * a)) * ((w u : ℂ) * exp (-(I * ω * u)))), integral_const_mul,
      h.fourier_eq_zero ω hω, mul_zero]

/-- The box of width two and integral one. -/
noncomputable def box : ℝ → ℝ :=
  indicator (Ioc (-1) 1) fun _ => 1 / 2

/-- The box, whose transform is `sin ω / ω`, is no weight. -/
theorem not_isWeight_box : ¬ IsWeight 1 box := by
  intro h
  have h3 := h.fourier_eq_zero 3 (by norm_num)
  have e : ∀ t : ℝ, (box t : ℂ) * exp (-(I * (3 : ℝ) * t)) =
      indicator (Ioc (-1 : ℝ) 1) (fun s : ℝ => (1 / 2 : ℂ) * exp (-(3 * I) * s)) t := fun t => by
    by_cases ht : t ∈ Ioc (-1 : ℝ) 1
    · rw [box, indicator_of_mem ht, indicator_of_mem ht]
      push_cast
      ring_nf
    · rw [box, indicator_of_notMem ht, indicator_of_notMem ht]
      simp
  rw [integral_congr_ae (ae_of_all _ e), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (by simp)] at h3
  have := Real.sin_pos_of_pos_of_lt_pi three_pos Real.pi_gt_three
  simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im] at h3
  linarith

/-- The tail function of the box: `(1 - |t|) / 2` with the sign of `t` inside, one half at the
origin, zero outside. -/
theorem filter_box :
    filter box (1 / 2) = 1 / 4 ∧ filter box (-(1 / 2)) = -(1 / 4) ∧ filter box 2 = 0 ∧
      filter box 0 = 1 / 2 := by
  have key : ∀ a : ℝ, 0 ≤ a → ∫ u in Ioi a, box u = max (1 - a) 0 / 2 := fun a ha => by
    have hi : Ioi a ∩ Ioc (-1) 1 = Ioc a 1 :=
      ext fun u => ⟨fun h => ⟨h.1, h.2.2⟩,
        fun h => ⟨h.1, (by linarith : (-1 : ℝ) < a).trans h.1, h.2⟩⟩
    rw [box, setIntegral_indicator measurableSet_Ioc, setIntegral_const, hi, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal']
    rw [smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [filter, if_pos (by norm_num), key _ (by norm_num)]
    norm_num
  · have hi : Iic (-(1 / 2) : ℝ) ∩ Ioc (-1) 1 = Ioc (-1) (-(1 / 2)) :=
      ext fun u => ⟨fun h => ⟨h.2.1, h.1⟩,
        fun h => ⟨h.2, h.1, h.2.trans (by norm_num)⟩⟩
    rw [filter, if_neg (by norm_num), box, setIntegral_indicator measurableSet_Ioc,
      setIntegral_const, hi, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']
    norm_num
  · rw [filter, if_pos zero_le_two, key _ zero_le_two]
    norm_num
  · rw [filter, if_pos le_rfl, key _ le_rfl]
    norm_num

/-- Left of the origin only the values to the left count, whether or not the weight is even: the
box on `(0, 1]` has tail function zero there, that on `(-1, 0]` minus the length passed. -/
theorem filter_side_boxes :
    filter (indicator (Ioc 0 1) fun _ => 1) (-(1 / 2)) = 0 ∧
      filter (indicator (Ioc (-1) 0) fun _ => 1) (-(1 / 2)) = -(1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [filter, if_neg (by norm_num), neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      indicator_of_notMem (fun h => by linarith [h.1, mem_Iic.1 hu]) _
  · have hi : Iic (-(1 / 2) : ℝ) ∩ Ioc (-1) 0 = Ioc (-1) (-(1 / 2)) :=
      ext fun u => ⟨fun h => ⟨h.2.1, h.1⟩,
        fun h => ⟨h.2, h.1, h.2.trans (by norm_num)⟩⟩
    rw [filter, if_neg (by norm_num), setIntegral_indicator measurableSet_Ioc,
      setIntegral_const, hi, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']
    norm_num

/-- For an even weight the tail function is odd off the origin. -/
theorem filter_odd {w : ℝ → ℝ} (heven : ∀ t, w (-t) = w t) {t : ℝ} (ht : t ≠ 0) :
    filter w (-t) = -filter w t := by
  rw [filter_eq_sign_mul heven ht, filter_eq_sign_mul heven (neg_ne_zero.2 ht),
    weightPrimitive_neg w t]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- For commuting `H` and `H'` the generator is `(∫ W) H'`. -/
theorem generator_commute (W : ℝ → ℝ) {H H' : A} (h : Commute H H') :
    generator W H H' = (∫ t, (W t : ℂ)) • H' := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [generator, ← integral_smul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [((h.smul_left (I * (t : ℂ))).exp_left).eq, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, mul_one]

/-- An element of frequency `ω`, `[H, B] = ω B`, is multiplied by the transform of `W` at `ω`. -/
theorem generator_frequency (W : ℝ → ℝ) {ω : ℝ} {H B : A}
    (hB : H * B = B * (H + (ω : ℂ) • 1)) :
    generator W H B = (∫ t, (W t : ℂ) * exp (I * ω * t)) • B := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [generator, ← integral_smul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  have hs : SemiconjBy B ((I * t) • H + (I * ω * t) • 1) ((I * t) • H) := by
    rw [SemiconjBy, smul_mul_assoc, hB]
    simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_smul]
    congr 2
    ring
  rw [← hs.exp_right.eq, mul_assoc,
    ← NormedSpace.exp_add_of_commute (((Commute.refl _).add_left
      ((Commute.one_left _).smul_left _)).neg_right), add_comm _ ((I * ω * t) • (1 : A)),
    add_neg_cancel_right, ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
    ← exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul]

/-- The propagator of zero is constant. -/
theorem isPropagator_zero_iff {A : Type*} [CStarAlgebra A] (c : A) :
    IsPropagator (fun _ => 0) 0 (fun _ => c) ↔ c = 1 :=
  ⟨fun h => h.apply_self, fun h =>
    ⟨left_mem_Icc.2 zero_le_one, fun t _ => by subst h; exact one_mem _, h,
      fun t _ => by simpa using hasDerivWithinAt_const t _ c⟩⟩

/-- For a constant scalar generator the propagator is `exp (-i (t - s))`. -/
theorem isPropagator_exp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPropagator (fun _ => (1 : ℂ)) s fun t => exp (-I * (t - s)) := by
  refine ⟨hs, fun t _ => ?_, by simp, fun t _ => ?_⟩
  · rw [Unitary.mem_iff_self_mul_star, ← starRingEnd_apply, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal]
    rw [show -I * ((t : ℂ) - s) + -(-I) * ((t : ℂ) - s) = 0 by ring, Complex.exp_zero]
  · have := ((((hasDerivAt_id (t : ℂ)).sub_const (s : ℂ)).const_mul (-I)).cexp).comp_ofReal
    simpa [mul_comm] using this.hasDerivWithinAt

/-- A matrix of size two as an operator. -/
noncomputable abbrev op (a b c d : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![a, b; c, d]

open scoped CStarAlgebra in
/-- A propagator not commuting with its generator:
`U t = !![cos t, -sin t; exp (i t) sin t, exp (i t) cos t]` solves `U' = -i D U` for the
self-adjoint `D t = !![0, -i exp (-i t); i exp (i t), -1]`. -/
theorem isPropagator_mixing :
    IsPropagator (fun t : ℝ => op 0 (-I * exp (-(I * t))) (I * exp (I * t)) (-1)) 0
      fun t : ℝ => op (Complex.cos t) (-Complex.sin t) (exp (I * t) * Complex.sin t)
        (exp (I * t) * Complex.cos t) := by
  have he : ∀ t : ℝ, exp (-(I * t)) * exp (I * t) = 1 := fun t => by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine ⟨left_mem_Icc.2 zero_le_one, fun t _ => ?_, ?_, fun t _ => ?_⟩
  · rw [Unitary.mem_iff]
    simp only [op, ← map_star, ← map_mul, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2))]
    have hc : (starRingEnd ℂ) (exp (I * t)) = exp (-(I * t)) := by
      rw [← Complex.exp_conj]; simp
    have hne := Complex.exp_ne_zero (I * t)
    constructor <;> congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hc, ← Complex.cos_conj, ← Complex.sin_conj,
        Complex.exp_neg] <;>
      field_simp <;> ring_nf <;> linear_combination Complex.sin_sq_add_cos_sq (t : ℂ)
  · show Matrix.toEuclideanCLM (𝕜 := ℂ) _ = 1
    simp [← Matrix.one_fin_two]
  have e : ∀ a b c d : ℂ, op a b c d = a • op 1 0 0 0 + b • op 0 1 0 0 + c • op 0 0 1 0 +
      d • op 0 0 0 1 := fun a b c d => by
    simp only [op, ← map_smul, ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hv : (-I) • (op 0 (-I * exp (-(I * t))) (I * exp (I * t)) (-1) *
      op (Complex.cos t) (-Complex.sin t) (exp (I * t) * Complex.sin t)
        (exp (I * t) * Complex.cos t)) =
      op (-Complex.sin t) (-Complex.cos t) (exp (I * t) * (I * Complex.sin t + Complex.cos t))
        (exp (I * t) * (I * Complex.cos t - Complex.sin t)) := by
    simp only [op, ← map_mul, ← map_smul, Matrix.mul_fin_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (Complex.sin t * exp (-(I * t)) * exp (I * t)) * I_sq -
        Complex.sin t * he t
    · linear_combination (Complex.cos t * exp (-(I * t)) * exp (I * t)) * I_sq -
        Complex.cos t * he t
    · linear_combination (-(exp (I * t) * Complex.cos t)) * I_sq
    · linear_combination (exp (I * t) * Complex.sin t) * I_sq
  rw [hv, e]
  have hc : HasDerivAt (fun x : ℝ => Complex.cos x) (-Complex.sin t) t :=
    (Complex.hasDerivAt_cos (t : ℂ)).comp_ofReal
  have hs : HasDerivAt (fun x : ℝ => Complex.sin x) (Complex.cos t) t :=
    (Complex.hasDerivAt_sin (t : ℂ)).comp_ofReal
  have hx : HasDerivAt (fun x : ℝ => exp (I * x)) (exp (I * t) * I) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul I).cexp.comp_ofReal
  have h := (((hc.smul_const (op 1 0 0 0)).add (hs.neg.smul_const (op 0 1 0 0))).add
    ((hx.mul hs).smul_const (op 0 0 1 0))).add ((hx.mul hc).smul_const (op 0 0 0 1))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => e _ _ _ _)).congr_deriv ?_
    |>.hasDerivWithinAt
  congr 2 <;> first | rfl | ring_nf

variable {ι : Type*} [Fintype ι]

/-- A scalar operator: the half-line is closed and unbounded below. -/
theorem spectralProjection_scalar {c μ : ℝ} :
    (c ≤ μ → spectralProjection ((c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) (Iic μ)
        = 1) ∧
      (μ < c → spectralProjection ((c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) (Iic μ)
        = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs : (⨆ e ∈ Iic μ, Module.End.eigenspace (((c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ]
        EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (e : ℂ)) = ⊤ :=
      eq_top_iff.2 (le_iSup₂_of_le c (mem_Iic.2 h) fun v _ => by
        simp)
    simp only [spectralProjection, hs]
    exact Submodule.starProjection_top'
  · have hs : (⨆ e ∈ Iic μ, Module.End.eigenspace (((c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ]
        EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (e : ℂ)) = ⊥ :=
      eq_bot_iff.2 (iSup₂_le fun e he v hv => by
        rw [Module.End.mem_eigenspace_iff] at hv
        by_contra hv0
        have := smul_left_injective ℂ hv0 (by simpa using hv.symm : (e : ℂ) • v = (c : ℂ) • v)
        exact absurd (Complex.ofReal_inj.1 this) ((mem_Iic.1 he).trans_lt h).ne)
    simp only [spectralProjection, hs]
    exact Submodule.starProjection_bot

/-- For a self-adjoint operator the spectral projection at the lowest spectral value is the
projection onto the ground space. -/
theorem spectralProjection_sInf_spectrum {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH : IsSelfAdjoint H) :
    spectralProjection H (Iic (sInf (spectrum ℝ H))) = (groundSpace H).starProjection :=
  (spectralProjection_eq_gapProjection hH _).trans
    (starProjection_groundSpace_eq_gapProjection hH).symm

end Quantum.SpectralFlow.Sanity

namespace Quantum.SpectralFlow.Sanity

open MeasureTheory Set Complex Filter
open scoped Topology InnerProductSpace

/-! ### The band and the sides of a weight -/

section Band

variable {γ : ℝ} {w : ℝ → ℝ}

theorem continuous_transform (hw : Integrable w) :
    Continuous fun ω : ℝ => ∫ t, (w t : ℂ) * exp (-(I * ω * t)) := by
  refine continuous_of_dominated (bound := fun t => |w t|) (fun ω => ?_) (fun ω => ?_) hw.abs
    (.of_forall fun t => by fun_prop)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
      (by fun_prop)
  · refine .of_forall fun t => ?_
    simp [Complex.norm_exp]

theorem transform_neg (heven : ∀ t, w (-t) = w t) (ω : ℝ) :
    ∫ t, (w t : ℂ) * exp (-(I * ((-ω : ℝ) : ℂ) * t)) = ∫ t, (w t : ℂ) * exp (-(I * ω * t)) := by
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [heven t]

/-- The transform vanishes off the open band in the other sign convention too. -/
theorem transform_eq_zero_of_le (hw : IsWeight γ w) {ω : ℝ} (hω : γ ≤ |ω|) :
    ∫ t, (w t : ℂ) * exp (I * ω * t) = 0 := by
  rw [← hw.fourier_eq_zero (-ω) (by rwa [abs_neg])]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp

theorem isWeight_mono (hw : IsWeight γ w) {γ' : ℝ} (h : γ ≤ γ') : IsWeight γ' w :=
  ⟨hw.integrable, hw.integral_eq_one, fun ω hω => hw.fourier_eq_zero ω (h.trans hω)⟩

theorem transform_scale {c : ℝ} (hc : 0 < c) (w : ℝ → ℝ) (ω : ℝ) :
    ∫ t, ((c * w (c * t) : ℝ) : ℂ) * exp (-(I * ω * t)) =
      ∫ t, (w t : ℂ) * exp (-(I * ((ω / c : ℝ) : ℂ) * t)) := by
  have h := Measure.integral_comp_mul_left
    (fun t : ℝ => (c : ℂ) * ((w t : ℂ) * exp (-(I * ((ω / c : ℝ) : ℂ) * t)))) c
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  calc ∫ t, ((c * w (c * t) : ℝ) : ℂ) * exp (-(I * ω * t))
      = ∫ t, (c : ℂ) * ((w (c * t) : ℂ) * exp (-(I * ((ω / c : ℝ) : ℂ) * ((c * t : ℝ) : ℂ)))) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        push_cast
        rw [mul_assoc]
        congr 3
        field_simp
    _ = _ := by
        rw [h, integral_const_mul, abs_of_pos (inv_pos.2 hc), Complex.real_smul,
          Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

/-- A weight squeezed in time by `c` is a weight at the gap `c γ`. -/
theorem isWeight_scale (hw : IsWeight γ w) {c : ℝ} (hc : 0 < c) :
    IsWeight (c * γ) fun t => c * w (c * t) := by
  refine ⟨(hw.integrable.comp_mul_left' hc.ne').const_mul c,
    ?_, fun ω hω => ?_⟩
  · rw [integral_const_mul, Measure.integral_comp_mul_left, hw.integral_eq_one, smul_eq_mul,
      mul_one, abs_of_pos (inv_pos.2 hc), mul_inv_cancel₀ hc.ne']
  · rw [transform_scale hc]
    apply hw.fourier_eq_zero
    rw [abs_div, abs_of_pos hc, le_div_iff₀ hc]
    linarith

/-- For every gap there is a weight whose band is no narrower than the gap. -/
theorem exists_isWeight_sharp (hγ : 0 < γ) :
    ∃ w, IsWeight γ w ∧ ∀ γ' < γ, ∃ ω : ℝ, γ' < |ω| ∧
      ∫ t, (w t : ℂ) * exp (-(I * ω * t)) ≠ 0 := by
  obtain ⟨w, hw, heven⟩ := exists_isWeight hγ
  set f : ℝ → ℂ := fun ω => ∫ t, (w t : ℂ) * exp (-(I * ω * t)) with hf
  have hf0 : f 0 = 1 := by
    simp only [hf, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal, hw.integral_eq_one, Complex.ofReal_one]
  set S := {x : ℝ | 0 ≤ x ∧ f x ≠ 0} with hS
  have hbdd : BddAbove S := ⟨γ, fun x hx => le_of_not_gt fun h =>
    hx.2 (hw.fourier_eq_zero x (by rw [abs_of_nonneg hx.1]; exact h.le))⟩
  have hne : S.Nonempty := ⟨0, le_rfl, by rw [hf0]; exact one_ne_zero⟩
  set s := sSup S
  have hs : 0 < s := by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ f x ≠ 0 :=
      (eventually_mem_nhdsWithin.mono fun x hx => hx).and
        (nhdsWithin_le_nhds ((continuous_transform hw.integrable).continuousAt.eventually_ne
          (by rw [show (∫ t, (w t : ℂ) * exp (-(I * (0 : ℝ) * t))) = 1 from hf0]
              exact one_ne_zero)))
    obtain ⟨x, hx0, hx⟩ := hev.exists
    exact hx0.trans_le (le_csSup hbdd ⟨hx0.le, hx⟩)
  have hzero : ∀ x : ℝ, s < |x| → f x = 0 := fun x hx => by
    by_contra h
    have habs : f |x| = f x := by
      rcases abs_choice x with h | h <;> rw [h]
      exact transform_neg heven x
    exact hx.not_ge (le_csSup hbdd ⟨abs_nonneg x, habs ▸ h⟩)
  have hw' : IsWeight s w := by
    refine ⟨hw.integrable, hw.integral_eq_one, fun x hx => ?_⟩
    have hcl : {x : ℝ | s ≤ |x|} ⊆ {x | f x = 0} := by
      refine Subset.trans (fun y hy => ?_) ((isClosed_eq (continuous_transform hw.integrable)
        continuous_const).closure_subset_iff.2 (show {x : ℝ | s < |x|} ⊆ {x | f x = 0} from hzero))
      rcases (show s ≤ |y| from hy).lt_or_eq with h | h
      · exact subset_closure h
      · rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0] at h
          exact closure_mono (show Ioi y ⊆ {x : ℝ | s < |x|} from fun z hz =>
            h.trans_lt ((mem_Ioi.1 hz).trans_le (le_abs_self z))) (by simp [closure_Ioi])
        · rw [abs_of_nonpos hy0] at h
          exact closure_mono (show Iio y ⊆ {x : ℝ | s < |x|} from fun z hz =>
            h.trans_lt ((neg_lt_neg (mem_Iio.1 hz)).trans_le (neg_le_abs z)))
            (by simp [closure_Iio])
    exact hcl hx
  have hc : 0 < γ / s := div_pos hγ hs
  refine ⟨_, by simpa [div_mul_cancel₀ γ hs.ne'] using isWeight_scale hw' hc, fun γ' hγ' => ?_⟩
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup hne
    (show γ' / (γ / s) < s by rw [div_lt_iff₀ hc, mul_div_cancel₀ γ hs.ne']; exact hγ')
  refine ⟨x * (γ / s), ?_, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg hx.1 hc.le), ← div_lt_iff₀ hc]
    exact hlt
  · rw [transform_scale hc, mul_div_cancel_right₀ x hc.ne']
    exact hx.2

/-- An even weight has half of its integral on each side of the origin. -/
theorem integral_Ioi_zero (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t) :
    ∫ u in Ioi 0, w u = 1 / 2 := by
  have h : ∫ u in Iic 0, w u = ∫ u in Ioi 0, w u := by
    simpa [heven] using integral_comp_neg_Iic (0 : ℝ) w
  have h1 := hw.integral_eq_one
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hw.integrable.integrableOn
    hw.integrable.integrableOn, h] at h1
  linarith

/-- The tail function of an even weight has the source's value one half at the origin. -/
theorem filter_zero (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t) : filter w 0 = 1 / 2 := by
  rw [filter, if_pos le_rfl, integral_Ioi_zero hw heven]

/-- The tail function is continuous from the right at the origin. -/
theorem tendsto_filter_zero (hw : IsWeight γ w) :
    Tendsto (filter w) (𝓝[>] 0) (𝓝 (filter w 0)) := by
  have hi := hw.integrable
  have htail : Continuous fun T => ∫ u in Ioi T, w u := by
    have h : (fun T => ∫ u in Ioi T, w u) =
        fun T => (∫ u in Ioi 0, w u) - ∫ u in (0 : ℝ)..T, w u := funext fun T => by
      rw [← intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := T) hi.integrableOn
        hi.integrableOn, add_sub_cancel_left]
    rw [h]
    exact continuous_const.sub (intervalIntegral.continuous_primitive
      (fun a b => hi.intervalIntegrable) 0)
  rw [filter, if_pos le_rfl]
  refine ((htail.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [filter, if_pos (le_of_lt (mem_Ioi.1 ht))]

/-- The tail function of an even weight has transform `i / ω` outside the band. -/
theorem transform_filter (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t)
    (hmom : Integrable fun u => |u| * |w u|) {ω : ℝ} (hω : γ ≤ |ω|) (hω0 : ω ≠ 0) :
    ∫ t, (filter w t : ℂ) * exp (I * ω * t) = I / ω := by
  have h := integral_weightPrimitive_mul_exp hw.integrable hmom heven hw.integral_eq_one hω0
    ((integral_congr_ae (.of_forall fun t => by
      congr 2; push_cast; ring)).trans (transform_eq_zero_of_le hw hω))
  rw [← h]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun t ht => ?_)
  simp only [filter_eq_sign_mul heven ht]
  congr 2
  push_cast
  ring

theorem integrable_mul_exp {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    Integrable fun t => (f t : ℂ) * exp (I * ω * t) :=
  hf.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => by simp [Complex.norm_exp])

end Band

/-! ### Eigenoperators of the commutator -/

section Eigenoperators

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem conj_of_commutator_eq_smul {H B : A} {ω : ℂ} (h : H * B - B * H = ω • B) (c : ℂ) :
    NormedSpace.exp (c • H) * B * NormedSpace.exp (-(c • H)) = exp (c * ω) • B := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hs : SemiconjBy B (-(c • H) + algebraMap ℂ A (-(c * ω))) (-(c • H)) := by
    have hHB : H * B = ω • B + B * H := eq_add_of_sub_eq h
    simp only [SemiconjBy, mul_add, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hHB,
      Algebra.algebraMap_eq_smul_one, mul_one]
    module
  have hx := hs.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, mul_smul_comm] at hx
  conv_rhs => rw [← hx]
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- On an eigenoperator of `[H, ·]` of eigenvalue `ω` the generator is the Fourier integral of
the weight at `ω`. -/
theorem generator_of_commutator_eq_smul (W : ℝ → ℝ) {H B : A} {ω : ℝ}
    (h : H * B - B * H = (ω : ℂ) • B) :
    generator W H B = (∫ t, (W t : ℂ) * exp (I * ω * t)) • B := by
  rw [← integral_smul_const]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [conj_of_commutator_eq_smul h, smul_smul]
  congr 2
  congr 1
  ring

/-- The tail function of an even weight sends an eigenoperator of eigenvalue `ω` outside the gap
to `(i / ω)` times it. -/
theorem generator_filter_eigen {γ : ℝ} {w : ℝ → ℝ} (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t)
    (hmom : Integrable fun u => |u| * |w u|) {H B : A} {ω : ℝ}
    (h : H * B - B * H = (ω : ℂ) • B) (hω : γ ≤ |ω|) (hω0 : ω ≠ 0) :
    generator (filter w) H B = (I / ω) • B := by
  rw [generator_of_commutator_eq_smul _ h, transform_filter hw heven hmom hω hω0]

theorem generator_add {W : ℝ → ℝ} (hW : Integrable W) {H B B' : A} {ω ω' : ℝ}
    (h : H * B - B * H = (ω : ℂ) • B) (h' : H * B' - B' * H = (ω' : ℂ) • B') :
    generator W H (B + B') = generator W H B + generator W H B' := by
  simp only [generator, mul_add, add_mul, smul_add, conj_of_commutator_eq_smul h,
    conj_of_commutator_eq_smul h', smul_smul, mul_assoc]
  refine integral_add ?_ ?_ <;> exact (integrable_mul_exp hW _).congr (.of_forall fun t => by
    simp only; congr 2; ring) |>.smul_const _

/-- With transform `-i / ω` outside the gap the flow `U' = -i D U` transports an invariant
projection to
first order: with `V = B + B'` and `X = -i [D, P]`, the differentiated relation
`[V, P] + [H, X] = 0` holds. -/
theorem commutator_generator {γ : ℝ} (hγ : 0 < γ) {W : ℝ → ℝ} (hWi : Integrable W)
    (hW : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * exp (I * ω * t) = -I / ω)
    {H P B B' : A} {ω : ℝ} (hω : γ ≤ |ω|) (h : H * B - B * H = (ω : ℂ) • B)
    (h' : H * B' - B' * H = -((ω : ℂ) • B')) (hPB : P * B = 0) (hBP : B * P = B)
    (hB'P : B' * P = 0) (hPB' : P * B' = B') :
    ((B + B') * P - P * (B + B')) +
      (H * ((-I) • (generator W H (B + B') * P - P * generator W H (B + B'))) -
        ((-I) • (generator W H (B + B') * P - P * generator W H (B + B'))) * H) = 0 := by
  have h'' : H * B' - B' * H = ((-ω : ℝ) : ℂ) • B' := by simpa using h'
  have hω0 : (ω : ℂ) ≠ 0 := by
    intro h0
    rw [Complex.ofReal_eq_zero.1 h0, abs_zero] at hω
    linarith
  rw [generator_add hWi h h'', generator_of_commutator_eq_smul W h,
    generator_of_commutator_eq_smul W h'', hW ω hω, hW (-ω) (by rwa [abs_neg])]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hPB, hBP, hB'P, hPB', smul_zero,
    add_zero, zero_add, mul_sub, sub_mul, smul_sub, smul_smul]
  rw [eq_add_of_sub_eq h, eq_add_of_sub_eq h']
  simp only [smul_add, smul_neg, smul_smul, Complex.ofReal_neg]
  match_scalars <;> field_simp <;> simp [I_sq]

/-- Against an eigenoperator the generator of the primitive agrees with the double integral of
the weight over the time evolution. -/
theorem generator_filter_eq_double_integral {γ : ℝ} {w : ℝ → ℝ} (hw : IsWeight γ w)
    (heven : ∀ t, w (-t) = w t)
    (hmom : Integrable fun u => |u| * |w u|) {H B : A} {ω : ℝ} (hω : γ ≤ |ω|) (hω0 : ω ≠ 0)
    (h : H * B - B * H = (ω : ℂ) • B) :
    generator (filter w) H B = ∫ t, (w t : ℂ) • ∫ u in (0 : ℝ)..t,
      NormedSpace.exp ((I * u) • H) * B * NormedSpace.exp (-((I * u) • H)) := by
  have hc : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hω0)
  have h1 : ∀ t : ℝ, (∫ u in (0 : ℝ)..t,
      NormedSpace.exp ((I * u) • H) * B * NormedSpace.exp (-((I * u) • H))) =
      ((exp (I * ω * t) - 1) / (I * ω)) • B := fun t => by
    simp only [conj_of_commutator_eq_smul h, mul_right_comm I _ (ω : ℂ)]
    rw [intervalIntegral.integral_smul_const, integral_exp_mul_complex hc]
    simp
  rw [generator_of_commutator_eq_smul _ h, transform_filter hw heven hmom hω hω0]
  simp only [h1, smul_smul]
  rw [integral_smul_const]
  congr 1
  have h2 : ∫ t, ((w t : ℂ) * exp (I * ω * t) - (w t : ℂ)) = -1 := by
    refine (integral_sub (integrable_mul_exp hw.integrable ω) hw.integrable.ofReal).trans ?_
    change _ - ∫ t, (w t : ℂ) = -1
    rw [transform_eq_zero_of_le hw hω, integral_complex_ofReal, hw.integral_eq_one]
    simp
  simp only [mul_div_assoc', mul_sub, mul_one]
  rw [integral_div, h2]
  field_simp
  simp [I_sq]
  ring

/-- The generator of self-adjoint data is self-adjoint. -/
theorem isSelfAdjoint_generator {A : Type*} [CStarAlgebra A] (W : ℝ → ℝ) {H H' : A}
    (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H') : IsSelfAdjoint (generator W H H') := by
  have := LatticeDynamics.isSelfAdjoint_smearedEvolution W hH hH'
  simpa [generator, LatticeDynamics.smearedEvolution, LatticeDynamics.heisenberg,
    Complex.coe_smul] using this

/-- For the levels `0, 1` the tail function of an even weight at gap one sends the transition
operator to `i` times it. -/
theorem generator_two_level {w : ℝ → ℝ} (hw : IsWeight 1 w) (heven : ∀ t, w (-t) = w t)
    (hmom : Integrable fun u => |u| * |w u|) :
    generator (filter w) (op 0 0 0 1) (op 0 0 1 0) = I • op 0 0 1 0 := by
  have h : op 0 0 0 1 * op 0 0 1 0 - op 0 0 1 0 * op 0 0 0 1 =
      ((1 : ℝ) : ℂ) • op 0 0 1 0 := by
    simp only [op, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [generator_filter_eigen hw heven hmom h (by simp) one_ne_zero, Complex.ofReal_one, div_one]

end Eigenoperators

/-! ### Uniqueness of propagators, composition of flows -/

section Solutions

theorem hasDerivAt_exp_neg_I_mul (c : ℂ) (s t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-(I * c * (t - s))))
      (exp (-(I * c * (t - s))) * -(I * c)) t := by
  have h : HasDerivAt (fun t : ℝ => -(I * c * ((t : ℂ) - s))) (-(I * c)) t := by
    simpa using (((hasDerivAt_id (t : ℂ)).sub_const (s : ℂ)).const_mul (I * c)).neg.comp_ofReal
  exact h.cexp

/-- A constant real generator has the propagator `exp (-i c (t - s))`. -/
theorem isPropagator_exp_scalar (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPropagator (fun _ => (c : ℂ)) s fun t => exp (-(I * c * (t - s))) := by
  refine ⟨hs, fun t _ => ?_, by simp, fun t _ =>
    (hasDerivAt_exp_neg_I_mul c s t).hasDerivWithinAt.congr_deriv
      (by simp [smul_eq_mul]; ring)⟩
  rw [Unitary.mem_iff_self_mul_star, ← starRingEnd_apply, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_neg, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]
  rw [show -(I * c * ((t : ℂ) - s)) + -(-I * c * ((t : ℂ) - s)) = 0 by ring, Complex.exp_zero]

/-- It is the only one on the interval. -/
theorem eq_exp_of_isPropagator {c : ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {U : ℝ → ℂ}
    (hU : IsPropagator (fun _ => c) s U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    U t = exp (-(I * c * (t - s))) := by
  set g : ℝ → ℂ := fun t => U t * exp (I * c * (t - s)) with hg
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc 0 1) x := fun x hx => by
    have he := hasDerivAt_exp_neg_I_mul (-c) s x
    simp only [mul_neg, neg_mul, neg_neg] at he
    refine ((hU.hasDerivWithinAt x hx).mul he.hasDerivWithinAt).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hcon : ∀ x ∈ Icc (0 : ℝ) 1, g x = g 0 :=
    constant_of_has_deriv_right_zero (fun x hx => (hd x hx).continuousWithinAt) fun x hx =>
      (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))
  have h1 : g t = 1 := by rw [hcon t ht, ← hcon s hs]; simp [hg, hU.apply_self]
  rw [Complex.exp_neg, ← one_div, eq_div_iff (Complex.exp_ne_zero _)]
  exact h1

/-- A jump at the end of the interval is not allowed. -/
theorem not_isPropagator_jump :
    ¬ IsPropagator (fun _ => (0 : ℂ)) 0 (Function.update (fun _ : ℝ => (1 : ℂ)) 1 (-1)) := fun h => by
  have := eq_exp_of_isPropagator (by simp) h (t := 1) (by norm_num)
  simp at this
  norm_num [Complex.ext_iff] at this

/-- The times of the source lie in `[0, 1]`: there is no propagator from another. -/
theorem not_isPropagator_outside (U : ℝ → ℂ) : ¬ IsPropagator (fun _ => (0 : ℂ)) 2 U := fun h =>
  absurd h.mem_Icc.2 (by norm_num)

/-- A solution that is not unitary is no propagator: the generator `i`, whose solution is `exp t`,
has none. -/
theorem not_isPropagator_growing (U : ℝ → ℂ) : ¬ IsPropagator (fun _ => I) 0 U := fun h => by
  have := (h.isSelfAdjoint (t := 0) (by norm_num)).star_eq
  simp [Complex.ext_iff] at this
  norm_num at this

section Unitary

variable {A : Type*} [CStarAlgebra A] {D : ℝ → A} {s : ℝ}

/-- Only self-adjoint generators have propagators. -/
theorem isSelfAdjoint_of_isPropagator {U : ℝ → A} (h : IsPropagator D s U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsSelfAdjoint (D t) :=
  h.isSelfAdjoint ht

/-- For any generator there is at most one propagator from a time, up to values outside
`[0, 1]`. -/
theorem propagator_unique {U V : ℝ → A} (hU : IsPropagator D s U) (hV : IsPropagator D s V) :
    EqOn U V (Icc 0 1) :=
  hU.eqOn hV

/-- For a continuous self-adjoint generator every solution of the equation alone is the
propagator: unitarity follows. -/
theorem isPropagator_of_solution (hc : ContinuousOn D (Icc 0 1))
    (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D t)) (hs : s ∈ Icc (0 : ℝ) 1) {V : ℝ → A}
    (hV1 : V s = 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V ((-I) • (D t * V t)) (Icc 0 1) t) :
    IsPropagator D s V := by
  obtain ⟨U, hU, hUu, -⟩ := SpectralFlow.exists_isPropagator hc hsa hs
  exact ⟨hs, fun t ht => hU.eqOn_solution hV1 hV ht ▸ hUu t, hV1, hV⟩

/-- Only the values on `[0, 1]` count. -/
theorem isPropagator_congr {U V : ℝ → A} (h : IsPropagator D s U) (hEq : EqOn V U (Icc 0 1)) :
    IsPropagator D s V :=
  ⟨h.mem_Icc, fun t ht => hEq ht ▸ h.mem_unitary t ht, (hEq h.mem_Icc).trans h.apply_self,
    fun t ht => by
      rw [hEq ht]; exact (h.hasDerivWithinAt t ht).congr hEq (hEq ht)⟩

/-! ### The spectral flow -/

variable {W : ℝ → ℝ} {H : ℝ → A}

open LatticeDynamics Quantum.Lattice in
open scoped CStarAlgebra in
/-- **The source's flow.** A continuously differentiable self-adjoint path and an integrable `W`
have a propagator of minus the generator, and the flow is the conjugation by it. -/
theorem exists_flow_eq_conj (hW : Integrable W) (hH : ContDiffOn ℝ 1 H (Icc 0 1))
    (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t)) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ U, IsPropagator (fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) s U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, flow W H s t a = star (U t) * a * U t := by
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (derivWithin H (Icc 0 1) r) (Icc 0 1) r :=
    fun r hr => ((hH.differentiableOn one_ne_zero) r hr).hasDerivWithinAt
  have hsa' : ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (derivWithin H (Icc 0 1) r) := fun r hr => by
    refine UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one r hr) ?_ (hd r hr)
    exact (hd r hr).star.congr (fun x hx => ((hsa x hx).star_eq).symm) ((hsa r hr).star_eq).symm
  have hc : ContinuousOn (fun r => generator W (H r) (derivWithin H (Icc 0 1) r)) (Icc 0 1) := by
    have h := continuous_smearedEvolution hW (H := fun r => H (clamp r))
      (a := fun r => derivWithin H (Icc 0 1) (clamp r))
      (hH.continuousOn.comp_continuous continuous_clamp clamp_mem)
      (fun r => hsa _ (clamp_mem r))
      ((hH.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
        continuous_clamp clamp_mem)
    exact h.continuousOn.congr fun r hr => by
      simp only [generator_eq_smearedEvolution, clamp_of_mem hr]
  obtain ⟨U, hU, -, -⟩ := SpectralFlow.exists_isPropagator
      (D := fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) hc.neg (fun r hr => by
    rw [generator_eq_smearedEvolution]
    exact (isSelfAdjoint_smearedEvolution W (hsa r hr) (hsa' r hr)).neg) hs
  exact ⟨U, hU, fun t ht a => flow_eq_conj hU (fun r _ => rfl) ht a⟩

/-- A Hamiltonian that does not change moves nothing. -/
theorem flow_const (W : ℝ → ℝ) (H₀ : A) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (a : A) : flow W (fun _ => H₀) s t a = a := by
  rw [flow_eq_conj (D := fun _ => 0) (U := fun _ => 1)
    ⟨hs, fun t _ => one_mem _, rfl, fun t _ => by simpa using hasDerivWithinAt_const t _ (1 : A)⟩
    (fun r hr => by
      rw [(hasDerivWithinAt_const r _ H₀).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
      simp [generator]) ht, star_one, one_mul, mul_one]

open scoped CStarAlgebra in
/-- **The velocity of the flow.** At the starting time the flow moves `a` by `-i [D 0, a]`. -/
theorem hasDerivWithinAt_flow (hW : Integrable W) (hH : ContDiffOn ℝ 1 H (Icc 0 1))
    (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t)) (a : A) :
    HasDerivWithinAt (fun t => flow W H 0 t a)
      ((-I) • (generator W (H 0) (derivWithin H (Icc 0 1) 0) * a -
        a * generator W (H 0) (derivWithin H (Icc 0 1) 0))) (Icc 0 1) 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨U, hU, hflow⟩ := exists_flow_eq_conj hW hH hsa h0
  have hG : IsSelfAdjoint (generator W (H 0) (derivWithin H (Icc 0 1) 0)) := by
    simpa using (hU.isSelfAdjoint h0).neg
  have h := ((hU.hasDerivWithinAt_star h0).mul_const a).mul (hU.hasDerivWithinAt 0 h0)
  refine (h.congr (fun t ht => hflow t ht a) (hflow 0 h0 a)).congr_deriv ?_
  simp only [hU.apply_self, star_one, star_neg, hG.star_eq, one_mul, mul_one, mul_smul_comm,
    smul_mul_assoc, neg_smul, mul_neg, neg_mul, smul_neg, neg_neg, smul_sub]
  abel

variable {U : ℝ → A} (hU : IsPropagator (fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) s U)
include hU

/-- Without time passed nothing moves. -/
theorem flow_self (a : A) : flow W H s s a = a := by
  rw [flow_eq_conj hU (fun _ _ => rfl) hU.mem_Icc, hU.apply_self, star_one, one_mul, mul_one]

/-- The flow is multiplicative. -/
theorem flow_map_mul {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a b : A) :
    flow W H s t (a * b) = flow W H s t a * flow W H s t b := by
  simp only [flow_eq_conj hU (fun _ _ => rfl) ht, mul_assoc]
  rw [← mul_assoc (U t) (star (U t)), Unitary.mul_star_self_of_mem (hU.mem_unitary t ht), one_mul]

/-- The flow fixes the unit. -/
theorem flow_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : flow W H s t 1 = 1 := by
  rw [flow_eq_conj hU (fun _ _ => rfl) ht, mul_one,
    Unitary.star_mul_self_of_mem (hU.mem_unitary t ht)]

/-- The flow commutes with the adjoint. -/
theorem flow_star {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : A) :
    flow W H s t (star a) = star (flow W H s t a) := by
  simp [flow_eq_conj hU (fun _ _ => rfl) ht, mul_assoc]

/-- The flows compose as the cocycle `α_{s,t} = α_{s,r} ∘ α_{r,t}`. -/
theorem flow_trans {r t : ℝ} {V : ℝ → A}
    (hV : IsPropagator (fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) r V)
    (ht : t ∈ Icc (0 : ℝ) 1) (a : A) :
    flow W H s r (flow W H r t a) = flow W H s t a := by
  have h : IsPropagator (fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) r
      fun x => U x * star (U r) :=
    ⟨hV.mem_Icc, fun x hx => mul_mem (hU.mem_unitary x hx)
      (Unitary.star_mem (hU.mem_unitary r hV.mem_Icc)),
      Unitary.mul_star_self_of_mem (hU.mem_unitary r hV.mem_Icc),
      fun x hx => ((hU.hasDerivWithinAt x hx).mul_const (star (U r))).congr_deriv (by
        simp [mul_assoc])⟩
  rw [flow_eq_conj hU (fun _ _ => rfl) hV.mem_Icc, flow_eq_conj h (fun _ _ => rfl) ht,
    flow_eq_conj hU (fun _ _ => rfl) ht]
  simp only [star_mul, star_star, mul_assoc,
    Unitary.star_mul_self_of_mem (hU.mem_unitary r hV.mem_Icc), mul_one]
  rw [← mul_assoc (star (U r)) (U r), Unitary.star_mul_self_of_mem (hU.mem_unitary r hV.mem_Icc),
    one_mul]

omit hU

/-- **The source's one-parameter flow.** From the parameter `0` the flow is the conjugation by the
unitaries that are `1` at `0` and solve `-i U' = D U`. -/
theorem flow_zero {V : ℝ → A} (hunit : ∀ r ∈ Icc (0 : ℝ) 1, V r ∈ unitary A) (h0 : V 0 = 1)
    (hV : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V
      (I • (generator W (H r) (derivWithin H (Icc 0 1) r) * V r)) (Icc 0 1) r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : A) : flow W H 0 t a = star (V t) * a * V t :=
  flow_eq_conj (D := fun r => -generator W (H r) (derivWithin H (Icc 0 1) r))
    ⟨left_mem_Icc.2 zero_le_one, hunit, h0, fun r hr => (hV r hr).congr_deriv (by simp)⟩
    (fun _ _ => rfl) ht a

/-- **The other initial parameters add nothing.** The flow from `r` is the inverse of the
source's flow to `r` followed by its flow to `t`. -/
theorem flow_eq_of_zero {V : ℝ → A}
    (hV : IsPropagator (fun x => -generator W (H x) (derivWithin H (Icc 0 1) x)) 0 V) {r t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (a : A) :
    flow W H r t a = V r * flow W H 0 t a * star (V r) ∧
      flow W H 0 r (flow W H r t a) = flow W H 0 t a := by
  have h : IsPropagator (fun x => -generator W (H x) (derivWithin H (Icc 0 1) x)) r
      fun x => V x * star (V r) :=
    ⟨hr, fun x hx => mul_mem (hV.mem_unitary x hx) (Unitary.star_mem (hV.mem_unitary r hr)),
      Unitary.mul_star_self_of_mem (hV.mem_unitary r hr),
      fun x hx => ((hV.hasDerivWithinAt x hx).mul_const (star (V r))).congr_deriv (by
        simp [mul_assoc])⟩
  refine ⟨?_, flow_trans hV h ht a⟩
  simp [flow_eq_conj h (fun _ _ => rfl) ht, flow_eq_conj hV (fun _ _ => rfl) ht, mul_assoc]

/-- Outside the interval of the parameter the flow does nothing. -/
theorem flow_outside {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (a : A) : flow W H s t a = a :=
  dif_neg fun h => ht h.1

open LatticeDynamics in
open scoped CStarAlgebra in
/-- **The flow follows the gap.** For `W` with transform `i / ω` outside the gap the flow from the
time `0` carries the projection below the gap at `t` to that at `0`. -/
theorem flow_spectralProjection {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ)
    (hW : Integrable W)
    (hWF : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * exp (I * ω * t) = I / ω)
    {K K' : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {μ : ℝ → ℝ}
    (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K t))
    (hsa' : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K' t))
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, spectrum ℝ (K t) ∩ Ioo (μ t) (μ t + γ) = ∅)
    (hμ : ContinuousOn μ (Icc 0 1))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K (K' t) (Icc 0 1) t)
    {U : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hU : IsPropagator (fun r => -generator W (K r) (K' r)) 0 U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    flow W K 0 t (spectralProjection (K t) (Iic (μ t))) = spectralProjection (K 0) (Iic (μ 0)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h := spectralFlow_conj_gapProjection (W := -W) hW.neg hγ
    (fun ω hω => by
      rw [neg_div, ← hWF ω hω, ← integral_neg]
      refine integral_congr_ae (.of_forall fun t => ?_)
      dsimp only [Pi.neg_apply]
      push_cast
      ring_nf)
    hsa hsa' (fun r _ => finite_spectrum_real _) hgap hμ hK hU.mem_unitary
    (fun r hr => (hU.hasDerivWithinAt r hr).congr_deriv (by
      simp only [generatorField, ← generator_eq_smearedEvolution, generator_neg_weight, neg_smul]))
    h0 ht
  rw [hU.apply_self, star_one, mul_one] at h
  rw [flow_eq_conj hU (fun r hr => by
      rw [(hK r hr).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]) ht,
    spectralProjection_eq_gapProjection (hsa t ht), spectralProjection_eq_gapProjection (hsa 0 h0),
    mul_assoc, h, ← mul_assoc, Unitary.star_mul_self_of_mem (hU.mem_unitary t ht), one_mul]

open scoped CStarAlgebra in
/-- The flow of the function of an even weight follows the gap, as the source's unitaries do. -/
theorem flow_filter_spectralProjection {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) {w : ℝ → ℝ}
    (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t)
    (hmom : Integrable fun u => |u| * |w u|) (hi : Integrable (filter w))
    {K K' : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {μ : ℝ → ℝ}
    (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K t))
    (hsa' : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K' t))
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, spectrum ℝ (K t) ∩ Ioo (μ t) (μ t + γ) = ∅)
    (hμ : ContinuousOn μ (Icc 0 1))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K (K' t) (Icc 0 1) t)
    {U : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hU : IsPropagator (fun r => -generator (filter w) (K r) (K' r)) 0 U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    flow (filter w) K 0 t (spectralProjection (K t) (Iic (μ t))) =
      spectralProjection (K 0) (Iic (μ 0)) :=
  flow_spectralProjection hγ hi (fun ω hω => transform_filter hw heven hmom hω (by
    rintro rfl
    simp at hω
    linarith)) hsa hsa' hgap hμ hK hU ht

open scoped CStarAlgebra in
/-- For the levels `0` and `r` and the box, whose integral is one, the flow from `0` to `1` turns
`|0⟩⟨1|` by `exp i`. -/
theorem flow_phase :
    flow box (fun r : ℝ => (r : ℂ) • op 0 0 0 1) 0 1 (op 0 1 0 0) = exp I • op 0 1 0 0 := by
  have hK : ∀ r ∈ Icc (0 : ℝ) 1,
      derivWithin (fun r : ℝ => (r : ℂ) • op 0 0 0 1) (Icc 0 1) r = op 0 0 0 1 := fun r hr => by
    have h := ((hasDerivAt_id (r : ℂ)).comp_ofReal).smul_const (op 0 0 0 1)
    exact (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)).trans (one_smul ℂ _)
  have hbox : ∫ t, (box t : ℂ) = 1 := by
    rw [integral_complex_ofReal, box, integral_indicator measurableSet_Ioc, setIntegral_const,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']
    norm_num
  have hU : IsPropagator (fun _ : ℝ => -op 0 0 0 1) 0
      fun t : ℝ => op 1 0 0 (exp (I * t)) := by
    refine ⟨left_mem_Icc.2 zero_le_one, fun t _ => ?_, ?_, fun t _ => ?_⟩
    · have hc : (starRingEnd ℂ) (exp (I * t)) = exp (-(I * t)) := by
        rw [← Complex.exp_conj]; simp
      rw [Unitary.mem_iff]
      simp only [op, ← map_star, ← map_mul,
        ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2))]
      constructor <;> congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hc, ← Complex.exp_add]
    · show Matrix.toEuclideanCLM (𝕜 := ℂ) _ = 1
      simp [← Matrix.one_fin_two]
    · have hx : HasDerivAt (fun x : ℝ => exp (I * x)) (exp (I * t) * I) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul I).cexp.comp_ofReal
      have e : ∀ z : ℂ, op 1 0 0 z = op 1 0 0 0 + z • op 0 0 0 1 := fun z => by
        simp only [op, ← map_smul, ← map_add]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      refine ((hx.smul_const (op 0 0 0 1)).const_add (op 1 0 0 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => e _) |>.congr_deriv ?_ |>.hasDerivWithinAt
      simp only [op, ← map_neg, ← map_mul, ← map_smul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [flow_eq_conj hU (fun r hr => by
    rw [hK r hr, generator_commute box ((Commute.refl (op 0 0 0 1)).smul_left _), hbox, one_smul])
    (right_mem_Icc.2 zero_le_one)]
  simp only [op, ← map_star, ← map_mul, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]

end Unitary

end Solutions

/-! ### Spectral projections of two levels -/

section TwoLevels

theorem op_apply (a b c d : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    op a b c d x 0 = a * x 0 + b * x 1 ∧ op a b c d x 1 = c * x 0 + d * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- An operator whose eigenvectors of level `≤ 0` are exactly the multiples of the first basis
vector has the first coordinate projection as spectral projection at `0`. -/
theorem spectralProjection_eq_first {a b c d : ℂ}
    (h0 : a = 0 ∧ c = 0)
    (h1 : ∀ e : ℝ, e ≤ 0 → ∀ y, op a b c d y = (e : ℂ) • y → y 1 = 0) :
    spectralProjection (op a b c d) (Iic 0) = op 1 0 0 0 := by
  ext x : 1
  rw [spectralProjection]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
  · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (mem_Iic.2 le_rfl) ?_)
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> simp [(op_apply _ _ _ _ _).1, (op_apply _ _ _ _ _).2, h0.1, h0.2]
  · have hy1 : y 1 = 0 := by
      have hle : (⨆ e ∈ Iic (0 : ℝ), Module.End.eigenspace
          (op a b c d : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (e : ℂ)) ≤
          LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).toLinearMap :=
        iSup₂_le fun e he v hv => h1 e he v (Module.End.mem_eigenspace_iff.1 hv)
      exact hle hy
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [(op_apply _ _ _ _ _).1, (op_apply _ _ _ _ _).2, hy1]

/-- Two levels: the projection at `0` is the one onto the lower level. -/
theorem spectralProjection_two_level :
    spectralProjection (op 0 0 0 1) (Iic 0) = op 1 0 0 0 :=
  spectralProjection_eq_first (by simp) fun e he y hy => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hy
    simp [(op_apply _ _ _ _ _).2] at h
    by_contra hy1
    have : (e : ℂ) = 1 := by
      have := mul_right_cancel₀ hy1 (h.symm.trans (one_mul (y 1)).symm)
      exact this
    exact absurd (by exact_mod_cast this : e = 1) (by linarith)

/-- For a nilpotent operator only the eigenvectors count, not the generalised ones. -/
theorem spectralProjection_nilpotent :
    spectralProjection (op 0 1 0 0) (Iic 0) = op 1 0 0 0 :=
  spectralProjection_eq_first (by simp) fun e _ y hy => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) hy
    have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hy
    simp [(op_apply _ _ _ _ _).1, (op_apply _ _ _ _ _).2] at h h'
    rcases h' with h' | h'
    · simpa [h'] using h
    · exact h'

/-- An interval round the upper of two levels gives the projection onto that level alone. -/
theorem spectralProjection_upper_level :
    spectralProjection (op 0 0 0 1) (Icc (1 / 2) 2) = op 0 0 0 1 := by
  ext x : 1
  rw [spectralProjection]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
  · refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem ⟨by norm_num, by norm_num⟩ ?_)
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> simp [(op_apply _ _ _ _ _).1, (op_apply _ _ _ _ _).2]
  · have hle : (⨆ e ∈ Icc (1 / 2 : ℝ) 2, Module.End.eigenspace
        (op 0 0 0 1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (e : ℂ)) ≤
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).toLinearMap :=
      iSup₂_le fun e he v hv => by
        have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0)
          (Module.End.mem_eigenspace_iff.1 hv)
        simp [(op_apply _ _ _ _ _).1] at h
        rcases h with h | h
        · linarith [he.1]
        · exact h
    have hy0 : y 0 = 0 := hle hy
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [(op_apply _ _ _ _ _).1, (op_apply _ _ _ _ _).2, hy0]

end TwoLevels

/-- **The source's propagator.** A continuous path of self-adjoint generators has a unitary
propagator from every time of `[0, 1]`, and only one on that interval. -/
theorem exists_isPropagator {A : Type*} [CStarAlgebra A] {D : ℝ → A}
    (hc : ContinuousOn D (Icc 0 1)) (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D t))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ U : ℝ → A, IsPropagator D s U ∧ (∀ t, U t ∈ unitary A) ∧
      ∀ V, IsPropagator D s V → EqOn V U (Icc 0 1) :=
  SpectralFlow.exists_isPropagator hc hsa hs

/-- At every gap an even weight with a first moment and an integrable tail function exists. -/
theorem exists_isWeight_filter {γ : ℝ} (hγ : 0 < γ) :
    ∃ w, IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧ Integrable (fun u => |u| * |w u|) ∧
      Integrable (filter w) :=
  SpectralFlow.exists_isWeight_filter hγ

open scoped CStarAlgebra in
/-- **The generator moves the spectral projection.** Along a path with a gap above `μ` the
projection `P` below the gap has the derivative `i [D, P]` for the generator `D`. -/
theorem hasDerivWithinAt_spectralProjection {ι : Type*} [Fintype ι]
    {H H' : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {μ : ℝ → ℝ} {S : Set ℝ} {s γ : ℝ}
    {w : ℝ → ℝ} (hγ : 0 < γ) (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t)
    (hmom : Integrable fun u => |u| * |w u|) (hWi : Integrable (filter w))
    (hs : s ∈ S) (hsa : ∀ t ∈ S, IsSelfAdjoint (H t)) (hsa' : IsSelfAdjoint (H' s))
    (hgap : ∀ t ∈ S, spectrum ℝ (H t) ∩ Ioo (μ t) (μ t + γ) = ∅)
    (hμ : ContinuousWithinAt μ S s) (hH : HasDerivWithinAt H (H' s) S s) :
    HasDerivWithinAt (fun t => spectralProjection (H t) (Iic (μ t)))
      (Complex.I • (generator (filter w) (H s) (H' s) * spectralProjection (H s) (Iic (μ s)) -
        spectralProjection (H s) (Iic (μ s)) * generator (filter w) (H s) (H' s))) S s :=
  SpectralFlow.hasDerivWithinAt_spectralProjection hγ hw heven hmom hWi hs hsa hsa' hgap hμ hH

end Quantum.SpectralFlow.Sanity
