/-
The all-order expansion of the double sum of the knot 6₁.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Growth
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogExponent

/-!
# The expansion of the double sum of `6₁` at its saddle

The double sum is its prefactor times the sum over a parallelogram around the saddle, up to an
exponentially smaller error; that sum is `N²` times the integral over the plane through the
saddle, which the saddle point method expands to every order in the coordinates `x` and
`w = y - x/2`.  The prefactor contains the quantum dilogarithm at `1/2N`, known exactly.  So the
sum is `exp (N ς) N^(3/2) w (1 + ∑ κ i ħⁱ)` with `ς = V + π i/8`, `V` the value of the potential
at the saddle and `ħ = 2π i/N`.

## Main results

* `VolumeConjecture.Expansion.SixOne.exists_expansion_kashaevSum`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Asymptotics Set Canon.QuantumDilog
open Canon.FiveTwo (logTerm logTermDeriv strip hasDerivAt_dilog hasDerivAt_logTerm)
open Canon.SixOne (potential potentialFst potentialSnd IsSaddle levelExponent leftEnd rightEnd
  rectEnds rectangleIntegral rectangleSum kashaevSum prefactor InBox)
open scoped Real

namespace VolumeConjecture.Expansion.SixOne

variable {x₀ y₀ : ℂ}

/-- The points `(x, w)` at which `x`, `y = x/2 + w` and `x - y` are in the strip. -/
def domain : Set (Fin 2 → ℂ) :=
  {z | z 0 ∈ strip ∧ z 0 / 2 + z 1 ∈ strip ∧ z 0 / 2 - z 1 ∈ strip}

/-- The potential in the coordinates `x` and `w = y - x/2`. -/
def potentialFun (z : Fin 2 → ℂ) : ℂ := potential (z 0) (z 0 / 2 + z 1)

/-- The gradient of the potential in these coordinates. -/
def gradient (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![potentialFst (z 0) (z 0 / 2 + z 1) + potentialSnd (z 0) (z 0 / 2 + z 1) / 2,
    potentialSnd (z 0) (z 0 / 2 + z 1)]

/-- The second derivative of the potential in these coordinates. -/
def hessian (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * logTermDeriv (z 0) - logTermDeriv (1 - z 0) - logTermDeriv (z 0 / 2 + z 1) / 4 -
      logTermDeriv (z 0 / 2 - z 1) / 4 - 2 * π * I,
    logTermDeriv (z 0 / 2 - z 1) / 2 - logTermDeriv (z 0 / 2 + z 1) / 2 - 2 * π * I;
    logTermDeriv (z 0 / 2 - z 1) / 2 - logTermDeriv (z 0 / 2 + z 1) / 2 - 2 * π * I,
    -logTermDeriv (z 0 / 2 + z 1) - logTermDeriv (z 0 / 2 - z 1)]

/-- The coefficient of `N⁻ⁱ` in the exponent of the interpolated summand. -/
def coeff (i : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  (if i = 0 then -(π * I * (z 1 - z 0 / 2)) else 0) - 2 * dilogCoeff i (z 0) +
    dilogCoeff i (1 - z 0) + dilogCoeff i (z 0 / 2 + z 1) +
      translateCoeff (1 / 2) dilog dilogCoeff i (z 0 / 2 - z 1)

theorem isOpen_domain : IsOpen domain :=
  (Canon.FiveTwo.isOpen_strip.preimage (continuous_apply (A := fun _ : Fin 2 => ℂ) 0)).inter
    ((Canon.FiveTwo.isOpen_strip.preimage (f := fun z : Fin 2 → ℂ => z 0 / 2 + z 1)
      (by fun_prop)).inter
    (Canon.FiveTwo.isOpen_strip.preimage (f := fun z : Fin 2 → ℂ => z 0 / 2 - z 1) (by fun_prop)))

theorem differentiableOn_potentialFun : DifferentiableOn ℂ potentialFun domain := by
  have h1 := differentiableOn_dilog.comp (f := fun z : Fin 2 → ℂ => z 0) (s := domain)
    (by fun_prop) fun z hz => hz.1
  have h2 := differentiableOn_dilog.comp (f := fun z : Fin 2 → ℂ => 1 - z 0) (s := domain)
    (by fun_prop) fun z hz => Canon.FiveTwo.one_sub_mem_strip hz.1
  have h3 := differentiableOn_dilog.comp (f := fun z : Fin 2 → ℂ => z 0 / 2 + z 1)
    (s := domain) (by fun_prop) fun z hz => hz.2.1
  have h4 := differentiableOn_dilog.comp (f := fun z : Fin 2 → ℂ => z 0 / 2 - z 1)
    (s := domain) (by fun_prop) fun z hz => hz.2.2
  simp only [Function.comp_def] at h1 h2 h3 h4
  have e : ∀ z : Fin 2 → ℂ, z 0 - (z 0 / 2 + z 1) = z 0 / 2 - z 1 := fun z => by ring
  unfold potentialFun potential
  simp only [e]
  fun_prop

theorem differentiableOn_coeff (i : ℕ) : DifferentiableOn ℂ (coeff i) domain := by
  have h1 := (differentiableOn_dilogCoeff i).comp (f := fun z : Fin 2 → ℂ => z 0) (s := domain)
    (by fun_prop) fun z hz => hz.1
  have h2 := (differentiableOn_dilogCoeff i).comp (f := fun z : Fin 2 → ℂ => 1 - z 0)
    (s := domain) (by fun_prop) fun z hz => Canon.FiveTwo.one_sub_mem_strip hz.1
  have h3 := (differentiableOn_dilogCoeff i).comp (f := fun z : Fin 2 → ℂ => z 0 / 2 + z 1)
    (s := domain) (by fun_prop) fun z hz => hz.2.1
  have h4 := (differentiableOn_translateCoeff Canon.FiveTwo.isOpen_strip differentiableOn_dilog
    differentiableOn_dilogCoeff (1 / 2) i).comp
    (f := fun z : Fin 2 → ℂ => z 0 / 2 - z 1) (s := domain) (by fun_prop) fun z hz => hz.2.2
  simp only [Function.comp_def] at h1 h2 h3 h4
  unfold coeff
  split_ifs <;> fun_prop

/-- The derivative of the potential along a line. -/
theorem hasDerivAt_potentialFun_line {z : Fin 2 → ℂ} (hz : z ∈ domain) (v : Fin 2 → ℂ) :
    HasDerivAt (fun s : ℂ => potentialFun (z + s • v)) (∑ i, gradient z i * v i) 0 := by
  have hl : ∀ i, HasDerivAt (fun s : ℂ => z i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (z i)
  have hy := ((hl 0).div_const 2).add (hl 1)
  have h1 := (hasDerivAt_dilog hz.1.1 hz.1.2).comp_of_eq 0 (hl 0) (by simp)
  have h2 := (hasDerivAt_dilog (Canon.FiveTwo.one_sub_mem_strip hz.1).1
    (Canon.FiveTwo.one_sub_mem_strip hz.1).2).comp_of_eq 0 ((hl 0).const_sub 1) (by simp)
  have h3 := (hasDerivAt_dilog hz.2.1.1 hz.2.1.2).comp_of_eq 0 hy (by simp)
  have h4 := (hasDerivAt_dilog hz.2.2.1 hz.2.2.2).comp_of_eq 0 (((hl 0).div_const 2).sub (hl 1))
    (by simp)
  have h := (((((h1.sub_const (dilog (1 / 2))).const_mul (-2 : ℂ)).add
    (h2.sub_const (dilog (1 / 2)))).add (h3.sub_const (dilog (1 / 2)))).add
      (h4.sub_const (dilog (1 / 2)))).sub
        ((hy.const_mul (2 * π * I)).mul ((hl 0).sub_const 1))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp [gradient, Fin.sum_univ_two, potentialFst, potentialSnd]
    ring_nf
  · simp [potentialFun, potential]
    ring_nf

/-- The derivative of the gradient along a line. -/
theorem hasDerivAt_gradient_line {z : Fin 2 → ℂ} (hz : z ∈ domain) (v : Fin 2 → ℂ) (i : Fin 2) :
    HasDerivAt (fun s : ℂ => gradient (z + s • v) i) (∑ j, hessian z i j * v j) 0 := by
  have hl : ∀ i, HasDerivAt (fun s : ℂ => z i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (z i)
  have hy := ((hl 0).div_const 2).add (hl 1)
  have h1 := (hasDerivAt_logTerm hz.1.1 hz.1.2).comp_of_eq 0 (hl 0) (by simp)
  have h2 := (hasDerivAt_logTerm (Canon.FiveTwo.one_sub_mem_strip hz.1).1
    (Canon.FiveTwo.one_sub_mem_strip hz.1).2).comp_of_eq 0 ((hl 0).const_sub 1) (by simp)
  have h3 := (hasDerivAt_logTerm hz.2.1.1 hz.2.1.2).comp_of_eq 0 hy (by simp)
  have h4 := (hasDerivAt_logTerm hz.2.2.1 hz.2.2.2).comp_of_eq 0 (((hl 0).div_const 2).sub (hl 1))
    (by simp)
  have hF := (((h1.const_mul 2).add h2).sub h4).sub (hy.const_mul (2 * π * I))
  have hS := (h3.neg.add h4).sub (((hl 0).sub_const 1).const_mul (2 * π * I))
  have e : z 0 - (z 0 / 2 + z 1) = z 0 / 2 - z 1 := by ring
  fin_cases i
  · refine ((hF.add (hS.div_const 2)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp [hessian, Fin.sum_univ_two]
      ring_nf
    · simp [gradient, potentialFst, potentialSnd]
      ring_nf
  · refine (hS.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [hessian, Fin.sum_univ_two]
      ring_nf
    · simp [gradient, potentialSnd]
      ring_nf

/-- The exponent of the interpolated summand has the expansion of the coefficients. -/
theorem hasExponentExpansion_levelExponent :
    HasExponentExpansion domain (fun N z => levelExponent N (z 0) (z 0 / 2 + z 1)) potentialFun
      coeff := by
  have hs := hasExponentExpansion_qdilog.shift Canon.FiveTwo.isOpen_strip differentiableOn_dilog
    differentiableOn_dilogCoeff (1 / 2)
  have h := ((((hasExponentExpansion_qdilog.comp (l := fun z : Fin 2 → ℂ => z 0) (U' := domain)
    (by fun_prop) fun z hz => hz.1).const_mul (-2)).add
    (hasExponentExpansion_qdilog.comp (l := fun z : Fin 2 → ℂ => 1 - z 0) (U' := domain)
      (by fun_prop) fun z hz => Canon.FiveTwo.one_sub_mem_strip hz.1)).add
    (hasExponentExpansion_qdilog.comp (l := fun z : Fin 2 → ℂ => z 0 / 2 + z 1) (U' := domain)
      (by fun_prop) fun z hz => hz.2.1)).add
    (hs.comp (l := fun z : Fin 2 → ℂ => z 0 / 2 - z 1) (U' := domain)
      (by fun_prop) fun z hz => hz.2.2)
  refine (h.add (hasExponentExpansion_mul_add domain
    (fun z => -dilog (1 / 2) - 2 * π * I * (z 0 / 2 + z 1) * (z 0 - 1))
    fun z => -(π * I * (z 1 - z 0 / 2)))).congr ?_ (fun z _ => ?_) fun i z _ => ?_
  · refine Eventually.of_forall fun N z _ => ?_
    simp only [levelExponent, div_div, show z 0 - (z 0 / 2 + z 1) = z 0 / 2 - z 1 by ring]
    ring
  · simp only [potentialFun, potential, show z 0 - (z 0 / 2 + z 1) = z 0 / 2 - z 1 by ring]
    ring
  · rcases eq_or_ne i 0 with rfl | hi
    · simp only [coeff, Pi.single_eq_same, if_true]
      ring
    · simp only [coeff, Pi.single_eq_of_ne hi, if_neg hi, Pi.zero_apply]
      ring

/-- The interpolated summand on the plane through the saddle, in the coordinates `x` and `w`. -/
def planeSummand (N : ℕ) (x₀ y₀ : ℂ) (p : Fin 2 → ℝ) : ℂ :=
  exp (levelExponent N (p 0 + x₀.im * I) ((p 0 / 2 + p 1 : ℝ) + y₀.im * I))

/-- Outside `[631/1000, 227/250] × [-311/1000, 311/1000]` the plane through the saddle
contributes negligibly. -/
theorem isNegligible_rectangleIntegral_sub (hs : IsSaddle x₀ y₀) :
    IsNegligible fun N : ℕ => (N : ℂ) * ((rectangleIntegral N x₀.im y₀.im -
      ∫ p in Icc (![631 / 1000, -311 / 1000] : Fin 2 → ℝ) ![227 / 250, 311 / 1000],
        planeSummand N x₀ y₀ p) / exp (N * potential x₀ y₀)) := by
  obtain ⟨C, hC⟩ := Canon.SixOne.exists_expBound
  obtain ⟨η1, η2⟩ := hs.im_fst
  obtain ⟨ζ1, ζ2⟩ := hs.im_snd
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  refine isNegligible_of_norm_le (show (0 : ℝ) < 1 / 25000000 by norm_num) (Real.exp C) 1 ?_
  filter_upwards [eventually_ge_atTop 2000] with N hN
  obtain ⟨hle, -, ha, hb⟩ := rectEnds hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set a := (leftEnd N : ℝ) / N
  set b := (rightEnd N : ℝ) / N
  set R := Icc (![a, -311 / 1000] : Fin 2 → ℝ) ![b, 311 / 1000]
  set R₀ := Icc (![631 / 1000, -311 / 1000] : Fin 2 → ℝ) ![227 / 250, 311 / 1000]
  have hmem : ∀ p ∈ R, p 0 ∈ Icc a b ∧ |p 1| ≤ 311 / 1000 := by
    intro p hp
    simp only [R, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hp
    exact ⟨⟨hp.1.1, hp.2.1⟩, abs_le.2 ⟨by linarith [hp.1.2], hp.2.2⟩⟩
  have hcont : ContinuousOn (planeSummand N x₀ y₀) R :=
    (Canon.SixOne.continuousOn_exp_parallelogram hN ha.1 (by linarith [hb.2]) x₀.im y₀.im).comp
      (f := fun p : Fin 2 → ℝ => (p 0, p 1)) (by fun_prop)
      fun p hp => ⟨(hmem p hp).1, ⟨by linarith [(abs_le.1 (hmem p hp).2).1],
        (abs_le.1 (hmem p hp).2).2⟩⟩
  have hsub : R₀ ⊆ R := Icc_subset_Icc
    (by simp [Pi.le_def, Fin.forall_fin_two]; linarith [ha.2])
    (by simp [Pi.le_def, Fin.forall_fin_two]; linarith [hb.1])
  have hrect : rectangleIntegral N x₀.im y₀.im = ∫ p in R, planeSummand N x₀ y₀ p := by
    rw [FiveTwo.setIntegral_Icc_fin_two (by linarith [ha.2, hb.1]) (by norm_num) hcont]
    rfl
  have hint : IntegrableOn (planeSummand N x₀ y₀) R := hcont.integrableOn_compact isCompact_Icc
  rw [hrect, ← setIntegral_sdiff measurableSet_Icc hint hsub]
  have hbound : ∀ p ∈ R \ R₀, ‖planeSummand N x₀ y₀ p‖ ≤
      Real.exp (N * ((potential x₀ y₀).re - 1 / 25000000) + C) := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨h1, h2⟩ := hmem p hp
    obtain ⟨h21, h22⟩ := abs_le.1 h2
    have hbox : InBox (p 0) (p 0 / 2 + p 1) := ⟨⟨ha.1.trans h1.1, by linarith [h1.2, hb.2]⟩,
      by rw [add_sub_cancel_left]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine (hC N hN _ _ (by simpa using hbox) (by simpa using abs_le.2 ⟨by linarith, by linarith⟩)
      (by simpa using abs_le.2 ⟨by linarith, by linarith⟩)).trans (Real.exp_le_exp.2 ?_)
    have hq := (Canon.SixOne.re_potential_plane_le hs hbox).1
    rw [Canon.SixOne.planeValue] at hq
    have hfar : 1 / 250 ≤ (p 0 - x₀.re) ^ 2 := by
      simp only [R₀, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, not_and_or, not_le] at hp'
      rcases hp' with (h | h) | h | h <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hfar hN'.le, sq_nonneg (p 0 / 2 + p 1 - y₀.re)]
  have hvol : volume.real (R \ R₀) ≤ 1 := by
    refine (measureReal_mono sdiff_subset isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun i => by fin_cases i <;> simp <;>
      linarith [ha.2, hb.1]), Fin.prod_univ_two]
    simp
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_exp, mul_re, natCast_re, natCast_im,
    zero_mul, sub_zero]
  calc (N : ℝ) * (‖∫ p in R \ R₀, planeSummand N x₀ y₀ p‖ /
        Real.exp (N * (potential x₀ y₀).re))
      ≤ N * (Real.exp (N * ((potential x₀ y₀).re - 1 / 25000000) + C) * 1 /
          Real.exp (N * (potential x₀ y₀).re)) := by
        gcongr
        refine (norm_setIntegral_le_of_norm_le_const ?_ hbound).trans ?_
        · exact (measure_mono sdiff_subset).trans_lt isCompact_Icc.measure_lt_top
        · exact mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le
    _ = _ := by
        rw [mul_one, ← Real.exp_sub, pow_one, mul_assoc (Real.exp C) (N : ℝ),
          mul_comm (Real.exp C), mul_assoc (N : ℝ), ← Real.exp_add]
        ring_nf

/-- The sum over the parallelogram has an expansion with a non-zero leading coefficient. -/
theorem exists_hasExpansion_rectangleSum (hs : IsSaddle x₀ y₀) : ∃ γ : ℕ → ℂ, γ 0 ≠ 0 ∧
    HasExpansion (fun N => rectangleSum N / (N * exp (N * potential x₀ y₀))) γ := by
  obtain ⟨η1, η2⟩ := hs.im_fst
  obtain ⟨ζ1, ζ2⟩ := hs.im_snd
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  set R₀ := Icc (![631 / 1000, -311 / 1000] : Fin 2 → ℝ) ![227 / 250, 311 / 1000]
  set c₀ : Fin 2 → ℝ := ![x₀.re, y₀.re - x₀.re / 2]
  set z₀ : Fin 2 → ℂ := ![x₀, y₀ - x₀ / 2]
  set S := (fun x : Fin 2 → ℝ => x + c₀) ⁻¹' R₀
  have hS : S = Icc (![631 / 1000, -311 / 1000] - c₀) (![227 / 250, 311 / 1000] - c₀) :=
    preimage_add_const_Icc _ _ _
  have hS0 : S ∈ 𝓝 0 := by
    refine (by fun_prop : Continuous fun x : Fin 2 → ℝ => x + c₀).continuousAt.preimage_mem_nhds ?_
    rw [zero_add]
    refine pi_Icc_mem_nhds ?_ ?_ <;>
      intro i <;> fin_cases i <;> simp [c₀] <;> linarith
  have hcoord : ∀ u : Fin 2 → ℝ, (z₀ + realVec u) 0 = ((u + c₀) 0 : ℝ) + x₀.im * I ∧
      (z₀ + realVec u) 0 / 2 + (z₀ + realVec u) 1 =
        (((u + c₀) 0 / 2 + (u + c₀) 1 : ℝ) : ℂ) + y₀.im * I := fun u => by
    constructor <;> refine Complex.ext ?_ ?_ <;> simp [z₀, c₀, realVec] <;> ring
  have hplane : ∀ u ∈ S, InBox ((u + c₀) 0) ((u + c₀) 0 / 2 + (u + c₀) 1) := fun u hu => by
    simp only [S, R₀, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hu
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [add_sub_cancel_left]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hSU : ∀ u ∈ S, z₀ + realVec u ∈ domain := fun u hu => by
    obtain ⟨hy, hz, hy', hz'⟩ := (hplane u hu).bounds
    obtain ⟨hx, hx'⟩ := (hplane u hu).1
    have e : (z₀ + realVec u) 0 / 2 - (z₀ + realVec u) 1 =
        (z₀ + realVec u) 0 - ((z₀ + realVec u) 0 / 2 + (z₀ + realVec u) 1) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [(hcoord u).1]
      exact Canon.FiveTwo.vert_mem_strip (by linarith) (by linarith) _
    · rw [(hcoord u).2]
      exact Canon.FiveTwo.vert_mem_strip (by linarith) (by linarith) _
    · rw [e, (hcoord u).2, (hcoord u).1]
      exact ⟨by simp at hy hz hy' hz' ⊢; linarith, by simp at hy hz hy' hz' ⊢; linarith⟩
  have hz₀ : z₀ ∈ domain := by
    have h0 : z₀ + realVec 0 = z₀ := funext fun i => by simp [realVec]
    exact h0 ▸ hSU 0 (mem_of_mem_nhds hS0)
  have hfg : ∀ᶠ z in 𝓝 z₀, ∀ v, HasDerivAt (fun t : ℂ => potentialFun (z + t • v))
      (∑ i, gradient z i * v i) 0 :=
    Filter.mem_of_superset (isOpen_domain.mem_nhds hz₀) fun z hz v =>
      hasDerivAt_potentialFun_line hz v
  have hval : potentialFun z₀ = potential x₀ y₀ := by simp [potentialFun, z₀]
  have hcrit : fderiv ℂ potentialFun z₀ = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h : HasFDerivAt potentialFun (fderiv ℂ potentialFun z₀) z₀ :=
      (differentiableOn_potentialFun.differentiableAt (isOpen_domain.mem_nhds hz₀)).hasFDerivAt
    have e := (h.hasLineDerivAt v).unique (hfg.self_of_nhds v)
    rw [e]
    simp [gradient, z₀, Fin.sum_univ_two, hs.fst, hs.snd]
  have hmax : ∀ u ∈ S, (potentialFun (z₀ + realVec u)).re ≤
      (potentialFun z₀).re - 1 / 400000 * ‖u‖ ^ 2 := fun u hu => by
    have h := (Canon.SixOne.re_potential_plane_le hs (hplane u hu)).1
    have hnorm : ‖u‖ ^ 2 ≤ 4 * (u 0 ^ 2 + (u 0 / 2 + u 1) ^ 2) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 4 * (u 0 ^ 2 + (u 0 / 2 + u 1) ^ 2))]
      refine pow_le_pow_left₀ (norm_nonneg u) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) 2 <;>
        refine Real.abs_le_sqrt ?_ <;>
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 0 / 2 + u 1),
          sq_nonneg (u 0 - 2 * (u 0 / 2 + u 1)),
          sq_nonneg (u 0 + (u 0 / 2 + u 1))]
    have e : (u + c₀) 0 / 2 + (u + c₀) 1 - y₀.re = u 0 / 2 + u 1 := by simp [c₀]; ring
    rw [hval]
    rw [potentialFun, (hcoord u).2, (hcoord u).1]
    rw [Canon.SixOne.planeValue, e, show (u + c₀) 0 - x₀.re = u 0 by simp [c₀]] at h
    nlinarith
  obtain ⟨γ, hγ0, hγ⟩ := exists_saddle_expansion isOpen_domain (hS ▸ isCompact_Icc) hS0 hSU
    differentiableOn_potentialFun hcrit (show (0 : ℝ) < 1 / 400000 by norm_num) hmax
    differentiableOn_coeff
    (h := fun N u => levelExponent N ((z₀ + realVec u) 0)
      ((z₀ + realVec u) 0 / 2 + (z₀ + realVec u) 1))
    ((eventually_ge_atTop 2000).mono fun N hN =>
      (Canon.SixOne.continuousOn_levelExponent (show 0 < N by omega)).1.comp
        (f := fun u : Fin 2 → ℝ => ((z₀ + realVec u) 0,
          (z₀ + realVec u) 0 / 2 + (z₀ + realVec u) 1))
        (by unfold realVec; fun_prop) fun u hu => by
          show ((z₀ + realVec u) 0, _) ∈ _
          rw [(hcoord u).2, (hcoord u).1]
          exact Canon.SixOne.real_mem hN (hplane u hu).1 (by simpa using (hplane u hu).2) _ _)
    (fun n => by
      obtain ⟨C, hC⟩ := hasExponentExpansion_levelExponent _ (image_subset_iff.2 hSU)
        ((hS ▸ isCompact_Icc).image (continuous_const.add continuous_realVec)) n
      exact ⟨C, hC.mono fun N hN u hu => hN _ (mem_image_of_mem _ hu)⟩)
  refine ⟨γ, ?_, ?_⟩
  · rw [hγ0]
    exact mul_ne_zero (exp_ne_zero _) (integral_exp_saddleForm_ne_zero isOpen_domain hz₀
      differentiableOn_potentialFun hcrit hS0 (show (0 : ℝ) < 1 / 400000 by norm_num) hmax hfg
      (hasDerivAt_gradient_line hz₀))
  obtain ⟨K, hK⟩ := Canon.SixOne.exists_norm_rectangleSum_sub_le hs
  have hsum : IsNegligible fun N : ℕ =>
      (rectangleSum N - N ^ 2 * rectangleIntegral N x₀.im y₀.im) /
        (N * exp (N * potential x₀ y₀)) := by
    refine isNegligible_of_norm_le (show (0 : ℝ) < 1 / 100000000 by norm_num) (13 * Real.exp K) 1 ?_
    filter_upwards [eventually_ge_atTop 2000] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    rw [norm_div, norm_mul, norm_exp, Complex.norm_natCast, mul_re, natCast_re, natCast_im,
      zero_mul, sub_zero, div_le_iff₀ (by positivity)]
    refine (hK N hN).trans (le_of_eq ?_)
    rw [Canon.SixOne.errorBound, show (N : ℝ) * ((potential x₀ y₀).re - 1 / 100000000) + K =
      K + -(1 / 100000000) * N + N * (potential x₀ y₀).re by ring, Real.exp_add, Real.exp_add]
    ring
  refine (((HasExpansion.of_succ hγ).add_negligible
    (isNegligible_rectangleIntegral_sub hs)).add_negligible hsum).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hint : ∫ u in S, exp (levelExponent N ((z₀ + realVec u) 0)
        ((z₀ + realVec u) 0 / 2 + (z₀ + realVec u) 1) - N * potentialFun z₀) =
      (∫ p in R₀, planeSummand N x₀ y₀ p) / exp (N * potential x₀ y₀) := by
    rw [← (measurePreserving_add_right volume c₀).setIntegral_preimage_emb
      (MeasurableEquiv.addRight c₀).measurableEmbedding (planeSummand N x₀ y₀) R₀,
      div_eq_mul_inv, ← integral_mul_const]
    refine setIntegral_congr_fun (hS ▸ measurableSet_Icc) fun u _ => ?_
    rw [hval, (hcoord u).2, (hcoord u).1, exp_sub, div_eq_mul_inv]
    rfl
  rw [hint, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg N), ofReal_natCast]
  simp only [R₀]
  field_simp
  ring

/-- The prefactor, freed of its exponential growth, has an expansion with a non-zero leading
coefficient. -/
theorem exists_hasExpansion_prefactor : ∃ p : ℕ → ℂ, p 0 ≠ 0 ∧
    HasExpansion (fun N : ℕ => prefactor N * exp (-(π * I * N / 8)) / (Real.sqrt N : ℂ)) p := by
  obtain ⟨e, he0, he⟩ := ((hasExpansion_monomial (-(π * I / 4)) 0).add
    (hasExpansion_monomial (π * I / 2 + π * I / 12) 1)).exists_exp
  refine ⟨fun i => -1 * e i, by simp [he0], (he.const_mul (-1)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsqrt : (Real.sqrt N : ℂ) = exp ((Real.log N : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN', ofReal_exp]
    push_cast
    ring_nf
  have hNexp : (N : ℂ) = exp (Real.log N : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hN', ofReal_natCast]
  symm
  rw [hsqrt, prefactor, qdilog_endpoint hN, dilog_half]
  nth_rw 1 [hNexp]
  rw [div_eq_mul_inv _ (exp _), ← exp_neg]
  simp only [neg_mul, one_mul, ← exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- The expansion of the double sum of `6₁` at a saddle. -/
theorem exists_expansion_kashaevSum (hs : IsSaddle x₀ y₀) :
    ∃ (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ ∀ d : ℕ,
      (fun N : ℕ => kashaevSum N /
          (exp (N * (potential x₀ y₀ + π * I / 8)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
          (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_hasExpansion_rectangleSum hs
  obtain ⟨p, hp0, hp⟩ := exists_hasExpansion_prefactor
  set den : ℕ → ℂ := fun N =>
    exp (N * (potential x₀ y₀ + π * I / 8)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ)
  have hsmall : IsNegligible fun N : ℕ =>
      (kashaevSum N - prefactor N * rectangleSum N) / den N := by
    refine isNegligible_of_norm_le (show (0 : ℝ) < 1 / 500 by norm_num) (Real.exp 20) 7 ?_
    filter_upwards [eventually_ge_atTop 2000] with N hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
    have hden : Real.exp (N * (potential x₀ y₀).re) ≤ ‖den N‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show ‖exp ((N : ℂ) * (potential x₀ y₀ + π * I / 8))‖ =
          Real.exp (N * (potential x₀ y₀).re) by simp [norm_exp, mul_re, div_ofNat_re]]
      exact le_mul_of_one_le_right (Real.exp_pos _).le
        ((Real.one_le_rpow hN1 (by norm_num)).trans (le_abs_self _))
    rw [norm_div]
    refine (div_le_div₀ (by positivity) (Canon.SixOne.norm_kashaevSum_sub_le hs hN)
      (Real.exp_pos _) hden).trans (le_of_eq ?_)
    have hlog : Real.exp (5 * (Real.log N + 4)) = (N : ℝ) ^ 5 * Real.exp 20 := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < N), ← Real.exp_nat_mul, ← Real.exp_add,
        Real.log_exp]
      push_cast
      ring_nf
    rw [show (N : ℝ) * ((potential x₀ y₀).re - 1 / 500) + 5 * (Real.log N + 4) =
      N * (potential x₀ y₀).re + -(1 / 500) * N + 5 * (Real.log N + 4) by ring,
      Real.exp_add, Real.exp_add, hlog]
    field_simp
  have hu : HasExpansion (fun N => kashaevSum N / den N) _ :=
    ((hp.mul hγ).add_negligible hsmall).congr' ((eventually_gt_atTop 0).mono fun N hN => by
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have hsq : (Real.sqrt N : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hN').ne'
      have h32 : (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) = N * (Real.sqrt N : ℂ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN', Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        push_cast
        ring
      have hexp : exp ((N : ℂ) * potential x₀ y₀) * exp (π * I * N / 8) =
          exp (N * (potential x₀ y₀ + π * I / 8)) := by
        rw [← exp_add]; ring_nf
      simp only [den, h32, ← hexp, exp_neg]
      field_simp [exp_ne_zero]
      ring)
  have hw : ∑ q ∈ Finset.antidiagonal 0, p q.1 * γ q.2 ≠ 0 := by simp [hp0, hγ0]
  obtain ⟨κ, hκ⟩ := hu.exists_normalForm hw
  exact ⟨_, κ, hw, fun d => (hκ d).congr_left fun N => by simp only [den, div_div]⟩

end VolumeConjecture.Expansion.SixOne

end
