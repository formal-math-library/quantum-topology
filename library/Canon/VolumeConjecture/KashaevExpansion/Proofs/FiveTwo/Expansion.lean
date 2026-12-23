import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Growth
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.SaddleGaussian
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Series
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The expansion of Kashaev's sum for `5₂` at its saddle

Kashaev's double sum is its prefactor times the sum over a rectangle around the saddle, up to a
relative error that is exponentially small; that sum is `N²` times the integral over the plane
through the saddle, which the saddle point method expands to every order, and the prefactor
contains the quantum dilogarithm at `1/2N`, known exactly.  So the sum is
`exp (N ς) N^(3/2) w (1 + ∑ κ i ħⁱ)` with `ς = V - 3π i/8`, `V` the value of the potential at
the saddle and `ħ = 2π i/N`.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.exists_expansion_kashaevSum`: the expansion, after a
  factor `exp (c/N)`.
* `VolumeConjecture.Expansion.FiveTwo.exists_expansion_conj_kashaevSum`: the same for its
  conjugate, with the conjugate rate.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Asymptotics Set Canon.QuantumDilog
open Canon.FiveTwo (logTerm logTermDeriv potential potentialFst potentialSnd strip IsSaddle
  levelExponent leftEnd rightEnd rectEnds rectangleIntegral rectangleSum kashaevSum prefactor)
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion.FiveTwo

variable {t₀ u₀ : ℂ}

/-- The pairs in the strip. -/
def domain : Set (Fin 2 → ℂ) := {z | z 0 ∈ strip ∧ z 1 ∈ strip}

/-- The potential as a function on `ℂ²`. -/
def potentialFun (z : Fin 2 → ℂ) : ℂ := potential (z 0) (z 1)

/-- The gradient of the potential. -/
def gradient (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![potentialFst (z 0) (z 1), potentialSnd (z 0) (z 1)]

/-- The second derivative of the potential. -/
def hessian (t u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![logTermDeriv (1 - t), -2 * π * I; -2 * π * I, 2 * logTermDeriv u]

/-- The coefficient of `N⁻ⁱ` in the exponent of the interpolated summand. -/
def coeff (i : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  (if i = 0 then -(π * I * (z 0 - z 1)) else 0) - 2 * dilogCoeff i (z 1) -
    dilogCoeff i (1 - z 0)

theorem isOpen_domain : IsOpen domain :=
  (Canon.FiveTwo.isOpen_strip.preimage (continuous_apply (A := fun _ : Fin 2 => ℂ) 0)).inter
    (Canon.FiveTwo.isOpen_strip.preimage (continuous_apply (A := fun _ : Fin 2 => ℂ) 1))

theorem differentiableOn_potentialFun : DifferentiableOn ℂ potentialFun domain := by
  have hd : DifferentiableOn ℂ dilog strip := fun t ht =>
    (Canon.FiveTwo.hasDerivAt_dilog ht.1 ht.2).differentiableAt.differentiableWithinAt
  have h1 := hd.comp (f := fun z : Fin 2 → ℂ => 1 - z 0) (s := domain) (by fun_prop)
    fun z hz => Canon.FiveTwo.one_sub_mem_strip hz.1
  have h2 := hd.comp (f := fun z : Fin 2 → ℂ => z 1) (s := domain) (by fun_prop) fun z hz => hz.2
  simp only [Function.comp_def] at h1 h2
  unfold potentialFun potential
  fun_prop

theorem differentiableOn_coeff (i : ℕ) : DifferentiableOn ℂ (coeff i) domain := by
  have h1 := (differentiableOn_dilogCoeff i).comp (f := fun z : Fin 2 → ℂ => 1 - z 0)
    (s := domain) (by fun_prop) fun z hz => Canon.FiveTwo.one_sub_mem_strip hz.1
  have h2 := (differentiableOn_dilogCoeff i).comp (f := fun z : Fin 2 → ℂ => z 1) (s := domain)
    (by fun_prop) fun z hz => hz.2
  simp only [Function.comp_def] at h1 h2
  unfold coeff
  split_ifs <;> fun_prop

/-- The derivative of the potential along a line. -/
theorem hasDerivAt_potentialFun_line {z : Fin 2 → ℂ} (hz : z ∈ domain) (v : Fin 2 → ℂ) :
    HasDerivAt (fun s : ℂ => potentialFun (z + s • v)) (∑ i, gradient z i * v i) 0 := by
  have hl : ∀ i, HasDerivAt (fun s : ℂ => z i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (z i)
  have h1 := (Canon.FiveTwo.hasDerivAt_dilog (Canon.FiveTwo.one_sub_mem_strip hz.1).1
    (Canon.FiveTwo.one_sub_mem_strip hz.1).2).comp_of_eq 0 ((hl 0).const_sub 1) (by simp)
  have h2 := (Canon.FiveTwo.hasDerivAt_dilog hz.2.1 hz.2.2).comp_of_eq 0 (hl 1) (by simp)
  have h := (((h2.sub_const (dilog (1 / 2))).const_mul (-2 : ℂ)).sub
    (h1.sub_const (dilog (1 / 2)))).sub
      (((hl 0).const_mul (2 * π * I)).mul ((hl 1).sub_const 1))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp [gradient, Fin.sum_univ_two, potentialFst, potentialSnd]
    ring
  · simp [potentialFun, potential]

/-- The derivative of the gradient along a line. -/
theorem hasDerivAt_gradient_line {z : Fin 2 → ℂ} (hz : z ∈ domain) (v : Fin 2 → ℂ) (i : Fin 2) :
    HasDerivAt (fun s : ℂ => gradient (z + s • v) i) (∑ j, hessian (z 0) (z 1) i j * v j) 0 := by
  have hl : ∀ i, HasDerivAt (fun s : ℂ => z i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (z i)
  have h1 := (Canon.FiveTwo.hasDerivAt_logTerm (Canon.FiveTwo.one_sub_mem_strip hz.1).1
    (Canon.FiveTwo.one_sub_mem_strip hz.1).2).comp_of_eq 0 ((hl 0).const_sub 1) (by simp)
  have h2 := (Canon.FiveTwo.hasDerivAt_logTerm hz.2.1 hz.2.2).comp_of_eq 0 (hl 1) (by simp)
  fin_cases i
  · refine ((h1.neg.sub (((hl 1).sub_const 1).const_mul (2 * π * I))).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [hessian, Fin.sum_univ_two]
      ring
    · simp [gradient, potentialFst]
  · refine (((h2.const_mul 2).sub ((hl 0).const_mul (2 * π * I))).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [hessian, Fin.sum_univ_two]
      ring
    · simp [gradient, potentialSnd]

/-- The exponent of the interpolated summand has an expansion uniform near the rectangle. -/
theorem exists_norm_levelExponent_sub_sum_le (n : ℕ) : ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ z : Fin 2 → ℂ,
    (z 0).re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |(z 0).im| ≤ 7 / 100 →
    (z 1).re ∈ Icc (13 / 20 : ℝ) (24 / 25) → |(z 1).im| ≤ 7 / 100 →
      ‖levelExponent N (z 0) (z 1) - N * potentialFun z -
        ∑ i ∈ Finset.range (n + 1), coeff i z / (N : ℂ) ^ i‖ ≤ C / (N : ℝ) ^ (n + 1) := by
  obtain ⟨C, hC⟩ := exists_norm_qdilog_sub_sum_le (show (0 : ℝ) < 1 / 25 by norm_num) (7 / 100) n
  refine ⟨3 * C, fun N hN z ht hti hu hui => ?_⟩
  have h1 := hC N hN (z 1) (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [abs_le.1 hui])
  have h2 := hC N hN (1 - z 0) (by simp; linarith [ht.2]) (by simp; linarith [ht.1])
    (by simp; linarith [abs_le.1 hti])
  have e : levelExponent N (z 0) (z 1) - N * potentialFun z -
      ∑ i ∈ Finset.range (n + 1), coeff i z / (N : ℂ) ^ i =
      -2 * (qdilog N (z 1) - N * dilog (z 1) -
        ∑ i ∈ Finset.range (n + 1), dilogCoeff i (z 1) / (N : ℂ) ^ i) -
      (qdilog N (1 - z 0) - N * dilog (1 - z 0) -
        ∑ i ∈ Finset.range (n + 1), dilogCoeff i (1 - z 0) / (N : ℂ) ^ i) := by
    simp only [levelExponent, potentialFun, potential, coeff, sub_div, Finset.sum_sub_distrib,
      mul_div_assoc, ← Finset.mul_sum, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_range,
      n.succ_pos, if_true, pow_zero, div_one]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_two, mul_div_assoc]
  linarith

/-- An integral over a rectangle in `ℝ²` as an iterated integral. -/
theorem setIntegral_Icc_fin_two {g : (Fin 2 → ℝ) → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc ![a, c] ![b, d])) :
    ∫ p in Icc ![a, c] ![b, d], g p = ∫ x in a..b, ∫ u in c..d, g ![x, u] := by
  have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹' Icc ![a, c] ![b, d] =
      Icc a b ×ˢ Icc c d := by
    ext p
    simp [Pi.le_def, Fin.forall_fin_two, Prod.le_def]
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g _, hpre]
  have hc : ContinuousOn (fun p : ℝ × ℝ => g ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p))
      (Icc a b ×ˢ Icc c d) := by
    refine hg.comp (f := fun p : ℝ × ℝ => (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p) ?_
      fun p hp => hpre.ge hp
    exact Continuous.continuousOn (by
      simpa [MeasurableEquiv.finTwoArrow] using
        (by fun_prop : Continuous fun p : ℝ × ℝ => ![p.1, p.2]))
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  rfl

/-- The interpolated summand on the plane through the saddle. -/
def planeSummand (N : ℕ) (t₀ u₀ : ℂ) (p : Fin 2 → ℝ) : ℂ :=
  exp (levelExponent N (p 0 + t₀.im * I) (p 1 + u₀.im * I))

/-- Outside the rectangle `[1/24, 1/3] × [2/3, 23/24]` the plane through the saddle contributes
negligibly. -/
theorem isNegligible_rectangleIntegral_sub (hs : IsSaddle t₀ u₀) :
    IsNegligible fun N : ℕ => (N : ℂ) * ((rectangleIntegral N t₀.im u₀.im -
      ∫ p in Icc (![1 / 24, 2 / 3] : Fin 2 → ℝ) ![1 / 3, 23 / 24], planeSummand N t₀ u₀ p) /
        exp (N * potential t₀ u₀)) := by
  refine isNegligible_of_norm_le (show (0 : ℝ) < 1 / 1440 by norm_num) (Real.exp 2) 1 ?_
  filter_upwards [Canon.FiveTwo.eventually_norm_exp_levelExponent_le, eventually_ge_atTop 600]
    with N hexpN hN
  obtain ⟨hle, -, ha, hb⟩ := rectEnds hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set a := (leftEnd N : ℝ) / N
  set b := (rightEnd N : ℝ) / N
  set R := Icc (![a, 1 - b] : Fin 2 → ℝ) ![b, 1 - a]
  set R₀ := Icc (![1 / 24, 2 / 3] : Fin 2 → ℝ) ![1 / 3, 23 / 24]
  have hmem : ∀ p ∈ R, p 0 ∈ Icc (1 / 25 : ℝ) (7 / 20) ∧ p 1 ∈ Icc (13 / 20 : ℝ) (24 / 25) := by
    intro p hp
    simp only [R, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hp
    exact ⟨⟨by linarith [ha.1], by linarith [hb.2]⟩, ⟨by linarith [hb.2], by linarith [ha.1]⟩⟩
  have hcont : ContinuousOn (planeSummand N t₀ u₀) R := by
    have h0 := (Canon.FiveTwo.continuousOn_levelExponent (N := N) (by omega)).1.comp
      (s := R) (f := fun p : Fin 2 → ℝ => ((p 0 : ℂ) + t₀.im * I, (p 1 : ℂ) + u₀.im * I))
      (by fun_prop)
      fun p hp => ⟨Canon.FiveTwo.vert_mem_strip (by linarith [(hmem p hp).1.1])
        (by linarith [(hmem p hp).1.2]) _, Canon.FiveTwo.vert_mem_strip
        (by linarith [(hmem p hp).2.1]) (by linarith [(hmem p hp).2.2]) _⟩
    exact h0.cexp
  have hsub : R₀ ⊆ R := Icc_subset_Icc
    (by simp [Pi.le_def, Fin.forall_fin_two]; exact ⟨by linarith [ha.2], by linarith [hb.1]⟩)
    (by simp [Pi.le_def, Fin.forall_fin_two]; exact ⟨by linarith [hb.1], by linarith [ha.2]⟩)
  have hrect : rectangleIntegral N t₀.im u₀.im = ∫ p in R, planeSummand N t₀ u₀ p := by
    rw [setIntegral_Icc_fin_two (by linarith [ha.2, hb.1]) (by linarith [ha.2, hb.1]) hcont]
    rfl
  have hint : IntegrableOn (planeSummand N t₀ u₀) R :=
    hcont.integrableOn_compact isCompact_Icc
  rw [hrect, ← setIntegral_sdiff measurableSet_Icc hint hsub]
  have hbound : ∀ p ∈ R \ R₀, ‖planeSummand N t₀ u₀ p‖ ≤
      Real.exp (N * ((potential t₀ u₀).re - 1 / 1440) + 2) := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨h1, h2⟩ := hmem p hp
    refine (hexpN _ _ (by simpa using h1)
      (by simpa [abs_of_nonneg hs.im_fst.1] using hs.im_fst.2) (by simpa using h2)
      (by simpa [abs_of_nonneg hs.im_snd.1] using hs.im_snd.2)).trans (Real.exp_le_exp.2 ?_)
    have hq := Canon.FiveTwo.re_potential_saddle_plane_le hs h1 h2
    have hfar : 1 / 144 ≤ (p 0 - t₀.re) ^ 2 + 2 * (p 1 - u₀.re) ^ 2 := by
      have far : ∀ x y z : ℝ, x ≤ -(1 / 12) ∨ 1 / 12 ≤ x → z = x ^ 2 + y → 0 ≤ y → 1 / 144 ≤ z := by
        rintro x y z (h | h) rfl hy <;> nlinarith
      simp only [R₀, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, not_and_or, not_le] at hp'
      rcases hp' with (h | h) | h | h
      · exact far _ _ _ (Or.inl (by linarith [hs.re_fst.1])) rfl (by positivity)
      · exact far (p 1 - u₀.re) ((p 1 - u₀.re) ^ 2 + (p 0 - t₀.re) ^ 2) _
          (Or.inl (by linarith [hs.re_snd.1])) (by ring) (by positivity)
      · exact far _ _ _ (Or.inr (by linarith [hs.re_fst.2])) rfl (by positivity)
      · exact far (p 1 - u₀.re) ((p 1 - u₀.re) ^ 2 + (p 0 - t₀.re) ^ 2) _
          (Or.inr (by linarith [hs.re_snd.2])) (by ring) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hfar hN'.le]
  have hvol : volume.real (R \ R₀) ≤ 1 := by
    refine (measureReal_mono sdiff_subset isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun i => by fin_cases i <;> simp <;>
      linarith [ha.2, hb.1]), Fin.prod_univ_two]
    simp
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_exp, mul_re, natCast_re, natCast_im,
    zero_mul, sub_zero]
  calc (N : ℝ) * (‖∫ p in R \ R₀, planeSummand N t₀ u₀ p‖ /
        Real.exp (N * (potential t₀ u₀).re))
      ≤ N * (Real.exp (N * ((potential t₀ u₀).re - 1 / 1440) + 2) * 1 /
          Real.exp (N * (potential t₀ u₀).re)) := by
        gcongr
        refine (norm_setIntegral_le_of_norm_le_const ?_ hbound).trans ?_
        · exact (measure_mono sdiff_subset).trans_lt isCompact_Icc.measure_lt_top
        · exact mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le
    _ = _ := by
        rw [mul_one, ← Real.exp_sub, pow_one, mul_assoc (Real.exp 2) (N : ℝ),
          mul_comm (Real.exp 2), mul_assoc (N : ℝ), ← Real.exp_add]
        ring_nf

/-- The sum over the rectangle has an expansion with a non-zero leading coefficient. -/
theorem exists_hasExpansion_rectangleSum (hs : IsSaddle t₀ u₀) : ∃ γ : ℕ → ℂ, γ 0 ≠ 0 ∧
    HasExpansion (fun N => rectangleSum N / (N * exp (N * potential t₀ u₀))) γ := by
  set R₀ := Icc (![1 / 24, 2 / 3] : Fin 2 → ℝ) ![1 / 3, 23 / 24]
  set c₀ : Fin 2 → ℝ := ![t₀.re, u₀.re]
  set z₀ : Fin 2 → ℂ := ![t₀, u₀]
  set S := (fun x : Fin 2 → ℝ => x + c₀) ⁻¹' R₀
  have hS : S = Icc (![1 / 24, 2 / 3] - c₀) (![1 / 3, 23 / 24] - c₀) :=
    preimage_add_const_Icc _ _ _
  have hS0 : S ∈ 𝓝 0 := by
    refine (by fun_prop : Continuous fun x : Fin 2 → ℝ => x + c₀).continuousAt.preimage_mem_nhds ?_
    rw [zero_add]
    refine pi_Icc_mem_nhds ?_ ?_ <;>
      intro i <;> fin_cases i <;> simp [c₀] <;>
      linarith [hs.re_fst.1, hs.re_fst.2, hs.re_snd.1, hs.re_snd.2]
  have hcoord : ∀ x : Fin 2 → ℝ, (z₀ + realVec x) 0 = ((x + c₀) 0 : ℝ) + t₀.im * I ∧
      (z₀ + realVec x) 1 = ((x + c₀) 1 : ℝ) + u₀.im * I := fun x => by
    constructor <;> refine Complex.ext ?_ ?_ <;> simp [z₀, c₀, realVec, add_comm]
  have hplane : ∀ x ∈ S, (x + c₀) 0 ∈ Icc (1 / 25 : ℝ) (7 / 20) ∧
      (x + c₀) 1 ∈ Icc (13 / 20 : ℝ) (24 / 25) := fun x hx => by
    simp only [S, R₀, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hSU : ∀ x ∈ S, z₀ + realVec x ∈ domain := fun x hx => by
    obtain ⟨h1, h2⟩ := hplane x hx
    refine ⟨?_, ?_⟩
    · rw [(hcoord x).1]
      exact Canon.FiveTwo.vert_mem_strip (by linarith [h1.1]) (by linarith [h1.2]) _
    · rw [(hcoord x).2]
      exact Canon.FiveTwo.vert_mem_strip (by linarith [h2.1]) (by linarith [h2.2]) _
  have hz₀ : z₀ ∈ domain := ⟨hs.mem_strip.1, hs.mem_strip.2⟩
  have hfg : ∀ᶠ z in 𝓝 z₀, ∀ v, HasDerivAt (fun t : ℂ => potentialFun (z + t • v))
      (∑ i, gradient z i * v i) 0 :=
    Filter.mem_of_superset (isOpen_domain.mem_nhds hz₀) fun z hz v =>
      hasDerivAt_potentialFun_line hz v
  have hcrit : fderiv ℂ potentialFun z₀ = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h : HasFDerivAt potentialFun (fderiv ℂ potentialFun z₀) z₀ :=
      (differentiableOn_potentialFun.differentiableAt (isOpen_domain.mem_nhds hz₀)).hasFDerivAt
    have e := (h.hasLineDerivAt v).unique (hfg.self_of_nhds v)
    rw [e]
    simp [gradient, z₀, Fin.sum_univ_two, hs.fst, hs.snd]
  have hmax : ∀ x ∈ S, (potentialFun (z₀ + realVec x)).re ≤
      (potentialFun z₀).re - 1 / 10 * ‖x‖ ^ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := hplane x hx
    have h := Canon.FiveTwo.re_potential_saddle_plane_le hs h1 h2
    have hnorm : ‖x‖ ^ 2 ≤ x 0 ^ 2 + 2 * x 1 ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + 2 * x 1 ^ 2)]
      refine pow_le_pow_left₀ (norm_nonneg x) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) 2 <;>
        refine Real.abs_le_sqrt ?_ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp only [potentialFun, (hcoord x).1, (hcoord x).2]
    simp only [Pi.add_apply, c₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_sub_cancel_right] at h
    simp only [z₀, c₀, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  obtain ⟨γ, hγ0, hγ⟩ := exists_saddle_expansion isOpen_domain (hS ▸ isCompact_Icc) hS0 hSU
    differentiableOn_potentialFun hcrit (show (0 : ℝ) < 1 / 10 by norm_num) hmax
    differentiableOn_coeff
    (h := fun N x => levelExponent N ((z₀ + realVec x) 0) ((z₀ + realVec x) 1))
    ((eventually_gt_atTop 0).mono fun N hN =>
      (Canon.FiveTwo.continuousOn_levelExponent hN).1.comp
        (f := fun x : Fin 2 → ℝ => ((z₀ + realVec x) 0, (z₀ + realVec x) 1))
        (by unfold realVec; fun_prop) fun x hx => hSU x hx)
    (fun n => by
      obtain ⟨C, hC⟩ := exists_norm_levelExponent_sub_sum_le n
      refine ⟨C, (eventually_gt_atTop 0).mono fun N hN x hx => hC N hN _ ?_ ?_ ?_ ?_⟩ <;>
        simp only [(hcoord x).1, (hcoord x).2]
      · simpa using (hplane x hx).1
      · simpa [abs_of_nonneg hs.im_fst.1] using hs.im_fst.2
      · simpa using (hplane x hx).2
      · simpa [abs_of_nonneg hs.im_snd.1] using hs.im_snd.2)
  refine ⟨γ, ?_, ?_⟩
  · rw [hγ0]
    exact mul_ne_zero (exp_ne_zero _) (integral_exp_saddleForm_ne_zero isOpen_domain hz₀
      differentiableOn_potentialFun hcrit hS0 (show (0 : ℝ) < 1 / 10 by norm_num) hmax hfg
      (hasDerivAt_gradient_line hz₀))
  have hsum : IsNegligible fun N : ℕ =>
      (rectangleSum N - N ^ 2 * rectangleIntegral N t₀.im u₀.im) /
        (N * exp (N * potential t₀ u₀)) := by
    refine isNegligible_of_norm_le (show (0 : ℝ) < 1 / 2000 by norm_num) (20 * Real.exp 2) 1 ?_
    filter_upwards [Canon.FiveTwo.eventually_norm_sum_sub_integral_le hs, eventually_gt_atTop 0]
      with N hN hN0
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    rw [norm_div, norm_mul, norm_exp, Complex.norm_natCast, mul_re, natCast_re, natCast_im,
      zero_mul, sub_zero, div_le_iff₀ (by positivity)]
    refine hN.trans (le_of_eq ?_)
    rw [show (N : ℝ) * ((potential t₀ u₀).re - 1 / 2000) + 2 =
      2 + -(1 / 2000) * N + N * (potential t₀ u₀).re by ring, Real.exp_add, Real.exp_add]
    ring
  refine (((HasExpansion.of_succ hγ).add_negligible
    (isNegligible_rectangleIntegral_sub hs)).add_negligible hsum).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hint : ∫ x in S, exp (levelExponent N ((z₀ + realVec x) 0) ((z₀ + realVec x) 1) -
        N * potentialFun z₀) =
      (∫ p in R₀, planeSummand N t₀ u₀ p) / exp (N * potential t₀ u₀) := by
    rw [← (measurePreserving_add_right volume c₀).setIntegral_preimage_emb
      (MeasurableEquiv.addRight c₀).measurableEmbedding (planeSummand N t₀ u₀) R₀,
      div_eq_mul_inv, ← integral_mul_const]
    refine setIntegral_congr_fun (hS ▸ measurableSet_Icc) fun x _ => ?_
    rw [(hcoord x).1, (hcoord x).2, exp_sub, div_eq_mul_inv]
    rfl
  rw [hint, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg N), ofReal_natCast]
  field_simp
  ring

/-- The prefactor, freed of its exponential growth, has an expansion with a non-zero leading
coefficient. -/
theorem exists_hasExpansion_prefactor (c : ℂ) : ∃ p : ℕ → ℂ, p 0 ≠ 0 ∧
    HasExpansion (fun N : ℕ => exp (c / N) * prefactor N * exp (3 * π * I * N / 8) /
      (Real.sqrt N : ℂ)) p := by
  obtain ⟨e, he0, he⟩ := ((hasExpansion_monomial (3 * π * I / 4) 0).add
    (hasExpansion_monomial (c + π * I / 2 - π * I / 4) 1)).exists_exp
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
  simp only [div_eq_mul_inv _ (exp _), ← exp_neg]
  nth_rw 3 [hNexp]
  rw [div_eq_mul_inv _ (exp _), ← exp_neg]
  simp only [neg_mul, mul_neg, one_mul, ← exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- The expansion of Kashaev's sum of `5₂`, times `exp (c/N)`, at a saddle. -/
theorem exists_expansion_kashaevSum (hs : IsSaddle t₀ u₀) (c : ℂ) :
    ∃ (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ ∀ d : ℕ,
      (fun N : ℕ => exp (c / N) * kashaevSum N /
          (exp (N * (potential t₀ u₀ - 3 * π * I / 8)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
          (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_hasExpansion_rectangleSum hs
  obtain ⟨p, hp0, hp⟩ := exists_hasExpansion_prefactor c
  set den : ℕ → ℂ := fun N =>
    exp (N * (potential t₀ u₀ - 3 * π * I / 8)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ)
  have hre : ∀ N : ℕ, ‖exp ((N : ℂ) * (potential t₀ u₀ - 3 * π * I / 8))‖ =
      Real.exp (N * (potential t₀ u₀).re) := fun N => by
    simp [norm_exp, mul_re, div_ofNat_re]
  have hsmall : IsNegligible fun N : ℕ =>
      exp (c / N) * (kashaevSum N - prefactor N * rectangleSum N) / den N := by
    refine isNegligible_of_norm_le (show (0 : ℝ) < 1 / 1000 by norm_num)
      (Real.exp (‖c‖ + 12)) 5 ?_
    filter_upwards [eventually_ge_atTop 600] with N hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
    have hden : Real.exp (N * (potential t₀ u₀).re) ≤ ‖den N‖ := by
      rw [norm_mul, hre, Complex.norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_right (Real.exp_pos _).le
        ((Real.one_le_rpow hN1 (by norm_num)).trans (le_abs_self _))
    have hexp : ‖exp (c / N)‖ ≤ Real.exp ‖c‖ := by
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg c) hN1
    rw [norm_div, norm_mul]
    refine (div_le_div₀ (by positivity) (mul_le_mul hexp
      (Canon.FiveTwo.norm_kashaevSum_sub_le hs hN) (norm_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos _) hden).trans (le_of_eq ?_)
    have hlog : Real.exp (3 * (Real.log N + 4)) = (N : ℝ) ^ 3 * Real.exp 12 := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < N), ← Real.exp_nat_mul, ← Real.exp_add,
        Real.log_exp]
      push_cast
      ring_nf
    rw [show (N : ℝ) * ((potential t₀ u₀).re - 1 / 1000) + 3 * (Real.log N + 4) =
      N * (potential t₀ u₀).re + -(1 / 1000) * N + 3 * (Real.log N + 4) by ring,
      Real.exp_add, Real.exp_add, hlog, Real.exp_add]
    field_simp
  have hu : HasExpansion (fun N => exp (c / N) * kashaevSum N / den N) _ :=
    ((hp.mul hγ).add_negligible hsmall).congr' ((eventually_gt_atTop 0).mono fun N hN => by
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have hsq : (Real.sqrt N : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hN').ne'
      have h32 : (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) = N * (Real.sqrt N : ℂ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN', Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        push_cast
        ring
      have hexp : exp ((N : ℂ) * (potential t₀ u₀ - 3 * π * I / 8)) * exp (3 * π * I * N / 8) =
          exp (N * potential t₀ u₀) := by
        rw [← exp_add]; ring_nf
      simp only [den, h32, ← hexp]
      field_simp [exp_ne_zero]
      ring)
  have hw : ∑ q ∈ Finset.antidiagonal 0, p q.1 * γ q.2 ≠ 0 := by simp [hp0, hγ0]
  obtain ⟨κ, hκ⟩ := hu.exists_normalForm hw
  exact ⟨_, κ, hw, fun d => (hκ d).congr_left fun N => by simp only [den, div_div]⟩

/-- The expansion of the conjugate of Kashaev's sum of `5₂`, times `exp (c/N)`. -/
theorem exists_expansion_conj_kashaevSum (hs : IsSaddle t₀ u₀) (c : ℂ) :
    ∃ (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ ∀ d : ℕ,
      (fun N : ℕ => exp (c / N) * conj (kashaevSum N) /
          (exp (N * conj (potential t₀ u₀ - 3 * π * I / 8)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
          (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  obtain ⟨w, κ, hw, h⟩ := exists_expansion_kashaevSum hs (conj c)
  refine ⟨conj w, fun i => (-1) ^ i * conj (κ i), (map_ne_zero _).2 hw, fun d =>
    (isBigO_normalForm_conj (h d)).congr_left fun N => ?_⟩
  simp only [map_div₀, map_mul, ← exp_conj, conj_conj, map_natCast, conj_ofReal]

end VolumeConjecture.Expansion.FiveTwo

end
