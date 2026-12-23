/-
Tests for the terms of a polyhomogeneous expansion with complex values.
-/
import Canon.Published3.NahmPole.ExpansionTerm
import Canon.Gauge.NahmPole.Polyhomogeneous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the terms of a polyhomogeneous expansion

The real part of a term is the term of `KapustinWitten.IsPolyhomogeneousOn`; the product of two
terms is a term; `y ∂_y` multiplies `y^γ` by `γ` and lowers the power of the logarithm.  The finite
sums of terms contain `√y log y sin x⁰`; the functions `exp (1 / y)`, which grows faster than every
power, and `|x⁰|`, whose coefficient is not smooth, are no such sums.
-/

noncomputable section

namespace Published3.NahmPole.ExpansionTermSanity

open KapustinWitten Set Filter
open scoped ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The term with exponent one half and no logarithm is the square root times the coefficient. -/
theorem complexTerm_half (c : (Fin 3 → ℝ) → F) {z : Coord} (hz : 0 < z 3) :
    complexTerm (1 / 2) 0 c z = (Real.sqrt (z 3) : ℂ) • c (Fin.init z) := by
  have h : ((z 3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((z 3 ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hz.le]
    norm_num
  rw [complexTerm, pow_zero, mul_one, h, Real.sqrt_eq_rpow]

/-- The power and the logarithm of the normal coordinate in a term. -/
theorem complexTerm_exp (γ : ℂ) (p : ℕ) (c : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) (t : ℝ) :
    complexTerm γ p c (Fin.snoc x (Real.exp t)) = (Complex.exp (t * γ) * (t : ℂ) ^ p) • c x := by
  have h3 : (Fin.snoc x (Real.exp t) : Coord) 3 = Real.exp t := Fin.snoc_last (α := fun _ => ℝ) _ _
  have h1 : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos t).ne'
  have h2 : Complex.log ((Real.exp t : ℝ) : ℂ) = t := by
    rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  have h4 : (Fin.init (Fin.snoc x (Real.exp t) : Coord) : Fin 3 → ℝ) = x :=
    Fin.init_snoc (α := fun _ => ℝ) _ _
  rw [complexTerm, h3, Real.log_exp, Complex.cpow_def_of_ne_zero h1, h2, h4]

/-- The function `y^i` has the value `-1` at `y = exp π`. -/
theorem complexTerm_I : complexTerm Complex.I 0 (fun _ => (1 : ℂ))
    (Fin.snoc (0 : Fin 3 → ℝ) (Real.exp Real.pi)) = -1 := by
  rw [complexTerm_exp, Complex.exp_pi_mul_I]
  simp

/-- The real part of a term with complex values is the term of real expansions. -/
theorem re_complexTerm (γ : ℂ) (p : ℕ) (c : (Fin 3 → ℝ) → ℂ) {z : Coord} (hz : 0 < z 3) :
    (complexTerm γ p c z).re = expansionTerm (γ, p) (fun x => ((c x).re, (c x).im)) z := by
  have h1 : ((z 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have h2 : ((z 3 : ℝ) : ℂ) ^ γ = ((z 3 ^ γ.re : ℝ) : ℂ) *
      ((Real.cos (γ.im * Real.log (z 3)) : ℝ) + (Real.sin (γ.im * Real.log (z 3)) : ℝ) *
        Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero h1, ← Complex.ofReal_log hz.le, Real.rpow_def_of_pos hz,
      Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [mul_comm]
  have key (r C S L : ℝ) (w : ℂ) :
      ((r : ℂ) * (C + S * Complex.I) * (L : ℂ) * w).re = r * L * (C * w.re - S * w.im) := by
    simp
    ring
  rw [complexTerm, h2, ← Complex.ofReal_pow, smul_eq_mul, key]
  rfl

/-- Along `y ∂_y` a term is multiplied by its exponent, and the power of the logarithm drops by
one. -/
theorem fderiv_complexTerm (γ : ℂ) (p : ℕ) {c : (Fin 3 → ℝ) → F} (hc : Differentiable ℝ c)
    {z : Coord} (hz : 0 < z 3) :
    z 3 • fderiv ℝ (complexTerm γ p c) z (Pi.single 3 1) =
      γ • complexTerm γ p c z + (p : ℂ) • complexTerm γ (p - 1) c z := by
  have h1 : ((z 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hr : HasDerivAt (fun y : ℝ => (y : ℂ) ^ γ * (Real.log y : ℂ) ^ p)
      (γ * (z 3 : ℂ) ^ (γ - 1) * (Real.log (z 3) : ℂ) ^ p +
        (z 3 : ℂ) ^ γ * (p * (Real.log (z 3) : ℂ) ^ (p - 1) * ((z 3)⁻¹ : ℝ))) (z 3) := by
    have hm : ((z 3 : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hz
    exact ((((hasDerivAt_id ((z 3 : ℝ) : ℂ)).cpow_const (c := γ) hm).comp_ofReal).mul
      (((Real.hasDerivAt_log hz.ne').ofReal_comp).pow p)).congr_deriv (by simp)
  let J : Coord →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.castSucc
  have hJ3 : J (Pi.single 3 1) = 0 := by
    funext b
    exact Pi.single_eq_of_ne (show b.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last b).ne) _
  have hc' : HasFDerivAt (fun w : Coord => c (Fin.init w)) ((fderiv ℝ c (Fin.init z)).comp J) z :=
    (hc (Fin.init z)).hasFDerivAt.comp z J.hasFDerivAt
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
  have hF : HasFDerivAt (complexTerm γ p c) _ z := (hr.hasFDerivAt.comp z h3).smul hc'
  rw [hF.fderiv]
  have h2 : ((z 3 : ℝ) : ℂ) ^ (γ - 1) = (z 3 : ℂ) ^ γ / (z 3 : ℂ) := by
    rw [Complex.cpow_sub _ _ h1, Complex.cpow_one]
  simp only [complexTerm]
  simp [hJ3, smul_smul, h2]
  rw [← Complex.coe_smul, smul_smul, ← add_smul]
  congr 1
  field_simp

/-- The product of two terms is a term. -/
theorem complexTerm_mul (γ δ : ℂ) (p q : ℕ) (a : (Fin 3 → ℝ) → ℂ) (c : (Fin 3 → ℝ) → F) {z : Coord}
    (hz : 0 < z 3) :
    complexTerm γ p a z • complexTerm δ q c z =
      complexTerm (γ + δ) (p + q) (fun x => a x • c x) z := by
  have h1 : ((z 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [complexTerm, smul_smul, smul_eq_mul, Complex.cpow_add _ _ h1, pow_add]
  congr 1
  ring

/-- The finite sums are the sums of finite families of terms with smooth coefficients. -/
theorem mem_finiteExpansions_iff {U : Set (Fin 3 → ℝ)}
    {f : {z : Coord // Fin.init z ∈ U ∧ 0 < z 3} → F} :
    f ∈ finiteExpansions U F ↔ ∃ (n : ℕ) (γ : Fin n → ℂ) (p : Fin n → ℕ)
      (c : Fin n → (Fin 3 → ℝ) → F), (∀ i, ContDiffOn ℝ ∞ (c i) U) ∧
        ∀ z, f z = ∑ i, complexTerm (γ i) (p i) (c i) z := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨γ, p, c, hc, hf⟩ := hf
      exact ⟨1, fun _ => γ, fun _ => p, fun _ => c, fun _ => hc, fun z => by simp [hf z]⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun z => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨n, γ, p, c, hc, hf⟩ := hf
      obtain ⟨m, δ, q, d, hd, hg⟩ := hg
      refine ⟨n + m, Fin.append γ δ, Fin.append p q, Fin.append c d, fun i => ?_, fun z => ?_⟩
      · induction i using Fin.addCases with
        | left i => simpa using hc i
        | right i => simpa using hd i
      · simp [Fin.sum_univ_add, hf z, hg z]
    | smul a f _ hf =>
      obtain ⟨n, γ, p, c, hc, hf⟩ := hf
      refine ⟨n, γ, p, fun i x => a • c i x, fun i => (hc i).const_smul a, fun z => ?_⟩
      rw [Pi.smul_apply, hf z, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [complexTerm, smul_comm a]
  · rintro ⟨n, γ, p, c, hc, hf⟩
    have h : f = ∑ i, fun z : {z : Coord // Fin.init z ∈ U ∧ 0 < z 3} =>
        complexTerm (γ i) (p i) (c i) z := by
      funext z
      simp [hf z]
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨γ i, p i, c i, hc i, fun _ => rfl⟩

/-- The function `√y log y sin x⁰` is a finite polyhomogeneous sum. -/
theorem sqrt_log_sin_mem :
    (fun z : {z : Coord // Fin.init z ∈ (univ : Set (Fin 3 → ℝ)) ∧ 0 < z 3} =>
      ((Real.sqrt (z.1 3) * Real.log (z.1 3) * Real.sin (z.1 0) : ℝ) : ℂ)) ∈
        finiteExpansions univ ℂ := by
  refine Submodule.subset_span ⟨1 / 2, 1, fun x => ((Real.sin (x 0) : ℝ) : ℂ), ?_, fun z => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ (0 : Fin 3)))).contDiffOn
  · have h := complexTerm_half (fun _ => (1 : ℂ)) z.2.2
    simp only [complexTerm, pow_zero, mul_one, smul_eq_mul] at h
    simp only [complexTerm, pow_one, smul_eq_mul, h]
    push_cast
    rfl

/-- The function `exp (1 / y)` is no finite polyhomogeneous sum: it grows faster at `y = 0` than
every power of `y`. -/
theorem exp_inv_notMem :
    (fun z : {z : Coord // Fin.init z ∈ (univ : Set (Fin 3 → ℝ)) ∧ 0 < z 3} =>
      ((Real.exp (1 / z.1 3) : ℝ) : ℂ)) ∉ finiteExpansions univ ℂ := by
  intro h
  obtain ⟨n, γ, p, c, -, h⟩ := mem_finiteExpansions_iff.1 h
  have h1 (s : ℝ) : ((Real.exp (Real.exp s) : ℝ) : ℂ) =
      ∑ i, (Complex.exp ((-s : ℝ) * γ i) * ((-s : ℝ) : ℂ) ^ p i) • c i 0 := by
    have h2 : (Fin.snoc (0 : Fin 3 → ℝ) (Real.exp (-s)) : Coord) 3 = Real.exp (-s) :=
      Fin.snoc_last (α := fun _ => ℝ) _ _
    have h3 := h ⟨Fin.snoc (0 : Fin 3 → ℝ) (Real.exp (-s)), mem_univ _, h2 ▸ Real.exp_pos _⟩
    simp only [complexTerm_exp, h2, one_div, ← Real.exp_neg, neg_neg] at h3
    exact h3
  have h2 : Tendsto (fun s : ℝ => ∑ i, ‖(Complex.exp ((-s : ℝ) * γ i) * ((-s : ℝ) : ℂ) ^ p i) •
      c i 0‖ * Real.exp (-Real.exp s)) atTop (𝓝 (∑ _i : Fin n, 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (-(γ i).re)
    have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + p i)).comp
      Real.tendsto_exp_atTop).const_mul ‖c i 0‖
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_ h3
    filter_upwards [eventually_ge_atTop 0] with s hs
    have h4 : ‖Complex.exp ((-s : ℝ) * γ i)‖ ≤ Real.exp s ^ N := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      simp
      nlinarith
    have h5 : ‖((-s : ℝ) : ℂ) ^ p i‖ ≤ Real.exp s ^ p i := by
      rw [norm_pow, Complex.norm_real, norm_neg, Real.norm_of_nonneg hs]
      exact pow_le_pow_left₀ hs ((Real.add_one_le_exp s).trans' (by linarith)) _
    rw [norm_smul, norm_mul, Function.comp_apply, pow_add]
    have h6 := mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
    have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (norm_nonneg (c i 0))
      (Real.exp_pos (-Real.exp s)).le)
    linarith
  have h3 : ∀ s : ℝ, 1 ≤ ∑ i, ‖(Complex.exp ((-s : ℝ) * γ i) * ((-s : ℝ) : ℂ) ^ p i) • c i 0‖ *
      Real.exp (-Real.exp s) := by
    intro s
    rw [← Finset.sum_mul]
    have h4 := norm_sum_le Finset.univ
      fun i => (Complex.exp ((-s : ℝ) * γ i) * ((-s : ℝ) : ℂ) ^ p i) • c i 0
    rw [← h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
    calc (1 : ℝ) = Real.exp (Real.exp s) * Real.exp (-Real.exp s) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have h4 := ge_of_tendsto' h2 h3
  simp at h4
  linarith

/-- The function `|x⁰|` is no finite polyhomogeneous sum, since its coefficient is not smooth. -/
theorem abs_notMem :
    (fun z : {z : Coord // Fin.init z ∈ (univ : Set (Fin 3 → ℝ)) ∧ 0 < z 3} =>
      ((|z.1 0| : ℝ) : ℂ)) ∉ finiteExpansions univ ℂ := by
  intro h
  obtain ⟨n, γ, p, c, hc, h⟩ := mem_finiteExpansions_iff.1 h
  have h1 : (fun r : ℝ => |r|) = fun r => (∑ i, (Complex.exp ((0 : ℝ) * γ i) *
      ((0 : ℝ) : ℂ) ^ p i) • c i (Pi.single 0 r)).re := by
    funext r
    have h2 : (Fin.snoc (Pi.single 0 r : Fin 3 → ℝ) (Real.exp 0) : Coord) 3 = Real.exp 0 :=
      Fin.snoc_last (α := fun _ => ℝ) _ _
    have h3 := h ⟨Fin.snoc (Pi.single 0 r : Fin 3 → ℝ) (Real.exp 0), mem_univ _,
      h2 ▸ Real.exp_pos _⟩
    have h4 : (Fin.snoc (Pi.single 0 r : Fin 3 → ℝ) (Real.exp 0) : Coord) 0 = r := by
      refine (Fin.snoc_castSucc (α := fun _ => ℝ) (Real.exp 0) (Pi.single 0 r : Fin 3 → ℝ)
        0).trans ?_
      simp
    simp only [complexTerm_exp, h4] at h3
    rw [← h3, Complex.ofReal_re]
  have h2 : DifferentiableAt ℝ (fun r : ℝ => |r|) 0 := by
    rw [h1]
    have h3 : Differentiable ℝ fun r : ℝ => (Pi.single 0 r : Fin 3 → ℝ) :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 0).differentiable
    have h4 (i : Fin n) : Differentiable ℝ (c i) :=
      (contDiffOn_univ.1 (hc i)).differentiable (by simp)
    exact Complex.reCLM.differentiableAt.comp 0 (DifferentiableAt.fun_sum fun i _ =>
      (((h4 i).comp h3) 0).fun_const_smul _)
  exact not_differentiableAt_abs_zero h2

end Published3.NahmPole.ExpansionTermSanity

end
