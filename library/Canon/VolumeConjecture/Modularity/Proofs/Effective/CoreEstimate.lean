/-
The real part of a nearly Gaussian integral over a ball from pointwise bounds.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoreBound
import Canon.VolumeConjecture.Modularity.Proofs.Effective.GaussianTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# An effective saddle estimate on a ball

Let the real part of `ψ` be below `-k N |w|²/2` plus a linear form and a constant on a ball, and,
between slabs of linear forms `p j`, let the even real part and the imaginary part of `ψ` be given
by polynomials of degree four with explicit coefficients.  Then the real part of the integral of
`exp ψ` over the ball is at least an explicit multiple of the Gaussian integral, for every `N` above
the level at which the coefficients are bounded.

## Main definitions

* `VolumeConjecture.ModularityAux.majorant`: an even bound of a square.
* `VolumeConjecture.ModularityAux.tailShare`: the share of the mass outside the ball and the slabs.

## Main results

* `VolumeConjecture.ModularityAux.le_re_setIntegral_ball`: the estimate.
-/

noncomputable section

open MeasureTheory Finset
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A bound of the share of a Gaussian of decay `M` outside the ball `|w|² ≤ R` and slabs of half
width `δ j` about linear forms of squared length at most `P j`, with free parameters `s` and
`m j`. -/
def tailShare (n : ℕ) (M R s : ℝ) (P δ : ι → ℝ) (m : ι → ℕ) : ℝ :=
  Real.exp (-((1 - s) * M / 2) * R) * Real.sqrt (1 / s) ^ n +
    ∑ j, gaussianMoment (2 * m j) * (P j / (M * δ j ^ 2)) ^ m j

/-- An even majorant of the square of a sum of a linear form, a cubic form, a constant, a quadratic
term and powers of the lengths of linear forms, with weights `θ`. -/
def majorant (N : ℝ) (l : Fin n → ℝ) (t : Fin n → Fin n → Fin n → ℝ) (p : ι → Fin n → ℂ)
    (g γ : ι → ℝ) (e₀ c θl θt θe θq : ℝ) (θg θγ : ι → ℝ) (w : Fin n → ℝ) : ℝ :=
  (θl + θt + θe + θq + ∑ j, θg j + ∑ j, θγ j) *
    ((∑ a, l a * w a) ^ 2 / θl + N ^ 2 * (∑ x, ∑ y, ∑ z, t x y z * w x * w y * w z) ^ 2 / θt +
      e₀ ^ 2 / θe + c ^ 2 * sqSum w ^ 2 / θq +
      ∑ j, (N * g j) ^ 2 * ‖∑ a, p j a * w a‖ ^ 8 / θg j +
      ∑ j, γ j ^ 2 * ‖∑ a, p j a * w a‖ ^ 2 / θγ j)

theorem setIntegral_exp_le_tailShare {M M₀ R s : ℝ} (hM₀ : 0 < M₀) (hM : M₀ ≤ M) (hR : 0 ≤ R)
    (hs : 0 < s) (hs1 : s ≤ 1) (lam : ι → Fin n → ℝ) {P δ : ι → ℝ} (hP : ∀ j, sqSum (lam j) ≤ P j)
    (hδ : ∀ j, 0 < δ j) (m : ι → ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hAR : ∀ y ∈ A, R ≤ sqSum y ∨ ∃ j, δ j ≤ |∑ a, lam j a * y a|) :
    ∫ y in A, Real.exp (-(M / 2) * sqSum y) ≤
      tailShare n M₀ R s P δ m * Real.sqrt (2 * π / M) ^ n := by
  have hM' : 0 < M := hM₀.trans_le hM
  refine (setIntegral_exp_le_of_exists_slab hM' hs hs1 univ lam (fun j _ => hδ j) m hA fun y hy =>
    (hAR y hy).imp_right fun ⟨j, hj⟩ => ⟨j, mem_univ j, hj⟩).trans ?_
  have e : Real.sqrt (2 * π / (s * M)) = Real.sqrt (1 / s) * Real.sqrt (2 * π / M) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, one_mul]
  rw [tailShare, add_mul, e, mul_pow, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by positivity)) (mul_le_mul_of_nonneg_right (sum_le_sum fun j _ => ?_) (by positivity))
  · refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hM (mul_nonneg (sub_nonneg.2 hs1) hR)
    linarith
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sqSum_nonneg _)
      (mul_nonneg hM'.le (sq_nonneg _))) ?_ _) (Nat.cast_nonneg _)
    exact div_le_div₀ ((sqSum_nonneg _).trans (hP j)) (hP j) (mul_pos hM₀ (pow_pos (hδ j) 2))
      (mul_le_mul_of_nonneg_right hM (sq_nonneg _))

theorem sq_linearForm_le (l w : Fin n → ℝ) : (∑ a, l a * w a) ^ 2 ≤ sqSum l * sqSum w :=
  sum_mul_sq_le_sq_mul_sq _ _ _

/-- The integral of the even majorant of the real part. -/
theorem le_integral_one_sub_majorant (hn : 0 < n) {N N₀ : ℝ} (hN₀ : 0 < N₀) (hN : N₀ ≤ N)
    {p : ι → Fin n → ℂ} {P g : ι → ℝ} (hP : ∀ j, ∑ a, ‖p j a‖ ^ 2 ≤ P j) (hg : ∀ j, 0 ≤ g j)
    {e₀ a b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun w : Fin n → ℝ => Real.exp (-(N / 2) * sqSum w) *
        (e₀ + (N * a + b) * sqSum w + N * ∑ j, g j * ‖∑ c, p j c * w c‖ ^ 4)) ∧
      (1 - (e₀ + a * n + b * n / N₀ + 3 * (∑ j, g j * P j ^ 2) / N₀)) *
          Real.sqrt (2 * π / N) ^ n ≤
        ∫ w : Fin n → ℝ, Real.exp (-(N / 2) * sqSum w) *
          (1 - (e₀ + (N * a + b) * sqSum w + N * ∑ j, g j * ‖∑ c, p j c * w c‖ ^ 4)) := by
  have hN' : 0 < N := hN₀.trans_le hN
  have h0 : Integrable fun w : Fin n → ℝ => Real.exp (-(N / 2) * sqSum w) := by
    simpa using integrable_monomial_mul_exp (n := n) hN' []
  have i1 := h0.const_mul e₀
  have i2 := (integrable_sqSum_pow_mul_exp hn hN' 1).const_mul (N * a + b)
  have i4 := fun j => (integrable_norm_complexForm_pow hN' (p j) 2).const_mul (N * g j)
  have i3 := integrable_finsetSum univ fun j _ => i4 j
  have eE : (fun w : Fin n → ℝ => Real.exp (-(N / 2) * sqSum w) *
      (e₀ + (N * a + b) * sqSum w + N * ∑ j, g j * ‖∑ c, p j c * w c‖ ^ 4)) = fun w =>
      e₀ * Real.exp (-(N / 2) * sqSum w) +
        (N * a + b) * (sqSum w ^ 1 * Real.exp (-(N / 2) * sqSum w)) +
        ∑ j, N * g j * (‖∑ c, p j c * w c‖ ^ (2 * 2) * Real.exp (-(N / 2) * sqSum w)) := by
    funext w
    simp only [mul_sum, mul_add, pow_one]
    exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun j _ => by ring)
  have hi : Integrable fun w : Fin n → ℝ => Real.exp (-(N / 2) * sqSum w) *
      (e₀ + (N * a + b) * sqSum w + N * ∑ j, g j * ‖∑ c, p j c * w c‖ ^ 4) := by
    rw [eE]; exact (i1.fun_add i2).fun_add i3
  refine ⟨hi, ?_⟩
  simp only [mul_sub, mul_one]
  rw [integral_sub h0 hi, eE, integral_add (i1.fun_add i2) i3, integral_add i1 i2,
    integral_finsetSum _ fun j _ => i4 j]
  simp only [integral_const_mul, integral_exp_neg_sqSum, integral_sqSum_pow_mul_exp hn hN' 1]
  set Z := Real.sqrt (2 * π / N) ^ n
  have hZ : 0 ≤ Z := pow_nonneg (Real.sqrt_nonneg _) n
  have h2 : (N * a + b) * (Z * (momentFactor n 1 / N ^ 1)) ≤ (a * n + b * n / N₀) * Z := by
    rw [show (N * a + b) * (Z * (momentFactor n 1 / N ^ 1)) = (a * n + b * n / N) * Z by
      simp [momentFactor]; field_simp]
    exact mul_le_mul_of_nonneg_right ((add_le_add_iff_left _).2
      (div_le_div_of_nonneg_left (by positivity) hN₀ hN)) hZ
  have h3 : ∑ j, N * g j * ∫ w : Fin n → ℝ, ‖∑ c, p j c * w c‖ ^ (2 * 2) *
      Real.exp (-(N / 2) * sqSum w) ≤ 3 * (∑ j, g j * P j ^ 2) / N₀ * Z := by
    rw [mul_sum, sum_div, sum_mul]
    refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
      (integral_norm_complexForm_pow_le hN' (p j) 2) (mul_nonneg hN'.le (hg j))).trans ?_
    have h0 : 0 ≤ ∑ a, ‖p j a‖ ^ 2 := sum_nonneg fun a _ => sq_nonneg _
    calc N * g j * (gaussianMoment (2 * 2) * (∑ a, ‖p j a‖ ^ 2) ^ 2 / N ^ 2 * Z)
        = 3 * (g j * (∑ a, ‖p j a‖ ^ 2) ^ 2) / N * Z := by
          simp [gaussianMoment]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div₀
          (mul_nonneg (by norm_num) (mul_nonneg (hg j) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ h0 (hP j) 2) (hg j)) (by norm_num)) hN₀ hN) hZ
  linarith

/-- The integral of the majorant of the square of the imaginary part. -/
theorem integral_majorant_le (hn : 0 < n) {N N₀ κ : ℝ} (hN₀ : 0 < N₀) (hN : N₀ ≤ N) (hκ : 0 < κ)
    {l' : Fin n → ℝ} {t : Fin n → Fin n → Fin n → ℝ} {p : ι → Fin n → ℂ} {P g γ : ι → ℝ}
    (hP : ∀ j, ∑ a, ‖p j a‖ ^ 2 ≤ P j) {e₀ a' b' θl θt θe θq : ℝ} {θg θγ : ι → ℝ}
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hθl : 0 < θl) (hl' : sqSum l' ≤ κ * N₀ * θl ^ 2)
    (hθt : 0 < θt)
    (ht : ∑ x, ∑ y, ∑ z, ∑ x', ∑ y', ∑ z',
      t x y z * t x' y' z' * gaussianWeight [x, y, z, x', y', z'] ≤ κ ^ 3 * N₀ * θt ^ 2)
    (hθe : 0 < θe) (he₀ : 0 ≤ e₀) (he₀' : e₀ ≤ θe)
    (hθq : 0 < θq) (hq : (n : ℝ) * (n + 2) * (a' + b' / N₀) ^ 2 ≤ (κ * θq) ^ 2)
    (hθg : ∀ j, 0 < θg j) (hg' : ∀ j, 105 * (g j * P j ^ 2) ^ 2 ≤ (κ ^ 2 * N₀ * θg j) ^ 2)
    (hθγ : ∀ j, 0 < θγ j) (hγ' : ∀ j, γ j ^ 2 * P j ≤ κ * N₀ * θγ j ^ 2) :
    Integrable (fun w : Fin n → ℝ => Real.exp (-(κ * N / 2) * sqSum w) *
        majorant N l' t p g γ e₀ (N * a' + b') θl θt θe θq θg θγ w) ∧
      ∫ w : Fin n → ℝ, Real.exp (-(κ * N / 2) * sqSum w) *
          majorant N l' t p g γ e₀ (N * a' + b') θl θt θe θq θg θγ w ≤
        (θl + θt + θe + θq + ∑ j, θg j + ∑ j, θγ j) ^ 2 * Real.sqrt (2 * π / (κ * N)) ^ n := by
  have hN' : 0 < N := hN₀.trans_le hN
  have hκN : 0 < κ * N := mul_pos hκ hN'
  have hN0 : κ * N₀ ≤ κ * N := mul_le_mul_of_nonneg_left hN hκ.le
  set W := θl + θt + θe + θq + ∑ j, θg j + ∑ j, θγ j
  set Z := Real.sqrt (2 * π / (κ * N)) ^ n
  have hW : 0 ≤ W := by
    have := sum_nonneg fun j (_ : j ∈ univ) => (hθg j).le
    have := sum_nonneg fun j (_ : j ∈ univ) => (hθγ j).le
    linarith
  have j1 := (integrable_linearForm_pow hκN l' 2).const_mul θl⁻¹
  have j2 := (integrable_cubic_sq hκN t).const_mul (N ^ 2 / θt)
  have j3 := (show Integrable fun w : Fin n → ℝ => Real.exp (-(κ * N / 2) * sqSum w) by
    simpa using integrable_monomial_mul_exp (n := n) hκN []).const_mul (e₀ ^ 2 / θe)
  have j4 := (integrable_sqSum_pow_mul_exp hn hκN 2).const_mul ((N * a' + b') ^ 2 / θq)
  have k5 := fun j => (integrable_norm_complexForm_pow hκN (p j) 4).const_mul
    ((N * g j) ^ 2 / θg j)
  have k6 := fun j => (integrable_norm_complexForm_pow hκN (p j) 1).const_mul (γ j ^ 2 / θγ j)
  have j5 := integrable_finsetSum univ fun j _ => k5 j
  have j6 := integrable_finsetSum univ fun j _ => k6 j
  have eΘ : (fun w : Fin n → ℝ => Real.exp (-(κ * N / 2) * sqSum w) *
      majorant N l' t p g γ e₀ (N * a' + b') θl θt θe θq θg θγ w) = fun w => W * (
      θl⁻¹ * ((∑ c, l' c * w c) ^ 2 * Real.exp (-(κ * N / 2) * sqSum w)) +
      N ^ 2 / θt * ((∑ x, ∑ y, ∑ z, t x y z * w x * w y * w z) ^ 2 *
        Real.exp (-(κ * N / 2) * sqSum w)) +
      e₀ ^ 2 / θe * Real.exp (-(κ * N / 2) * sqSum w) +
      (N * a' + b') ^ 2 / θq * (sqSum w ^ 2 * Real.exp (-(κ * N / 2) * sqSum w)) +
      ∑ j, (N * g j) ^ 2 / θg j *
        (‖∑ c, p j c * w c‖ ^ (2 * 4) * Real.exp (-(κ * N / 2) * sqSum w)) +
      ∑ j, γ j ^ 2 / θγ j *
        (‖∑ c, p j c * w c‖ ^ (2 * 1) * Real.exp (-(κ * N / 2) * sqSum w))) := by
    funext w
    have e1 : ∀ (E : ℝ) (c f : ι → ℝ) (k : ℕ), E * ∑ j, c j * ‖∑ a, p j a * w a‖ ^ k / f j =
        ∑ j, c j / f j * (‖∑ a, p j a * w a‖ ^ k * E) := fun E c f k => by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [majorant, ← e1]
    ring
  have hi : Integrable fun w : Fin n → ℝ => Real.exp (-(κ * N / 2) * sqSum w) *
      majorant N l' t p g γ e₀ (N * a' + b') θl θt θe θq θg θγ w := by
    rw [eΘ]; exact (((((j1.fun_add j2).fun_add j3).fun_add j4).fun_add j5).fun_add j6).const_mul W
  refine ⟨hi, ?_⟩
  rw [eΘ, integral_const_mul, sq W, mul_assoc W W]
  refine mul_le_mul_of_nonneg_left ?_ hW
  rw [integral_add ((((j1.fun_add j2).fun_add j3).fun_add j4).fun_add j5) j6,
    integral_add (((j1.fun_add j2).fun_add j3).fun_add j4) j5,
    integral_add ((j1.fun_add j2).fun_add j3) j4, integral_add (j1.fun_add j2) j3,
    integral_add j1 j2, integral_finsetSum _ fun j _ => k5 j, integral_finsetSum _ fun j _ => k6 j]
  simp only [integral_const_mul, W, add_mul, sum_mul]
  have hmono : ∀ {c X I Y θ : ℝ}, 0 < θ → 0 ≤ c → I ≤ X * Z → c * X ≤ Y * θ →
      c / θ * I ≤ Y * Z := fun {c X I Y θ} hθ hc hI h => by
    refine (mul_le_mul_of_nonneg_left hI (div_nonneg hc hθ.le)).trans ?_
    rw [← mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hθ).2 h) (pow_nonneg (Real.sqrt_nonneg _) n)
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
    (sum_le_sum fun j _ => ?_)) (sum_le_sum fun j _ => ?_)
  · rw [inv_eq_one_div]
    refine hmono hθl zero_le_one (integral_linearForm_pow hκN l' 1).le ?_
    simp only [gaussianMoment, pow_one, one_mul]
    rw [div_le_iff₀ hκN]
    calc ((1 * 1 : ℕ) : ℝ) * sqSum l' = sqSum l' := by simp
      _ ≤ κ * N₀ * θl ^ 2 := hl'
      _ ≤ κ * N * θl ^ 2 := mul_le_mul_of_nonneg_right hN0 (sq_nonneg _)
      _ = θl * θl * (κ * N) := by ring
  · refine hmono hθt (sq_nonneg N) (integral_cubic_sq hκN t).le ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg N)).trans ?_
    calc N ^ 2 * (κ ^ 3 * N₀ * θt ^ 2) ≤ N ^ 2 * (κ ^ 3 * N * θt ^ 2) := by gcongr
      _ = _ := by ring
  · refine hmono hθe (sq_nonneg e₀) (X := 1) ((integral_exp_neg_sqSum _).trans_le (one_mul _).ge) ?_
    rw [mul_one, sq]
    exact mul_le_mul he₀' he₀' he₀ hθe.le
  · refine hmono hθq (sq_nonneg _) (X := momentFactor n 2 / (κ * N) ^ 2)
      ((integral_sqSum_pow_mul_exp hn hκN 2).trans (mul_comm _ _)).le ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 : N * a' + b' ≤ N * (a' + b' / N₀) := by
      rw [mul_add, ← mul_div_assoc]
      refine (add_le_add_iff_left _).2 ?_
      rw [le_div_iff₀ hN₀, mul_comm]
      exact mul_le_mul_of_nonneg_right hN hb'
    calc (N * a' + b') ^ 2 * momentFactor n 2
        ≤ (N * (a' + b' / N₀)) ^ 2 * ((n : ℝ) * (n + 2)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) (le_of_eq ?_)
            (momentFactor_pos hn 2).le (sq_nonneg _)
          simp [momentFactor, prod_range_succ]
      _ = N ^ 2 * (n * (n + 2) * (a' + b' / N₀) ^ 2) := by ring
      _ ≤ N ^ 2 * (κ * θq) ^ 2 := mul_le_mul_of_nonneg_left hq (sq_nonneg N)
      _ = _ := by ring
  · refine hmono (hθg j) (sq_nonneg _) (integral_norm_complexForm_pow_le hκN (p j) 4) ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc (N * g j) ^ 2 * (gaussianMoment (2 * 4) * (∑ a, ‖p j a‖ ^ 2) ^ 4)
        ≤ (N * g j) ^ 2 * (105 * P j ^ 4) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (by simp [gaussianMoment])
            (pow_le_pow_left₀ (sum_nonneg fun a _ => sq_nonneg _) (hP j) 4)
            (by positivity) (by norm_num)) (sq_nonneg _)
      _ = N ^ 2 * (105 * (g j * P j ^ 2) ^ 2) := by ring
      _ ≤ N ^ 2 * (κ ^ 2 * N * θg j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((hg' j).trans ?_) (sq_nonneg N)
          have := hθg j; gcongr
      _ = _ := by ring
  · refine hmono (hθγ j) (sq_nonneg _) (integral_norm_complexForm_pow_le hκN (p j) 1) ?_
    simp only [gaussianMoment, pow_one]
    rw [← mul_div_assoc, div_le_iff₀ hκN]
    calc γ j ^ 2 * (((1 * 1 : ℕ) : ℝ) * ∑ a, ‖p j a‖ ^ 2)
        ≤ γ j ^ 2 * P j := by simpa using mul_le_mul_of_nonneg_left (hP j) (sq_nonneg (γ j))
      _ ≤ κ * N * θγ j ^ 2 := (hγ' j).trans (mul_le_mul_of_nonneg_right hN0 (sq_nonneg _))
      _ = θγ j * θγ j * (κ * N) := by ring

theorem sq_le_majorant {N : ℝ} {l' : Fin n → ℝ} {t : Fin n → Fin n → Fin n → ℝ}
    {p : ι → Fin n → ℂ} {g γ : ι → ℝ} {e₀ c θl θt θe θq : ℝ} {θg θγ : ι → ℝ} (hθl : 0 < θl)
    (hθt : 0 < θt) (hθe : 0 < θe) (hθq : 0 < θq) (hθg : ∀ j, 0 < θg j) (hθγ : ∀ j, 0 < θγ j)
    {w : Fin n → ℝ} {x : ℝ}
    (hx : |x| ≤ |∑ a, l' a * w a| + N * |∑ i, ∑ j, ∑ k, t i j k * w i * w j * w k| + e₀ +
      c * sqSum w + N * (∑ j, g j * ‖∑ a, p j a * w a‖ ^ 4) + ∑ j, γ j * ‖∑ a, p j a * w a‖) :
    x ^ 2 ≤ majorant N l' t p g γ e₀ c θl θt θe θq θg θγ w := by
  set F : Fin 4 ⊕ ι ⊕ ι → ℝ := Sum.elim ![|∑ a, l' a * w a|,
      N * |∑ i, ∑ j, ∑ k, t i j k * w i * w j * w k|, e₀, c * sqSum w]
    (Sum.elim (fun j => N * g j * ‖∑ a, p j a * w a‖ ^ 4) fun j => γ j * ‖∑ a, p j a * w a‖)
    with hF
  set T : Fin 4 ⊕ ι ⊕ ι → ℝ := Sum.elim ![θl, θt, θe, θq] (Sum.elim θg θγ) with hT
  have hTpos : ∀ i ∈ (univ : Finset (Fin 4 ⊕ ι ⊕ ι)), 0 < T i := fun i _ => by
    rcases i with i | j | j
    · fin_cases i <;> simpa [hT]
    · exact hθg j
    · exact hθγ j
  have hpos : 0 < θl + θt + θe + θq + (∑ j, θg j + ∑ j, θγ j) := by
    have := sum_nonneg fun j (_ : j ∈ univ) => (hθg j).le
    have := sum_nonneg fun j (_ : j ∈ univ) => (hθγ j).le
    linarith
  have hs := sq_sum_div_le_sum_sq_div univ F hTpos
  simp only [Fintype.sum_sum_type, Fin.sum_univ_four, hF, hT, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs
  rw [div_le_iff₀ hpos] at hs
  rw [← sq_abs x]
  refine (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans ?_
  have e : N * ∑ j, g j * ‖∑ a, p j a * w a‖ ^ 4 = ∑ j, N * g j * ‖∑ a, p j a * w a‖ ^ 4 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e, add_assoc (_ + c * sqSum w)]
  refine hs.trans_eq ?_
  simp only [majorant, mul_pow, sq_abs, ← pow_mul]
  ring

theorem majorant_nonneg {N : ℝ} {l' : Fin n → ℝ} {t : Fin n → Fin n → Fin n → ℝ}
    {p : ι → Fin n → ℂ} {g γ : ι → ℝ} {e₀ c θl θt θe θq : ℝ} {θg θγ : ι → ℝ} (hθl : 0 < θl)
    (hθt : 0 < θt) (hθe : 0 < θe) (hθq : 0 < θq) (hθg : ∀ j, 0 < θg j) (hθγ : ∀ j, 0 < θγ j)
    (w : Fin n → ℝ) : 0 ≤ majorant N l' t p g γ e₀ c θl θt θe θq θg θγ w := by
  have := sum_nonneg fun j (_ : j ∈ univ) => (hθg j).le
  have := sum_nonneg fun j (_ : j ∈ univ) => (hθγ j).le
  refine mul_nonneg (by linarith) (add_nonneg (add_nonneg (by positivity) ?_) ?_)
  · exact sum_nonneg fun j _ => div_nonneg (by positivity) (hθg j).le
  · exact sum_nonneg fun j _ => div_nonneg (by positivity) (hθγ j).le

/-- **The estimate on a ball.** -/
theorem le_re_setIntegral_ball (hn : 0 < n) {N N₀ : ℝ} (hN₀ : 0 < N₀) (hN : N₀ ≤ N) {R : ℝ}
    (hR : 0 ≤ R) {ψ : (Fin n → ℝ) → ℂ} (hψ : ContinuousOn ψ {w | sqSum w ≤ R}) {k κ u : ℝ}
    (hκ : 0 < κ) {l : Fin n → ℝ} (hk : κ + sqSum l / N₀ ≤ k)
    (hup : ∀ w, sqSum w ≤ R → (ψ w).re ≤ -(k * N / 2) * sqSum w + ∑ a, l a * w a + u)
    {p : ι → Fin n → ℂ} {δ P Pr : ι → ℝ} (hδ : ∀ j, 0 < δ j)
    (hP : ∀ j, ∑ a, ‖p j a‖ ^ 2 ≤ P j) (hPr : ∀ j, ∑ a, (p j a).re ^ 2 ≤ Pr j)
    {e₀ a b a' b' : ℝ} {g γ : ι → ℝ} (he₀ : 0 ≤ e₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ j, 0 ≤ g j)
    (heven : ∀ w, sqSum w ≤ R → (∀ j, |∑ c, (p j c).re * w c| ≤ δ j) →
      -(N * sqSum w) - 2 * (e₀ + (N * a + b) * sqSum w + N * ∑ j, g j * ‖∑ c, p j c * w c‖ ^ 4) ≤
        (ψ w).re + (ψ (-w)).re)
    {l' : Fin n → ℝ} {t : Fin n → Fin n → Fin n → ℝ}
    (hodd : ∀ w, sqSum w ≤ R → (∀ j, |∑ c, (p j c).re * w c| ≤ δ j) →
      |(ψ w).im| ≤ |∑ c, l' c * w c| + N * |∑ x, ∑ y, ∑ z, t x y z * w x * w y * w z| + e₀ +
        (N * a' + b') * sqSum w + N * (∑ j, g j * ‖∑ c, p j c * w c‖ ^ 4) +
        ∑ j, γ j * ‖∑ c, p j c * w c‖)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') {θl θt θe θq : ℝ} {θg θγ : ι → ℝ}
    (hθl : 0 < θl) (hl' : sqSum l' ≤ κ * N₀ * θl ^ 2)
    (hθt : 0 < θt)
    (ht : ∑ x, ∑ y, ∑ z, ∑ x', ∑ y', ∑ z',
      t x y z * t x' y' z' * gaussianWeight [x, y, z, x', y', z'] ≤ κ ^ 3 * N₀ * θt ^ 2)
    (hθe : 0 < θe) (he₀' : e₀ ≤ θe)
    (hθq : 0 < θq) (hq : (n : ℝ) * (n + 2) * (a' + b' / N₀) ^ 2 ≤ (κ * θq) ^ 2)
    (hθg : ∀ j, 0 < θg j) (hg' : ∀ j, 105 * (g j * P j ^ 2) ^ 2 ≤ (κ ^ 2 * N₀ * θg j) ^ 2)
    (hθγ : ∀ j, 0 < θγ j) (hγ' : ∀ j, γ j ^ 2 * P j ≤ κ * N₀ * θγ j ^ 2)
    {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hs' : 0 < s') (hs1' : s' ≤ 1) (m m' : ι → ℕ) :
    (1 - (e₀ + a * n + b * n / N₀ + 3 * (∑ j, g j * P j ^ 2) / N₀ +
          tailShare n N₀ R s Pr δ m +
          Real.exp u * Real.sqrt (1 / κ) ^ n *
            ((θl + θt + θe + θq + ∑ j, θg j + ∑ j, θγ j) ^ 2 / 2 +
              tailShare n (κ * N₀) R s' Pr δ m'))) * Real.sqrt (2 * π / N) ^ n ≤
      (∫ w in {w | sqSum w ≤ R}, Complex.exp (ψ w)).re := by
  have hN' : 0 < N := hN₀.trans_le hN
  have hκN : 0 < κ * N := mul_pos hκ hN'
  set G : Set (Fin n → ℝ) := {w | sqSum w ≤ R}
  set S : Set (Fin n → ℝ) := G ∩ {w | ∀ j, |∑ c, (p j c).re * w c| ≤ δ j}
  have hG : IsCompact G := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := Real.sqrt R)).subset fun w hw => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
    exact fun i => Real.abs_le_sqrt
      ((single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ i)).trans hw)
  have hS : MeasurableSet S := by
    refine hG.isClosed.measurableSet.inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hintE, hE1⟩ := le_integral_one_sub_majorant hn hN₀ hN hP hg (e₀ := e₀) (a := a) hb
  obtain ⟨hintΘ, hΘ1⟩ := integral_majorant_le hn hN₀ hN hκ hP ha' hb' hθl hl' hθt ht hθe he₀
    he₀' hθq hq hθg hg' hθγ hγ'
  set Θ := majorant N l' t p g γ e₀ (N * a' + b') θl θt θe θq θg θγ with hΘ
  have hE0 : ∀ w, 0 ≤ e₀ + (N * a + b) * sqSum w + N * ∑ j, g j * ‖∑ c, p j c * w c‖ ^ 4 :=
    fun w => by
      have := sqSum_nonneg w
      have := sum_nonneg fun j (_ : j ∈ univ) =>
        mul_nonneg (hg j) (pow_nonneg (norm_nonneg (∑ c, p j c * w c)) 4)
      positivity
  have hΘeven : ∀ w, Θ (-w) = Θ w := fun w => by
    simp [hΘ, majorant, sqSum_neg]
  have hmem : ∀ w ∈ S, sqSum w ≤ R ∧ ∀ j, |∑ c, (p j c).re * w c| ≤ δ j := fun w hw => hw
  have hGneg : ∀ w ∈ G, -w ∈ G := fun w hw => (sqSum_neg w).le.trans hw
  have hcore := le_re_setIntegral_exp (κ := κ) (u := u) hN' hG hS Set.inter_subset_left hGneg
    (fun w hw => ⟨hGneg w hw.1, fun j => by simpa using hw.2 j⟩) hψ hE0 hΘeven
    hintE hintΘ.integrableOn
    (fun w hw => by
      have h1 := hup w hw
      have h2 := hup (-w) (hGneg w hw)
      simp only [sqSum_neg, Pi.neg_apply, mul_neg, sum_neg_distrib] at h2
      set L := ∑ a, l a * w a
      set B := -(k * N / 2) * sqSum w
      have hL : L ^ 2 / 2 + B ≤ -(κ * N / 2) * sqSum w := by
        have h3 : sqSum l ≤ (k - κ) * N :=
          ((div_le_iff₀ hN₀).1 (le_sub_iff_add_le'.2 hk)).trans
            (mul_le_mul_of_nonneg_left hN (by linarith [div_nonneg (sqSum_nonneg l) hN₀.le]))
        have h4 : L ^ 2 ≤ (k - κ) * N * sqSum w := (sq_linearForm_le l w).trans
          (mul_le_mul_of_nonneg_right h3 (sqSum_nonneg w))
        simp only [B]
        linarith
      calc Real.exp (ψ w).re + Real.exp (ψ (-w)).re
          ≤ Real.exp (B + L + u) + Real.exp (B + -L + u) :=
            add_le_add (Real.exp_le_exp.2 h1) (Real.exp_le_exp.2 h2)
        _ = 2 * Real.exp u * (Real.exp B * Real.cosh L) := by
            rw [Real.cosh_eq, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
        _ ≤ 2 * Real.exp u * Real.exp (-(κ * N / 2) * sqSum w) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq L)
              (Real.exp_pos B).le).trans ?_
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith))
    (fun w hw => heven w (hmem w hw).1 (hmem w hw).2)
    (fun w hw => sq_le_majorant hθl hθt hθe hθq hθg hθγ (hodd w (hmem w hw).1 (hmem w hw).2))
  set Z := Real.sqrt (2 * π / N) ^ n with hZ
  have hZκ : Real.sqrt (2 * π / (κ * N)) ^ n = Real.sqrt (1 / κ) ^ n * Z := by
    rw [hZ, ← mul_pow, ← Real.sqrt_mul (by positivity), div_mul_div_comm, one_mul]
  have hΘ2 : ∫ w in S, Real.exp (-(κ * N / 2) * sqSum w) * Θ w / 2 ≤
      (θl + θt + θe + θq + ∑ j, θg j + ∑ j, θγ j) ^ 2 / 2 * (Real.sqrt (1 / κ) ^ n * Z) := by
    rw [integral_div, ← hZκ, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((setIntegral_le_integral hintΘ
      (Filter.Eventually.of_forall fun w => mul_nonneg (Real.exp_pos _).le ?_)).trans hΘ1)
      two_pos.le
    exact majorant_nonneg hθl hθt hθe hθq hθg hθγ w
  have hpr : ∀ j, sqSum (fun c => (p j c).re) ≤ Pr j := hPr
  have hT1 : ∫ w in Sᶜ, Real.exp (-(N / 2) * sqSum w) ≤ tailShare n N₀ R s Pr δ m * Z :=
    setIntegral_exp_le_tailShare hN₀ hN hR hs hs1 _ hpr hδ m hS.compl fun y hy => by
      by_contra! h
      exact hy ⟨h.1.le, fun j => (h.2 j).le⟩
  have hT2 : ∫ w in G \ S, Real.exp (-(κ * N / 2) * sqSum w) ≤
      tailShare n (κ * N₀) R s' Pr δ m' * (Real.sqrt (1 / κ) ^ n * Z) :=
    (setIntegral_exp_le_tailShare (mul_pos hκ hN₀) (mul_le_mul_of_nonneg_left hN hκ.le) hR hs' hs1' _
      hpr hδ m' (hG.isClosed.measurableSet.diff hS) fun y hy => by
      by_contra! h
      exact hy.2 ⟨hy.1, fun j => (h.2 j).le⟩).trans_eq (by rw [hZκ])
  refine le_trans (le_of_eq ?_) ((sub_le_sub (sub_le_sub (sub_le_sub hE1 hT1)
    (mul_le_mul_of_nonneg_left hΘ2 (Real.exp_pos u).le))
    (mul_le_mul_of_nonneg_left hT2 (Real.exp_pos u).le)).trans hcore)
  ring

end VolumeConjecture.ModularityAux

end
