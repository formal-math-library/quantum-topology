import Canon.Lemmas.StateIntegral.CutPlaneForm
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Published.StateIntegral.EvaluationExponent

/-!
# The exponent of the quantum dilogarithm at rational points: first properties

The exponential of the exponent is the product of powers in the evaluation, written with the two
cyclic dilogarithms, and it is the quantum dilogarithm. The exponent is symmetric in `M` and `N`, it
has the closed form known for `M = N = 1`, and it satisfies the functional equation.
-/

namespace Published.StateIntegral

open Complex _root_.StateIntegral

variable {M N : ℕ} {z : ℂ}

/-- The exponential of the exponent is the right-hand side of the evaluation: a power of
`exp (Li₂ (exp z))` and a power of `1 - exp z`, divided by two cyclic dilogarithms. -/
theorem exp_evaluationExponent (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hz : 1 - exp z ∈ slitPlane) :
    exp (evaluationExponent M N z) =
      exp (I / (2 * Real.pi * M * N) * dilog (exp z)) *
          (1 - exp z) ^ (1 + I * z / (2 * Real.pi * M * N)) /
        (cyclicDilog N (exp (z / N)) (rootOfUnity M N) *
          cyclicDilog M (exp (z / M)) (rootOfUnity N M)) := by
  have key : ∀ {K L : ℕ}, 0 < K → K.Coprime L → cyclicDilog K (exp (z / K)) (rootOfUnity L K) =
      exp (∑ k ∈ Finset.Ico 1 K, (k / K : ℂ) * log (1 - rootOfUnity L K ^ k * exp (z / K))) := by
    intro K L hK hKL
    rw [cyclicDilog, exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h := slitPlane_ne_zero (one_sub_exp_div_mul_pow_mem_slitPlane hK hKL hz k)
    rw [mul_comm (exp _)] at h
    rw [cpow_def_of_ne_zero h, mul_comm]
  rw [key hN hMN.symm, key hM hMN, cpow_def_of_ne_zero (slitPlane_ne_zero hz), evaluationExponent,
    exp_sub, exp_sub, exp_add, div_div, mul_comm (log _)]

/-- The exponent is symmetric in `M` and `N`, as the quantum dilogarithm is in `b` and `b⁻¹`. -/
theorem evaluationExponent_comm (M N : ℕ) (z : ℂ) :
    evaluationExponent M N z = evaluationExponent N M z := by
  simp only [evaluationExponent]
  rw [sub_right_comm, mul_right_comm (2 * Real.pi : ℂ)]

/-- For `M = N = 1`, in the coordinate `x` of the quantum dilogarithm itself, the exponent is
`i (Li₂ (exp (2πx)) + 2πx log (1 - exp (2πx))) / (2π)`. -/
theorem evaluationExponent_one_one (x : ℂ) :
    evaluationExponent 1 1 (2 * Real.pi * (x + I)) =
      I / (2 * Real.pi) * (dilog (exp (2 * Real.pi * x)) +
        2 * Real.pi * x * log (1 - exp (2 * Real.pi * x))) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h : exp (2 * Real.pi * (x + I)) = exp (2 * Real.pi * x) := by
    rw [mul_add, exp_add, exp_two_pi_mul_I, mul_one]
  simp only [evaluationExponent, h, Finset.Ico_self, Finset.sum_empty, sub_zero, Nat.cast_one,
    mul_one]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- The functional equation `Φ_b(x) = (1 - exp (z / N)) Φ_b(x + ib)` of the quantum dilogarithm at
`x = z / (2πs) - i (b + b⁻¹) / 2`, for the exponents. -/
theorem evaluationExponent_add (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hz : 1 - exp z ∈ slitPlane) :
    evaluationExponent M N (z + 2 * Real.pi * I * M) =
      evaluationExponent M N z - log (1 - exp (z / N)) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : exp (z + 2 * Real.pi * I * M) = exp z := by
    rw [exp_add, mul_comm _ (M : ℂ), exp_nat_mul_two_pi_mul_I, mul_one]
  have h2 : exp ((z + 2 * Real.pi * I * M) / M) = exp (z / M) := by
    rw [add_div, mul_div_cancel_right₀ _ hM', exp_add, exp_two_pi_mul_I, mul_one]
  have h3 : exp ((z + 2 * Real.pi * I * M) / N) = exp (z / N) * rootOfUnity M N := by
    rw [add_div, exp_add, rootOfUnity]
  have hlog := sum_log_one_sub_exp_mul_pow hN hMN.symm hz
  have hone : rootOfUnity M N ^ N = 1 := (isPrimitiveRoot_rootOfUnity hN hMN).pow_eq_one
  have h4 : ∑ k ∈ Finset.Ico 1 N, (k / N : ℂ) *
        log (1 - rootOfUnity M N ^ k * (exp (z / N) * rootOfUnity M N)) =
      ∑ k ∈ Finset.Ico 1 N, (k / N : ℂ) * log (1 - rootOfUnity M N ^ k * exp (z / N)) +
        log (1 - exp (z / N)) - log (1 - exp z) / N := by
    set f : ℕ → ℂ := fun k => log (1 - exp (z / N) * rootOfUnity M N ^ k)
    have e1 : ∀ k, log (1 - rootOfUnity M N ^ k * (exp (z / N) * rootOfUnity M N)) = f (k + 1) :=
      fun k => by simp only [f]; congr 2; ring
    have e2 : ∀ k, log (1 - rootOfUnity M N ^ k * exp (z / N)) = f k := fun k => by
      simp only [f, mul_comm]
    have e3 : log (1 - exp (z / N)) = f N := by simp only [f, hone, mul_one]
    have e4 : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ico 1 n, (k : ℂ) * f (k + 1) =
        ∑ k ∈ Finset.Ico 1 n, (k : ℂ) * f k + n * f n - ∑ k ∈ Finset.Icc 1 n, f k := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn, ih,
          Finset.sum_Icc_succ_top (by omega)]
        push_cast
        ring
    simp only [e1, e2, e3, ← hlog, div_mul_eq_mul_div, ← Finset.sum_div, e4 N hN]
    field_simp
  have h5 : I * (z + 2 * Real.pi * I * M) / (2 * Real.pi * M * N) =
      I * z / (2 * Real.pi * M * N) - 1 / N := by
    field_simp
    linear_combination 2 * (Real.pi : ℂ) * M * I_sq
  simp only [evaluationExponent, h1, h2, h3, h4, h5]
  ring

/-- **The quantum dilogarithm at `b ^ 2 = M / N`** is the exponential of the exponent: here for
`Re z < 0` and where the point `z / (2πs) - i (b + b⁻¹) / 2` lies in the strip on which `Φ_b` is
given by its integral. -/
theorem faddeevPhi_eq_exp_evaluationExponent (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hre : z.re < 0) (h0 : 0 < z.im) (h1 : z.im < 2 * Real.pi * (M + N)) :
    let b : ℝ := √((M : ℝ) / N)
    faddeevPhi b (z / (2 * Real.pi * √((M : ℝ) * N)) - I * (b + b⁻¹) / 2) =
      exp (evaluationExponent M N z) := by
  intro b
  set x : ℂ := Real.pi * I * (M + N) - z with hx
  have hxre : 0 < x.re := by
    simp [hx, hre]
  have hxim : |x.im| < Real.pi * (M + N) := by
    have : x.im = Real.pi * (M + N) - z.im := by simp [hx]
    rw [this, abs_lt]
    constructor <;> linarith
  have hroot : ∀ {K L : ℕ}, 0 < K → Real.pi * I * (K + L) - z = x →
      rootVar K L x = exp (z / K) := fun {K L} hK hKL => by
    have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
    rw [rootVar, ← hKL, neg_mul, ← exp_add, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add]
    congr 1
    field_simp
    ring
  have hdual : dualVar M N x = exp z := by
    rw [← rootVar_pow N hM, hroot hM rfl, ← exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hM.ne')]
  have key : phiQuadratic M N x - closedExponent M N x = evaluationExponent M N z := by
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [phiQuadratic, closedExponent, evaluationExponent, hdual, hroot hM rfl,
      hroot hN (by rw [add_comm (N : ℂ)]), mul_comm (log (1 - _ ^ _ * _))]
    have e : I * z / (2 * Real.pi * M * N) = -((M : ℂ) + N) / (2 * M * N) -
        I * x / (2 * Real.pi * M * N) := by
      rw [hx]
      field_simp
      linear_combination (Real.pi : ℂ) * (M + N) * I_sq
    rw [e]
    ring
  have hneg : z / (2 * Real.pi * √((M : ℝ) * N)) - I * (b + b⁻¹) / 2 = -ratPoint M N x := by
    have hs : ((√((M : ℝ) * N) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratS_pos hM hN).ne'
    have e1 : b = M / √((M : ℝ) * N) := ratB_eq_div hM hN
    have e2 : b⁻¹ = N / √((M : ℝ) * N) := ratB_inv_eq_div hM hN
    rw [e2, e1, ratPoint, ratS, hx]
    simp only [ofReal_div, ofReal_natCast]
    field_simp
    ring
  have h2 := faddeevPhi_mul_neg (ratB_pos hM hN) (abs_ratPoint_im_lt hM hN hxim)
  rw [faddeevPhi_eq_exp_closedExponent hM hN hMN hxre hxim, ← exp_add,
    phiQuadratic_eq hM hN] at h2
  rw [← key, exp_sub, eq_div_iff (exp_ne_zero _), mul_comm, hneg]
  exact h2

end Published.StateIntegral
