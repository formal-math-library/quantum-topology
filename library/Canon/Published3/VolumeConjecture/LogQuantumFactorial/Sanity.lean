import Canon.Algebra.BigOperators.QPochhammer
import Canon.Published3.QuantumGroup.SineFactorial
import Canon.Published3.VolumeConjecture.LogQuantumFactorial
import Canon.QuantumGroup.CurlyFactorial
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Tests for the logarithm of a quantum factorial

Its exponential is the absolute value of the quantum factorial in the three forms of the library,
and at `e^{πi/n}` the factorial of `n - 1` has the absolute value `n`.
-/

namespace Published3.LogQuantumFactorialSanity

open Complex

/-- The exponential is the product of the numbers `|2 sin (j t)|` if none of them vanishes. -/
theorem exp_eq_prod {t : ℝ} {k : ℕ} (h : ∀ j ∈ Finset.Icc 1 k, Real.sin (j * t) ≠ 0) :
    Real.exp (logQuantumFactorial t k) = ∏ j ∈ Finset.Icc 1 k, |2 * Real.sin (j * t)| := by
  rw [logQuantumFactorial, Real.exp_sum]
  exact Finset.prod_congr rfl fun j hj =>
    Real.exp_log (abs_pos.2 (mul_ne_zero two_ne_zero (h j hj)))

/-- **The exponential is the absolute value of `{k}! = {1} {2} ⋯ {k}`.** -/
theorem exp_eq_norm {t : ℝ} {k : ℕ} (h : ∀ j ∈ Finset.Icc 1 k, Real.sin (j * t) ≠ 0) :
    Real.exp (logQuantumFactorial t k) =
      ‖∏ j ∈ Finset.Icc 1 k, (exp (j * t * I) - exp (-(j * t * I)))‖ := by
  rw [exp_eq_prod h, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : exp (j * t * I) - exp (-(j * t * I)) = ((2 * Real.sin (j * t) : ℝ) : ℂ) * I := by
    have := two_sin ((j * t : ℝ) : ℂ)
    push_cast at this ⊢
    rw [this, ← neg_mul]
    linear_combination (exp (j * t * I) - exp (-(j * t) * I)) * I_sq
  rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

/-- A sine of a multiple of `2π / r` vanishes only at the multiples of an odd number `r`. -/
theorem sin_ne_zero {r j : ℕ} (hr : Odd r) (hj : 0 < j) (hjr : j < r) :
    Real.sin (j * (2 * Real.pi / r)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
  have hr0 : (r : ℝ) ≠ 0 := by
    have := hr.pos
    positivity
  have h1 : (m * r : ℝ) = 2 * j := by
    field_simp at hm
    linear_combination hm
  have h2 : (r : ℤ) ∣ 2 * j := ⟨m, by rw [mul_comm (r : ℤ)]; exact_mod_cast h1.symm⟩
  have h3 : r ∣ 2 * j := by exact_mod_cast h2
  exact absurd (Nat.le_of_dvd hj (hr.coprime_two_right.dvd_of_dvd_mul_left h3)) (not_le.2 hjr)

/-- At `e^{2πi/r}`, for odd `r`, it is the library's factorial `{k}!` of the Turaev–Viro
invariants. -/
theorem exp_eq_norm_curlyFactorial {r k : ℕ} (hr : Odd r) (hk : k < r) :
    Real.exp (logQuantumFactorial (2 * Real.pi / r) k) = ‖QuantumGroup.curlyFactorial r k‖ := by
  rw [exp_eq_norm fun j hj => sin_ne_zero hr (Finset.mem_Icc.1 hj).1
    ((Finset.mem_Icc.1 hj).2.trans_lt hk), QuantumGroup.curlyFactorial]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [← exp_nat_mul, exp_neg]
  push_cast
  rw [show (j * (2 * Real.pi / r) * I : ℂ) = j * (2 * Real.pi * I / r) by ring]

/-- At the same root of unity it is the product of the sines `2 sin (2πj / r)`. -/
theorem exp_eq_abs_sineFactorial {r k : ℕ} (hr : Odd r) (hk : k < r) :
    Real.exp (logQuantumFactorial (2 * Real.pi / r) k) = |sineFactorial r k| := by
  rw [exp_eq_prod fun j hj => sin_ne_zero hr (Finset.mem_Icc.1 hj).1
    ((Finset.mem_Icc.1 hj).2.trans_lt hk), sineFactorial, Finset.abs_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_div_assoc', mul_comm (j : ℝ)]

/-- At `ω = e^{2πi/n}` it is Kashaev's product `(ω)_k = (1 - ω) (1 - ω ^ 2) ⋯ (1 - ω ^ k)`. -/
theorem exp_eq_norm_qPochhammerSelf {n k : ℕ} (hk : k < n) :
    Real.exp (logQuantumFactorial (Real.pi / n) k) =
      ‖qPochhammerSelf (exp (2 * Real.pi * I / n)) k‖ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hsin : ∀ j ∈ Finset.Icc 1 k, Real.sin (j * (Real.pi / n)) ≠ 0 := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have h3 : (0 : ℝ) < j := by exact_mod_cast h1
    have h4 : (j : ℝ) < n := by exact_mod_cast h2.trans_lt hk
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [mul_div_assoc', div_lt_iff₀ hn, mul_comm]
    exact mul_lt_mul_of_pos_left h4 Real.pi_pos
  rw [exp_eq_prod hsin, qPochhammerSelf, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := norm_exp_I_mul_ofReal_sub_one (2 * (j * (Real.pi / n)))
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.norm_eq_abs] at h
  rw [← h, norm_sub_rev, ← exp_nat_mul]
  push_cast
  ring_nf

/-- At `e^{πi/n}` the factorial of `n - 1` has the absolute value `n`. -/
theorem logQuantumFactorial_pred (n : ℕ) :
    logQuantumFactorial (Real.pi / (n + 1 : ℕ)) n = Real.log (n + 1 : ℕ) := by
  have h := (isPrimitiveRoot_exp (n + 1) n.succ_ne_zero).prod_one_sub_pow_eq_order
  have h' : qPochhammerSelf (exp (2 * Real.pi * I / (n + 1 : ℕ))) n = (n + 1 : ℕ) := by
    rw [qPochhammerSelf, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp only [add_tsub_cancel_right, add_comm 1]
    exact_mod_cast h
  rw [← Real.log_exp (logQuantumFactorial _ _), exp_eq_norm_qPochhammerSelf n.lt_succ_self, h',
    norm_natCast]

/-- A factor that vanishes is left out. -/
theorem logQuantumFactorial_self (n : ℕ) :
    logQuantumFactorial (Real.pi / (n + 1 : ℕ)) (n + 1) = Real.log (n + 1 : ℕ) := by
  have h : ((n + 1 : ℕ) : ℝ) * (Real.pi / (n + 1 : ℕ)) = Real.pi :=
    mul_div_cancel₀ _ (by exact_mod_cast n.succ_ne_zero)
  rw [← logQuantumFactorial_pred, logQuantumFactorial, Finset.sum_Icc_succ_top (by omega), h,
    Real.sin_pi, mul_zero, abs_zero, Real.log_zero, add_zero, logQuantumFactorial]

end Published3.LogQuantumFactorialSanity
