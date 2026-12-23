/-
Tests for the anyon models SU(2)_k.
-/
import Canon.Lemmas.Links2.AnyonModel.Semion
import Canon.Published2.AnyonModel.Fibonacci
import Canon.Published2.AnyonModel.SU2
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the anyon models `SU(2)_k`

* Values: the quantum dimensions `1` of the vacuum, `√2` at `k = 2` and the golden ratio at `k = 3`;
  all symbols at `k = 1`, where the particle `1` is a semion; at `k = 3` the particles of integral
  spin have the R-symbols of the Fibonacci anyons.
* Properties of the F-symbols: the pentagon equation, orthogonality and the Frobenius–Schur
  indicators.
* Properties of the R-symbols: a full exchange has the phase `θ_c / (θ_a θ_b)`, and the value is `0`
  where the fusion rules forbid a vertex.
-/

namespace Published2.AnyonModel.SU2Sanity

open Complex

variable (k : ℕ)

/-- Property. The fusion rules in terms of the bounds of the source. -/
theorem fusion_iff (a b c : Fin (k + 1)) : su2N k a b c ↔
    |(a : ℤ) - b| ≤ c ∧ (c : ℤ) ≤ min (a + b : ℤ) (2 * k - a - b) ∧ (a + b - c : ℤ) % 2 = 0 := by
  simp only [su2N, TuraevViro.Admissible, Nat.even_iff, abs_le, le_min_iff]
  omega

/-- Value. The vacuum has the quantum dimension `1`. -/
theorem dim_zero : su2Dim k 0 = 1 :=
  su2Dim_zero

/-- Value. At `k = 2` the particle of spin `1/2` has the quantum dimension `√2`. -/
theorem dim_two_one : su2Dim 2 1 = √2 := by
  rw [su2Dim, (by norm_num; ring : ((1 : Fin 3) + 1) * Real.pi / ((2 : ℕ) + 2) = Real.pi / 2),
    (by norm_num : Real.pi / ((2 : ℕ) + 2) = Real.pi / 4), Real.sin_pi_div_two,
    Real.sin_pi_div_four, one_div_div, Real.div_sqrt]

/-- Value. At `k = 3` the particle of spin `1` has the golden ratio as quantum dimension. -/
theorem dim_three_two : su2Dim 3 2 = Real.goldenRatio := by
  have h : Real.sin (Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by norm_num))).ne'
  rw [su2Dim, (by norm_num : Real.pi / ((3 : ℕ) + 2) = Real.pi / 5), div_eq_iff h,
    ← Real.sin_pi_sub, (by norm_num; ring :
      Real.pi - ((2 : Fin 4) + 1) * Real.pi / ((3 : ℕ) + 2) = 2 * (Real.pi / 5)), Real.sin_two_mul,
    Real.cos_pi_div_five, Real.goldenRatio]
  ring

/-- Property. The F-symbols satisfy the pentagon equation. -/
theorem pentagon : Anyon.Pentagon (su2N k) (su2F k) :=
  su2F_pentagon k

/-- Property. The F-symbols form orthogonal matrices. -/
theorem orthogonal (a b c u e e' : Fin (k + 1)) :
    ∑ f, su2F k a b c u e f * su2F k a b c u e' f =
      if e = e' ∧ su2N k a b e ∧ su2N k e c u then 1 else 0 :=
  sum_su2F_mul_su2F a b c u e e'

/-- Value. The F-symbol of four particles of spin `a / 2` with the vacuum in both channels is the
Frobenius–Schur indicator over the quantum dimension. -/
theorem self (a : Fin (k + 1)) : su2F k a a a a 0 0 = (-1) ^ (a : ℕ) / su2Dim k a :=
  su2F_self a

/-- Values. At `k = 1` the F-symbols are `1`, except for `-1` for four semions. -/
theorem semionF (a b c u e f : Fin 2) : su2F 1 a b c u e f =
    if su2N 1 a b e ∧ su2N 1 e c u ∧ su2N 1 b c f ∧ su2N 1 a f u then
      if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1
    else 0 :=
  su2F_one a b c u e f

/-- Values. At `k = 1` the exchange of two semions has the phase `i`. -/
theorem semionR (a b c : Fin 2) :
    su2R 1 a b c = if su2N 1 a b c then if a = 1 ∧ b = 1 then I else 1 else 0 :=
  su2R_one a b c

/-- Values. At `k = 3` the particles of spin `0` and `1` have the R-symbols of the Fibonacci
anyons. -/
theorem fibonacci (a b c : Bool) :
    su2R 3 (if a then 2 else 0) (if b then 2 else 0) (if c then 2 else 0) = fibonacciR a b c := by
  have h₁ : exp (Real.pi * I / (3 + 2) * (-16 / 4)) = exp (-(4 * Real.pi * I) / 5) := by
    congr 1
    ring
  have h₂ : -exp (Real.pi * I / (3 + 2) * (-8 / 4)) = exp (3 * Real.pi * I / 5) := by
    rw [← exp_add_pi_mul_I]
    congr 1
    ring
  cases a <;> cases b <;> cases c <;> simp [su2R, su2N, fibonacciR, TuraevViro.Admissible,
    YangLee.StringNet.vertexAllowed, Nat.even_iff, h₁, h₂]

/-- Property. The full exchange of `a` and `b` with total charge `c` has the phase
`θ_c / (θ_a θ_b)`, where `θ_a = e^{2πi j(j + 1)/(k + 2)}` is the topological spin of the particle of
spin `j = a / 2`. -/
theorem monodromy (a b c : Fin (k + 1)) (h : su2N k a b c) :
    su2R k a b c * su2R k b a c =
      exp (2 * Real.pi * I * (c / 2 * (c / 2 + 1)) / (k + 2)) /
        (exp (2 * Real.pi * I * (a / 2 * (a / 2 + 1)) / (k + 2)) *
          exp (2 * Real.pi * I * (b / 2 * (b / 2 + 1)) / (k + 2))) := by
  rw [su2R_symm a b c, su2R, if_pos h, mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_mul, ← exp_add, ← exp_add, ← exp_sub]
  congr 1
  push_cast
  ring

end Published2.AnyonModel.SU2Sanity
