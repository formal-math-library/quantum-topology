import Canon.Other.Proofs.Lemmas.NumberTheory.QuadraticExpSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.TQFT.NonSemisimple.ClosedValue

/-!
# The normalising constants of the non-semisimple theory

For `r` not divisible by `4` the closed formula for `δ` gives `λ Δ₊` and `δ⁻¹ = λ Δ₋`: the
stabilisation sum is a quadratic exponential sum, whose phase is known.

## Main results

* `Canon.cgpLambda_mul_deltaPlus`
* `Canon.cgpDelta_mul_cgpLambda_mul_deltaMinus`
-/

noncomputable section

open Finset
open scoped Real

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The stabilisation sum with its phase. -/
theorem stabilisationSum_one :
    stabilisationSum r 1 = qPow r (-(1 / 2)) *
      ((Real.sqrt ((r : ℝ) / 2) : ℂ) * Complex.exp (π * Complex.I / 4) *
        (1 - (-Complex.I) ^ r)) := by
  have h1 : stabilisationSum r 1 = ∑ n ∈ range r, stabilisationTerm r 1 n :=
    sum_congr rfl fun i _ => by rw [stabilisationTerm]; push_cast; rfl
  rw [← sum_quadWave_two (NeZero.pos r), Finset.mul_sum, h1,
    ← sum_range_periodic_shift (periodic_stabilisationTerm 1) 1]
  refine sum_congr rfl fun k _ => ?_
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  rw [stabilisationTerm, qPow, qPow, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- For `r` not divisible by `4` the constant `δ` is `λ Δ₊`. -/
theorem cgpLambda_mul_deltaPlus (hr : ¬ 4 ∣ r) : cgpLambda r * deltaPlus r = cgpDelta r := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hr1 : 1 ≤ r := NeZero.pos r
  have hq : qPow r (-((r - 1 : ℂ) ^ 2)) * qPow r (-(1 / 2)) =
      (-1) ^ r * qPow r (-(3 / 2)) := by
    rw [qPow, qPow, qPow, ← Complex.exp_add, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul,
      ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(1 : ℤ) - r, ?_⟩
    push_cast
    field_simp
    ring
  have hsign : (-1 : ℂ) ^ (r - 1) * (-1) ^ r = -1 := by
    rw [← pow_add, show r - 1 + r = 2 * (r - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  -- the square roots and the phase
  have hphase : (Real.sqrt (halfOrder r) : ℂ) * (Real.sqrt ((r : ℝ) / 2) : ℂ) *
      (Complex.exp (π * Complex.I / 4) * (1 - (-Complex.I) ^ r)) =
        -(r : ℂ) * Complex.exp (-(Complex.I * ((r % 4 : ℕ) + 1) * π / 4)) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    have hI : (-Complex.I) ^ r = (-Complex.I) ^ (r % 4) :=
      pow_eq_pow_mod r (by rw [neg_pow, Complex.I_pow_four]; norm_num)
    rw [hI]
    have he : ∀ s : ℕ, Complex.exp (-(Complex.I * ((s : ℂ) + 1) * π / 4)) =
        Complex.exp (π * Complex.I / 4) * Complex.exp (-(π / 2) * Complex.I) ^ (1 + s / 2) *
          Complex.exp (-(π / 4) * Complex.I) ^ (s % 2) := fun s => by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hs : (s : ℂ) = 2 * ((s / 2 : ℕ) : ℂ) + ((s % 2 : ℕ) : ℂ) := by
        exact_mod_cast (Nat.div_add_mod s 2).symm
      rw [hs]
      push_cast
      ring
    rw [he, show Complex.exp (-(π / 2) * Complex.I) = -Complex.I from neg_div (2 : ℂ) (π : ℂ) ▸
      Complex.exp_neg_pi_div_two_mul_I]
    rcases Nat.even_or_odd r with hev | hodd
    · have h4 : r % 4 = 2 := by obtain ⟨k, hk⟩ := hev; omega
      have h2 : ((halfOrder r : ℕ) : ℝ) = (r : ℝ) / 2 := by
        obtain ⟨k, hk⟩ := hev
        rw [halfOrder, if_pos ⟨k, hk⟩, show r / 2 = k by omega, hk]
        push_cast
        ring
      rw [h2, Real.sqrt_mul_self (by positivity), h4]
      norm_num
      ring
    · have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [halfOrder, if_neg (Nat.not_even_iff_odd.2 hodd), ← mul_div_assoc,
        Real.sqrt_div (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg r)]
      have hm : Complex.exp (-(π / 4) * Complex.I) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
        rw [show (-(π / 4) : ℂ) = ((-(π / 4) : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff hs2]
        push_cast
        linear_combination (1 - Complex.I) / 2 * h2
      rw [hm]
      have h4 : r % 4 = 1 ∨ r % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
      rcases h4 with h4 | h4
      · rw [h4]
        norm_num
        field_simp
        linear_combination Complex.I_sq
      · rw [h4]
        norm_num [pow_succ]
        field_simp
  rw [deltaPlus_eq, stabilisationValue, stabilisationSum_one, cgpDelta, cgpLambda]
  push_cast
  rw [one_mul]
  calc (Real.sqrt (halfOrder r) : ℂ) / (r : ℂ) ^ 2 *
        ((-1) ^ (r - 1) * r * qPow r (-((r - 1 : ℂ) ^ 2)) * (qPow r (-(1 / 2)) *
          ((Real.sqrt ((r : ℝ) / 2) : ℂ) * Complex.exp (π * Complex.I / 4) *
            (1 - (-Complex.I) ^ r))))
      = (-1) ^ (r - 1) * (qPow r (-((r - 1 : ℂ) ^ 2)) * qPow r (-(1 / 2))) / r *
          ((Real.sqrt (halfOrder r) : ℂ) * (Real.sqrt ((r : ℝ) / 2) : ℂ) *
            (Complex.exp (π * Complex.I / 4) * (1 - (-Complex.I) ^ r))) := by
        field_simp
    _ = _ := by
        rw [hq, hphase, ← mul_assoc ((-1 : ℂ) ^ (r - 1)), hsign]
        field_simp

/-- For `r` not divisible by `4` the product of `δ` and `λ Δ₋` is `1`. -/
theorem cgpDelta_mul_cgpLambda_mul_deltaMinus (hr : ¬ 4 ∣ r) :
    cgpDelta r * (cgpLambda r * deltaMinus r) = 1 := by
  have h := halfOrder_mul_delta (r := r) hr
  have hs : (Real.sqrt (halfOrder r) : ℂ) ^ 2 = (halfOrder r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  rw [← cgpLambda_mul_deltaPlus hr, cgpLambda]
  field_simp
  rw [hs]
  linear_combination h

end Canon

end
