import Canon.Lemmas.Links3.KashaevInvariant.SixOne
import Canon.Published3.KashaevInvariant.SixOne

/-!
# Tests for Kashaev's invariant of the knot `6₁`

The values of the levels `1`, `2` and `3`, the double sum to which the triple sum reduces, and a
comparison with the figure-eight knot.
-/

namespace Published3.KashaevInvariant.SixOneSanity

open Finset ComplexConjugate

/-- The second root of unity is `-1`. -/
theorem root_two : Complex.expPrimitiveRoot 2 = -1 := by
  rw [Complex.expPrimitiveRoot, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- **Value.** At the level `1` there is one term. -/
theorem sixOne_one : sixOne 1 = 1 := by
  simp [sixOne, qPochhammerSelf_zero]

/-- **Value.** At the level `2` the value is `9`, the value at `-1` of the Alexander polynomial of
the knot `6₁` up to sign. -/
theorem sixOne_two : sixOne 2 = 9 := by
  simp only [sixOne, root_two, sum_range_succ, sum_range_zero]
  norm_num [qPochhammerSelf_zero, qPochhammerSelf_succ, Complex.conj_ofNat]

/-- **Value.** At the level `3` the value is `25 - 6 √3 i`, here written as `19 - 12 ω`. -/
theorem sixOne_three : sixOne 3 = 19 - 12 * Complex.expPrimitiveRoot 3 := by
  have hq := isPrimitiveRoot_expPrimitiveRoot (by norm_num : 3 ≠ 0)
  have h3 : Complex.expPrimitiveRoot 3 ^ 3 = 1 := hq.pow_eq_one
  have h1 : Complex.expPrimitiveRoot 3 ≠ 1 := hq.ne_one (by norm_num)
  have h2 : Complex.expPrimitiveRoot 3 ^ 2 ≠ 1 :=
    hq.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  rw [sixOne_eq_sum]
  simp only [sum_range_succ, sum_range_zero, ← Complex.mul_conj',
    conj_qPochhammerSelf (hq.norm'_eq_one (by norm_num)), qPochhammerSelf_succ]
  set q := Complex.expPrimitiveRoot 3
  have h : 1 + q + q ^ 2 = 0 := by
    have : (q - 1) * (1 + q + q ^ 2) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  have hinv : q⁻¹ = q ^ 2 := by
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by linear_combination h3)
  have a1 : 1 - q ≠ 0 := sub_ne_zero.2 h1.symm
  have a2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.2 h2.symm
  norm_num [hinv, qPochhammerSelf_zero]
  field_simp
  linear_combination (-16 + 26 * q - 11 * q ^ 2 - 13 * q ^ 3 + 20 * q ^ 4 - 6 * q ^ 5 - 9 * q ^ 6 +
    12 * q ^ 7 - 4 * q ^ 8 - 5 * q ^ 9 + 6 * q ^ 10 - q ^ 11 - 2 * q ^ 12 + q ^ 13) * h

/-- **Property.** The triple sum reduces to a double sum: its complex conjugate, the value for the
mirror image, is the sum over `k ≤ n < N` of `|(ω)_n|² ω ^ (-k (n + 1))` times the Gaussian binomial
coefficient of `n` and `k`, the form of the sum for twist knots. -/
theorem conj_sixOne_eq (N : ℕ) :
    conj (sixOne N) = ∑ n ∈ range N, ∑ k ∈ range (n + 1),
      ‖qPochhammerSelf (Complex.expPrimitiveRoot N) n‖ ^ 2 *
        (qPochhammerSelf (Complex.expPrimitiveRoot N) n /
          (qPochhammerSelf (Complex.expPrimitiveRoot N) k *
            qPochhammerSelf (Complex.expPrimitiveRoot N) (n - k))) *
        (Complex.expPrimitiveRoot N ^ (k * (n + 1)))⁻¹ :=
  conj_sixOne N

/-- **Non-example.** The sum for the figure-eight knot has another value at the level `2`. -/
theorem sixOne_ne_figureEight :
    sixOne 2 ≠ ∑ k ∈ range 2, (‖qPochhammerSelf (Complex.expPrimitiveRoot 2) k‖ ^ 2 : ℂ) := by
  rw [sixOne_two, root_two]
  norm_num [sum_range_succ, qPochhammerSelf_zero, qPochhammerSelf_succ]

end Published3.KashaevInvariant.SixOneSanity
