/-
Products of consecutive values of `2 sin (2πj/r)` for an odd level `r`.
-/
import Canon.Lemmas.GaussSum.Product
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The products of initial sines

For odd `r` no factor `2 sin (2πj/r)`, `0 < j < r`, vanishes and their product is `± r`, so a
product over an interval of indices is `± r` over two initial products.

## Main results

* `WRT.FigureEightAsymptotics.sineProduct_ne_zero`: the initial products do not vanish.
* `WRT.FigureEightAsymptotics.sineProduct_mul_sineProduct_mul_prod`: the products over intervals.
-/

noncomputable section

open Finset Complex
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- One more factor. -/
theorem sineProduct_succ (r m : ℕ) :
    sineProduct r (m + 1) = sineProduct r m * (2 * Real.sin (2 * π * ((m : ℝ) + 1) / r)) :=
  prod_range_succ _ _

/-- For odd `r` no factor below `r` vanishes. -/
theorem sin_ne_zero_of_odd {r j : ℕ} (hr : Odd r) (h0 : 0 < j) (hj : j < r) :
    Real.sin (2 * π * j / r) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  rw [eq_div_iff hr0.ne'] at hn
  have h2 : ((2 * j : ℕ) : ℝ) = ((n * r : ℤ) : ℝ) := by
    push_cast
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have h3 : ((2 * j : ℕ) : ℤ) = n * r := by exact_mod_cast h2
  have hd : r ∣ 2 * j := Int.natCast_dvd_natCast.1 ⟨n, by rw [h3, mul_comm]⟩
  exact Nat.not_dvd_of_pos_of_lt h0 hj
    ((Nat.coprime_two_right.2 hr).dvd_of_dvd_mul_left hd)

/-- The initial products do not vanish. -/
theorem sineProduct_ne_zero {r m : ℕ} (hr : Odd r) (hm : m < r) : sineProduct r m ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj => mul_ne_zero two_ne_zero (by
    have := sin_ne_zero_of_odd hr j.succ_pos (by have := mem_range.1 hj; omega : j + 1 < r)
    push_cast at this
    exact this)

/-- The product of initial sines, indexed from `1`. -/
theorem sineProduct_eq_prod_Ico (r a : ℕ) :
    sineProduct r a = ∏ i ∈ Ico 1 (a + 1), 2 * Real.sin (2 * π * i / r) := by
  rw [prod_Ico_eq_prod_range, sineProduct, Nat.add_sub_cancel]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring_nf

/-- The last `a` sines are the first `a` sines with the opposite sign. -/
theorem prod_Ico_sub_eq {r a : ℕ} (ha : a < r) :
    ∏ i ∈ Ico (r - a) r, 2 * Real.sin (2 * π * i / r) = (-1) ^ a * sineProduct r a := by
  rw [prod_Ico_eq_prod_range, Nat.sub_sub_self ha.le, ← prod_range_reflect, sineProduct,
    show ((-1 : ℝ)) ^ a = ∏ _x ∈ range a, (-1 : ℝ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show r - a + (a - 1 - j) = r - (j + 1) by omega, Nat.cast_sub (by omega), mul_sub, sub_div,
    mul_div_cancel_right₀ _ hr, Real.sin_two_pi_sub]
  push_cast
  ring

/-- The product of all sines of an odd level is plus or minus the level. -/
theorem sineProduct_two_mul (m : ℕ) :
    sineProduct (2 * m + 1) (2 * m) = (-1) ^ m * (2 * m + 1) := by
  have h : sineProduct (2 * m + 1) (2 * m) = (-1) ^ m * sineProduct (2 * m + 1) m ^ 2 := by
    rw [sineProduct_eq_prod_Ico, ← prod_Ico_consecutive _ (show 1 ≤ m + 1 by omega)
      (show m + 1 ≤ 2 * m + 1 by omega), ← sineProduct_eq_prod_Ico]
    rw [show Ico (m + 1) (2 * m + 1) = Ico (2 * m + 1 - m) (2 * m + 1) by congr 1; omega,
      prod_Ico_sub_eq (show m < 2 * m + 1 by omega)]
    ring
  have hζ : IsPrimitiveRoot (cexp (2 * π * I * ((2 : ℕ) / (2 * m + 1 : ℕ)))) (2 * m + 1) :=
    Complex.isPrimitiveRoot_exp_of_coprime 2 (2 * m + 1) (Nat.succ_ne_zero _)
      (Nat.coprime_two_left.2 ⟨m, rfl⟩)
  have hnorm : |sineProduct (2 * m + 1) (2 * m)| = (2 * m + 1 : ℕ) := by
    have h1 := congrArg norm hζ.prod_one_sub_pow_eq_order
    rw [norm_prod] at h1
    rw [sineProduct, Finset.abs_prod]
    refine Eq.trans (prod_congr rfl fun j _ => ?_) (h1.trans (by norm_cast))
    have hr : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [← Complex.exp_nat_mul, show ((j + 1 : ℕ) : ℂ) * (2 * π * I * ((2 : ℕ) / (2 * m + 1 : ℕ))) =
        2 * ((2 * π * ((j : ℝ) + 1) / (2 * m + 1 : ℕ) : ℝ) : ℂ) * I by push_cast; field_simp,
      GaussBinomial.one_sub_exp_two_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    simp [abs_mul]
  rw [h, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (sq_nonneg _)] at hnorm
  rw [h, hnorm]
  push_cast
  ring

/-- A product of consecutive sines of an odd level, by two products of initial sines. -/
theorem sineProduct_mul_sineProduct_mul_prod {m a b : ℕ} (h : a + b + 1 ≤ 2 * m + 1) :
    sineProduct (2 * m + 1) a * sineProduct (2 * m + 1) b *
      ∏ i ∈ Ico (b + 1) (2 * m + 1 - a), 2 * Real.sin (2 * π * i / (2 * m + 1 : ℕ)) =
      (-1) ^ a * (-1) ^ m * (2 * m + 1) := by
  have e := sineProduct_two_mul m
  rw [sineProduct_eq_prod_Ico, ← prod_Ico_consecutive _ (show 1 ≤ b + 1 by omega)
      (show b + 1 ≤ 2 * m + 1 by omega), ← sineProduct_eq_prod_Ico,
    ← prod_Ico_consecutive _ (show b + 1 ≤ 2 * m + 1 - a by omega) (Nat.sub_le _ _),
    prod_Ico_sub_eq (show a < 2 * m + 1 by omega)] at e
  rcases neg_one_pow_eq_or ℝ a with ha | ha <;> rw [ha] at e ⊢
  · linear_combination e
  · linear_combination -e

/-- The products up to `n` and up to `r - 1 - n` multiply to `± r`. -/
theorem sineProduct_mul_sineProduct_sub {m n : ℕ} (hn : n ≤ 2 * m) :
    sineProduct (2 * m + 1) n * sineProduct (2 * m + 1) (2 * m - n) =
      (-1) ^ (m + n) * (2 * m + 1) := by
  have h := sineProduct_mul_sineProduct_mul_prod (m := m) (a := n) (b := 2 * m - n) (by omega)
  rw [Ico_eq_empty (by omega), prod_empty, mul_one] at h
  rw [h, pow_add]
  ring

end WRT.FigureEightAsymptotics

end
