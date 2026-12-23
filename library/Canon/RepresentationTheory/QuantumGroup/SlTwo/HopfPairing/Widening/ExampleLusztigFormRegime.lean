import Canon.RepresentationTheory.QuantumGroup.SlTwo.HopfPairing
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace LusztigFormRegime

open QuantumSl2.DrinfeldJimbo

/-- At the source's field `ℚ(t)` with `q = t²` (so `q^{1/2} = t` and `q² = t⁴`), every balanced
factorial `[n]_{q²}!` is nonzero, and the divided power of any `x` in any `ℚ(t)`-algebra is the
printed quotient: `[n]_{q²}! · x⁽ⁿ⁾ = xⁿ`. Fails for the fallback value `x⁽ⁿ⁾ = 0` at `x = 1` in
a nontrivial `B`. Here `x⁽ⁿ⁾` is `dividedPower q x n` and `[n]_{q²}!` is
`balancedFactorial (q ^ 2) n`.
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem dividedPower_printed_at_source (n : ℕ) {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B]
    (x : B) :
    balancedFactorial ((Units.mk0 (RatFunc.X ^ 2 : RatFunc ℚ)
        (pow_ne_zero 2 RatFunc.X_ne_zero)) ^ 2) n ≠ 0 ∧
      balancedFactorial ((Units.mk0 (RatFunc.X ^ 2 : RatFunc ℚ)
          (pow_ne_zero 2 RatFunc.X_ne_zero)) ^ 2) n •
        dividedPower (Units.mk0 (RatFunc.X ^ 2 : RatFunc ℚ) (pow_ne_zero 2 RatFunc.X_ne_zero))
          x n = x ^ n := by
  set v : (RatFunc ℚ)ˣ := (Units.mk0 (RatFunc.X ^ 2 : RatFunc ℚ)
    (pow_ne_zero 2 RatFunc.X_ne_zero)) ^ 2 with hv
  have hstep (m : ℤ) : ((v : RatFunc ℚ) - ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
      ((v ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((v ^ (m + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((v ^ (m - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [sub_mul, ← Units.val_mul, ← Units.val_mul, zpow_add_one, zpow_sub_one, mul_comm v,
      mul_comm v⁻¹]
  have hsum (m : ℕ) : ((v : RatFunc ℚ) - ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
      ∑ j ∈ Finset.range m, ((v ^ ((m : ℤ) - 1 - 2 * j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((v ^ (-(m : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [Finset.mul_sum]
    have h1 : ∀ j ∈ Finset.range m,
        ((v : RatFunc ℚ) - ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
          ((v ^ ((m : ℤ) - 1 - 2 * j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((v ^ ((m : ℤ) - 2 * (j : ℕ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((v ^ ((m : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      intro j _
      rw [hstep]
      congr 3
      · ring
      · push_cast
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub']
    congr 3
    ring
  have hpow (m : ℕ) (hm : 0 < m) : v ^ (2 * m) ≠ 1 := by
    intro h
    have h8 : (RatFunc.X : RatFunc ℚ) ^ (8 * m) = 1 := by
      have := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h
      simp only [hv, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
      rw [← this]
      ring
    have h8' : (Polynomial.X : Polynomial ℚ) ^ (8 * m) = 1 := by
      apply RatFunc.algebraMap_injective ℚ
      simpa [RatFunc.algebraMap_X] using h8
    have h2 := congrArg (Polynomial.eval (2 : ℚ)) h8'
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h2
    have h3 : (1 : ℚ) < 2 ^ (8 * m) := one_lt_pow₀ (by norm_num) (by omega)
    rw [h2] at h3
    exact lt_irrefl _ h3
  have hne : balancedFactorial v n ≠ 0 := by
    rw [balancedFactorial, Finset.prod_ne_zero_iff]
    intro j _ h0
    have hnat : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    have hs : ((j + 1 : ℕ) : ℤ).sign = 1 := Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero j)
    rw [← hnat, balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul] at h0
    have hb := hsum (j + 1)
    rw [h0, mul_zero, eq_comm, sub_eq_zero] at hb
    have hu : v ^ ((j + 1 : ℕ) : ℤ) = v ^ (-((j + 1 : ℕ) : ℤ)) := Units.ext hb
    apply hpow (j + 1) (Nat.succ_pos j)
    rw [two_mul, pow_add, ← zpow_natCast]
    nth_rewrite 1 [hu]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  refine ⟨hne, ?_⟩
  rw [dividedPower, smul_smul, mul_inv_cancel₀ hne, one_smul]

end LusztigFormRegime
