import Canon.RepresentationTheory.QuantumGroup.SlTwo.HopfPairing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace QNumberIdentity

/-- For every commutative ring `k`, unit `q` of `k` and natural number `m`, the product of
`balancedInt (q ^ 2) m` with `q² - q⁻²` is `q^{2m} - q^{-2m}`, where `q⁻¹` is the inverse of the
unit `q`. See also `QuantumSl2.DrinfeldJimbo.dividedPower`.
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem balancedInt_sq_mul_sub {k : Type*} [CommRing k] (q : kˣ) (m : ℕ) :
    balancedInt (q ^ 2) (m : ℤ) * ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) =
      (q : k) ^ (2 * m) - ((q⁻¹ : kˣ) : k) ^ (2 * m) := by
  have hb (v : kˣ) (n : ℕ) : balancedInt v (n : ℤ) =
      ∑ j ∈ Finset.range n, ((v ^ ((n : ℤ) - 1 - 2 * (j : ℤ)) : kˣ) : k) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [balancedInt]
    · rw [balancedInt, Int.sign_natCast_of_ne_zero hn.ne', Int.natAbs_natCast, Int.cast_one,
        one_mul]
  have key (v : kˣ) (n : ℕ) : balancedInt v (n : ℤ) * ((v : k) - ((v⁻¹ : kˣ) : k)) =
      (v : k) ^ n - ((v⁻¹ : kˣ) : k) ^ n := by
    induction n with
    | zero => simp [balancedInt]
    | succ n ih =>
      have h0 : ((v ^ (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ)) : kˣ) : k) = (v : k) ^ n := by
        have e : ((n + 1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = (n : ℤ) := by
          push_cast
          ring
        rw [e, zpow_natCast, Units.val_pow_eq_pow_val]
      have h1 : ∀ j ∈ Finset.range n,
          ((v ^ (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((j + 1 : ℕ) : ℤ)) : kˣ) : k) =
            ((v⁻¹ : kˣ) : k) * ((v ^ ((n : ℤ) - 1 - 2 * (j : ℤ)) : kˣ) : k) := by
        intro j _
        rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
        congr 2
        push_cast
        ring
      have hs : balancedInt v ((n + 1 : ℕ) : ℤ) =
          (v : k) ^ n + ((v⁻¹ : kˣ) : k) * balancedInt v (n : ℤ) := by
        rw [hb, hb, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_congr rfl h1, h0]
        exact add_comm _ _
      rw [hs]
      linear_combination ((v⁻¹ : kˣ) : k) * ih
  have h := key (q ^ 2) m
  rw [Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul,
    ← pow_mul] at h
  exact h

end QNumberIdentity
