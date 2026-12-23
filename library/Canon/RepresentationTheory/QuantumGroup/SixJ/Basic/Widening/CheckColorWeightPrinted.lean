import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic


noncomputable section

open Finset

namespace QuantumGroup.CheckColorWeightPrinted

theorem sub_inv_mul_balancedInt_natCast (q : ℂˣ) (n : ℕ) :
    ((q : ℂ) - (q : ℂ)⁻¹) * balancedInt q n = (q : ℂ) ^ n - (q : ℂ)⁻¹ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [balancedInt, CharP.cast_eq_zero, Int.sign_zero, Int.cast_zero, Int.natAbs_zero,
      range_zero, zero_sub, Int.reduceNeg, Units.val_zpow_eq_zpow_val, sum_empty, mul_zero,
      pow_zero, sub_self]
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hs : (n : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hn)
  simp only [balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul, mul_sum,
    Units.val_zpow_eq_zpow_val]
  have key : ∀ k ∈ range n, ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ ((n : ℤ) - 1 - 2 * k) =
      (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℕ)) - (q : ℂ) ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
    intro k _
    have h1 := zpow_add_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have h2 := zpow_sub_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have e1 : (n : ℤ) - 1 - 2 * k + 1 = n - 2 * k := by ring
    have e2 : (n : ℤ) - 1 - 2 * k - 1 = n - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    ring
  rw [sum_congr rfl key, sum_range_sub' (fun i : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * (i : ℤ)))]
  have e3 : (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) := by ring
  simp only [Nat.cast_zero, mul_zero, sub_zero, e3, zpow_neg, zpow_natCast, inv_pow]

theorem colorWeight_eq_printed (r : ℕ) (q : ℂˣ) (i : ℕ) (hr : 3 ≤ r)
    (hq : IsTuraevViroRoot r q) (_hi : i ∈ levelColors r) :
    colorWeight q i =
      (-1) ^ i * (((q : ℂ) ^ (i + 1) - (q : ℂ)⁻¹ ^ (i + 1)) / ((q : ℂ) - (q : ℂ)⁻¹)) := by
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hne : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    intro h
    have e : ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) = (q : ℂ) ^ 2 - 1 := by
      rw [sub_mul, inv_mul_cancel₀ hx, sq]
    have h2 : ((q ^ 2 : ℂˣ) : ℂ) = 1 := by
      rw [Units.val_pow_eq_pow_val]
      linear_combination (q : ℂ) * h - e
    have hu : q ^ 2 = 1 := Units.ext (by rw [h2, Units.val_one])
    have hord := hq.eq_orderOf
    rw [hu, orderOf_one] at hord
    omega
  have key := sub_inv_mul_balancedInt_natCast q (i + 1)
  push_cast at key
  rw [colorWeight, ← key, mul_div_cancel_left₀ _ hne]

end QuantumGroup.CheckColorWeightPrinted

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
