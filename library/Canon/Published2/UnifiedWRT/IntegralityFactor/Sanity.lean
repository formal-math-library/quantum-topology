/-
Tests for the polynomials `(q^(k+1); q)_(k+1) / (1 - q)`.
-/
import Canon.HabiroRing.QPochhammer
import Canon.Published2.UnifiedWRT.IntegralityFactor
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the integrality factors

The division by `1 - q` leaves no remainder and determines the polynomial; the source's form with
the factors `q^i - 1`; the closed product and the values for small `k`; the quotients of the
polynomials `(q)_n`; divisibility of each factor by the ones before it; and the zeros at the roots
of unity, by which the expansion becomes a finite sum there.
-/

namespace Published2.UnifiedWRT.IntegralityFactorSanity

open Polynomial

/-- Property. The division is exact: `1 - q` times the factor is the product
`(1 - q^(k+1)) ⋯ (1 - q^(2k+1))`. -/
theorem one_sub_mul (k : ℕ) :
    (1 - X) * integralityFactor k = Ring.qPochhammer (X ^ (k + 1)) X (k + 1) := by
  have h := mul_divByMonic_eq_iff_isRoot.2
    (show IsRoot (Ring.qPochhammer (X ^ (k + 1)) X (k + 1) : ℤ[X]) 1 by
      rw [IsRoot, Ring.qPochhammer, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 k.succ_pos) (by simp))
  rw [integralityFactor, ← neg_mul_comm, neg_sub, ← C_1, h]

/-- Property. The factor is the only polynomial with this property. -/
theorem eq_integralityFactor_iff (k : ℕ) (p : ℤ[X]) :
    p = integralityFactor k ↔ (1 - X) * p = Ring.qPochhammer (X ^ (k + 1)) X (k + 1) := by
  rw [← one_sub_mul]
  exact (mul_right_inj' (sub_ne_zero.2 (by simpa using (X_ne_C (1 : ℤ)).symm))).symm

/-- Link with the source's form. With the factors `{i}_q = q^i - 1` for `i = k + 1, …, 2k + 1`, the
quotient of their product by `{1}_q` is `(-1)^k` times the factor. -/
theorem sub_one_mul (k : ℕ) :
    (X - 1) * ((-1) ^ k * integralityFactor k) =
      ∏ i ∈ Finset.range (k + 1), (X ^ (k + 1 + i) - 1) := by
  have h : ∏ i ∈ Finset.range (k + 1), ((X : ℤ[X]) ^ (k + 1 + i) - 1) =
      (-1) ^ (k + 1) * Ring.qPochhammer (X ^ (k + 1)) X (k + 1) := by
    rw [Ring.qPochhammer, ← Finset.card_range (k + 1), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [h, ← one_sub_mul]
  ring

/-- Value. The factor is `1` for `k = 0`. -/
theorem integralityFactor_zero : integralityFactor 0 = 1 := by
  refine ((eq_integralityFactor_iff 0 1).2 ?_).symm
  simp [Ring.qPochhammer]

/-- Property. Each factor is `(1 + q^(k+1)) (1 - q^(2k+3))` times the one before it. -/
theorem integralityFactor_succ (k : ℕ) :
    integralityFactor (k + 1) =
      (1 + X ^ (k + 1)) * (1 - X ^ (2 * k + 3)) * integralityFactor k := by
  refine ((eq_integralityFactor_iff (k + 1) _).2 ?_).symm
  have h : ∀ n m : ℕ, Ring.qPochhammer ((X : ℤ[X]) ^ n) X m =
      ∏ i ∈ Finset.range m, (1 - X ^ (n + i)) := fun n m =>
    Finset.prod_congr rfl fun i _ => by rw [pow_add]
  rw [mul_left_comm, one_sub_mul, h, h, Finset.prod_range_succ', Finset.prod_range_succ,
    Finset.prod_range_succ]
  simp only [add_zero, show ∀ i, k + 1 + 1 + i = k + 1 + (i + 1) by omega]
  ring

/-- Value. As a product without denominators the factor is
`∏ (1 + q^j) (1 - q^(2j+1))` over `j = 1, …, k`. -/
theorem integralityFactor_eq_prod (k : ℕ) :
    integralityFactor k = ∏ j ∈ Finset.range k, ((1 + X ^ (j + 1)) * (1 - X ^ (2 * j + 3))) := by
  induction k with
  | zero => exact integralityFactor_zero
  | succ k ih => rw [integralityFactor_succ, ih, Finset.prod_range_succ, mul_comm]

/-- Value. For `k = 1` the factor is `(1 - q²) (1 - q³) / (1 - q) = 1 + q - q³ - q⁴`. -/
theorem integralityFactor_one : integralityFactor 1 = 1 + X - X ^ 3 - X ^ 4 := by
  rw [integralityFactor_eq_prod]
  simp
  ring

/-- Property. Each factor divides the later ones.  With `integralityFactor_one` this is the source's
remark that the terms of positive index are divisible by `(q² - 1) (q³ - 1) / (q - 1)`. -/
theorem integralityFactor_dvd {k m : ℕ} (h : k ≤ m) : integralityFactor k ∣ integralityFactor m :=
  Nat.le_induction dvd_rfl (fun n _ ih => ih.trans ⟨_, (integralityFactor_succ n).trans
    (mul_comm _ _)⟩) m h

/-- Link. In terms of the polynomials `(q)_n` the factor is `(q)_(2k+1) / ((q)_k (1 - q))`. -/
theorem qPochhammer_mul (k : ℕ) :
    HabiroRingB.qPochhammer k * ((1 - X) * integralityFactor k) =
      HabiroRingB.qPochhammer (2 * k + 1) := by
  rw [one_sub_mul, show 2 * k + 1 = k + (k + 1) by omega, HabiroRingB.qPochhammer,
    HabiroRingB.qPochhammer, Finset.prod_range_add, Ring.qPochhammer]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by ring)

/-- Property. At a root of unity of order `n` the factors with `k ≥ n` vanish, so that the expansion
of the invariant is a finite sum there. -/
theorem aeval_eq_zero {A : Type*} [CommRing A] [IsDomain A] {ζ : A} {k : ℕ} (hζ : 0 < orderOf ζ)
    (hk : orderOf ζ ≤ k) : aeval ζ (integralityFactor k) = 0 := by
  rcases eq_or_ne ζ 1 with rfl | h1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hζ.trans_le hk)
    simp [integralityFactor_succ]
  · have h := congrArg (aeval ζ) (one_sub_mul k)
    rw [Ring.qPochhammer, map_prod, Finset.prod_eq_zero
      (i := orderOf ζ - 1 - k % orderOf ζ) (Finset.mem_range.2 (by omega)), map_mul] at h
    · refine (mul_eq_zero.1 h).resolve_left ?_
      simpa [sub_eq_zero] using h1.symm
    · have h2 : k + 1 + (orderOf ζ - 1 - k % orderOf ζ) = orderOf ζ * (k / orderOf ζ + 1) := by
        have := Nat.mod_lt k hζ
        have := Nat.div_add_mod k (orderOf ζ)
        rw [mul_add]
        omega
      simp [← pow_add, h2, pow_mul, pow_orderOf_eq_one]

/-- Value. At the root of unity `i` of order `4` the factor with `k = 1` is `2 i`. -/
theorem aeval_I : aeval Complex.I (integralityFactor 1) = 2 * Complex.I := by
  rw [integralityFactor_one]
  simp [pow_succ]
  ring

end Published2.UnifiedWRT.IntegralityFactorSanity
