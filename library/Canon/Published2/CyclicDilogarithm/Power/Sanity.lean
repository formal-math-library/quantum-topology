/-
Tests for the powers of the cyclic dilogarithms.
-/
import Canon.Published2.CyclicDilogarithm.Power
import Canon.StateIntegral.Dilogarithm
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Tests for the powers of the cyclic dilogarithms

The first values; over the complex numbers the products are the `n`-th powers of the cyclic
dilogarithms; the functional equation that characterises the first one at a root of unity; the
second one at the inverse root in terms of the root, and the product of the two.
-/

namespace Published2.CyclicDilogarithmSanity

open CyclicDilogarithm Finset

section Ring

variable {R : Type*} [CommRing R]

/-- Value. For `n = 2` the power is `1 - q x`. -/
theorem power_two (x q : R) : power 2 x q = 1 - q * x := by
  simp [power]

/-- Value. For `n = 3` the power is `(1 - q x) (1 - q² x)²`. -/
theorem power_three (x q : R) : power 3 x q = (1 - q * x) * (1 - q ^ 2 * x) ^ 2 := by
  simp [power, Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ]

/-- Value. For `n = 2` the power of the variant is `(1 - q x) (1 - q² x)²`. -/
theorem powerFull_two (x q : R) : powerFull 2 x q = (1 - q * x) * (1 - q ^ 2 * x) ^ 2 := by
  simp [powerFull, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
    Finset.prod_range_succ, mul_comm x]

/-- Value. Over the integers, at `x = 1` and `q = 2`, the product is `(1 - 2) (1 - 4)² = -9` for
`n = 3`. -/
theorem power_int : power 3 (1 : ℤ) 2 = -9 := by
  rw [power_three]
  norm_num

/-- Value. Over the integers, at `x = 1` and `q = 3`, the product for the variant is
`(1 - 3) (1 - 9)² = -128` for `n = 2`. -/
theorem powerFull_int : powerFull 2 (1 : ℤ) 3 = -128 := by
  rw [powerFull_two]
  norm_num

/-- Property. The constant term is `1`. -/
theorem power_zero (n : ℕ) (q : R) : power n 0 q = 1 := by
  simp [power]

/-- Property. The variant has one factor more. -/
theorem powerFull_eq {n : ℕ} (hn : n ≠ 0) (x q : R) :
    powerFull n x q = (1 - x * q ^ n) ^ n * power n x q := by
  rw [powerFull, power, ← Finset.Ico_insert_right (Nat.one_le_iff_ne_zero.2 hn),
    Finset.prod_insert Finset.right_notMem_Ico]
  exact congrArg _ (Finset.prod_congr rfl fun k _ => by rw [mul_comm x])

/-- The first product, with the trivial factor of index `0` added. -/
theorem power_eq_prod_range (n : ℕ) (x q : R) :
    power n x q = ∏ k ∈ range n, (1 - q ^ k * x) ^ k := by
  cases n with
  | zero => simp [power]
  | succ m => rw [Finset.prod_range_eq_mul_Ico _ m.succ_pos, pow_zero, one_mul, power]

end Ring

/-- Link. Over the complex numbers the first product is the `n`-th power of the cyclic
dilogarithm. -/
theorem cyclicDilog_pow {n : ℕ} (hn : n ≠ 0) (x q : ℂ) :
    Complex.cyclicDilog n x q ^ n = power n x q := by
  rw [Complex.cyclicDilog, power, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Complex.cpow_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Complex.cpow_natCast]

/-- Link. Over the complex numbers the second product is the `n`-th power of the variant of the
cyclic dilogarithm. -/
theorem cyclicDilogFull_pow {n : ℕ} (hn : n ≠ 0) (x q : ℂ) :
    Complex.cyclicDilogFull n x q ^ n = powerFull n x q := by
  rw [Complex.cyclicDilogFull, powerFull, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Complex.cpow_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Complex.cpow_natCast]

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {ζ : R}

/-- The polynomial `1 - xⁿ` is the product of the `1 - ζᵏ x`. -/
theorem prod_one_sub_pow_mul (h : IsPrimitiveRoot ζ n) (hn : 0 < n) (x : R) :
    ∏ k ∈ range n, (1 - ζ ^ k * x) = 1 - x ^ n := by
  have h1 := h.pow_sub_pow_eq_prod_sub_mul 1 x hn
  rw [one_pow] at h1
  rw [h1]
  refine Finset.prod_nbij (fun k => ζ ^ k) (fun k _ => ?_) (fun i hi j hj hij => ?_)
    (fun z hz => ?_) fun _ _ => rfl
  · rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  · exact h.pow_inj (by simpa using hi) (by simpa using hj) hij
  · have := NeZero.of_pos hn
    obtain ⟨i, hi, rfl⟩ := h.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hn _).1 hz)
    exact ⟨i, by simpa using hi, rfl⟩

/-- Property. At a primitive root of unity the first product satisfies the functional equation that
characterises it among the polynomials with constant term `1`. -/
theorem power_root_mul (h : IsPrimitiveRoot ζ n) (hn : 0 < n) (x : R) :
    power n (ζ * x) ζ * (1 - x ^ n) = (1 - x) ^ n * power n x ζ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : 1 - ζ ^ (m + 1) * x = 1 - x := by rw [h.pow_eq_one, one_mul]
  have h1 : ∏ k ∈ range (m + 1), (1 - ζ ^ k * x) = ∏ k ∈ range (m + 1), (1 - ζ ^ (k + 1) * x) := by
    rw [Finset.prod_range_succ', Finset.prod_range_succ _ m, h0, pow_zero, one_mul]
  have h2 : ∀ k ∈ range (m + 1), (1 - ζ ^ k * (ζ * x)) ^ k * (1 - ζ ^ (k + 1) * x) =
      (1 - ζ ^ (k + 1) * x) ^ (k + 1) := fun k _ => by
    rw [← mul_assoc, ← pow_succ, ← pow_succ]
  rw [← prod_one_sub_pow_mul h hn, h1, power_eq_prod_range, power_eq_prod_range,
    ← Finset.prod_mul_distrib, Finset.prod_congr rfl h2, ← h0, mul_comm,
    ← Finset.prod_range_succ (fun k => (1 - ζ ^ k * x) ^ k),
    Finset.prod_range_succ' (fun k => (1 - ζ ^ k * x) ^ k), pow_zero, mul_one]

end Domain

section Field

variable {K : Type*} [Field K] {n : ℕ} {ζ : K}

/-- Property. At the inverse of a primitive root of unity `ζ` the second product is that of the
powers `(1 - ζ ^ a x) ^ (n - a)` over the residues `a` modulo `n`. -/
theorem powerFull_inv (h : IsPrimitiveRoot ζ n) (x : K) :
    powerFull n x ζ⁻¹ = ∏ a ∈ range n, (1 - ζ ^ a * x) ^ (n - a) := by
  refine Finset.prod_nbij' (fun k => n - k) (fun a => n - a) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.2 (by omega)
  · intro a ha
    rw [Finset.mem_range] at ha
    exact Finset.mem_Icc.2 (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Nat.sub_sub_self hk.2
  · intro a ha
    exact Nat.sub_sub_self (Finset.mem_range.1 ha).le
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : ζ ^ (n - k) = ζ⁻¹ ^ k := by
      rw [inv_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, Nat.sub_add_cancel hk.2, h.pow_eq_one]
    rw [h1, Nat.sub_sub_self hk.2, mul_comm x]

/-- Property. The two products that normalise the cyclic quantum dilogarithm and its inverse have
the product `(1 - x ^ n) ^ n`. -/
theorem power_mul_powerFull_inv (h : IsPrimitiveRoot ζ n) (hn : 0 < n) (x : K) :
    power n x ζ * powerFull n x ζ⁻¹ = (1 - x ^ n) ^ n := by
  rw [powerFull_inv h, power_eq_prod_range, ← Finset.prod_mul_distrib,
    ← prod_one_sub_pow_mul h hn, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 ha).le]

end Field

end Published2.CyclicDilogarithmSanity
