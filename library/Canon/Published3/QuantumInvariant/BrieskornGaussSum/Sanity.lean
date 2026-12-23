import Canon.Published3.QuantumInvariant.BrieskornGaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the Gauss sum of a Brieskorn homology sphere

* At `ρ = exp (πi / 2PN)` it is the sum in the formula of Lawrence and Rozansky.
* The order of the exceptional fibres does not matter.
* For fibres of the orders `1, 1, m` the manifold is the 3-sphere, and the sum has the value that
  the formula gives for the invariant one.
* For the Poincaré sphere `Σ(2, 3, 5)` at a fifth root of unity the sum has the value that the
  formula gives for the invariant of this sphere.
-/

namespace Published3.BrieskornGaussSumTests

open Complex Finset
open scoped Real

/-- At `ρ = exp (πi / 2PN)` it is the sum in the formula of Lawrence and Rozansky. -/
theorem brieskornGaussSum_exp (p : Fin 3 → ℕ) (hp : ∀ j, p j ≠ 0) (N : ℕ) (hN : N ≠ 0) :
    brieskornGaussSum p N (exp (π * I / (2 * (∏ j, p j : ℕ) * N))) =
      ∑ n ∈ range (2 * (∏ j, p j) * N) with ¬ N ∣ n,
        exp (-(n ^ 2 * π * I / (2 * (∏ j, p j : ℕ) * N))) *
          (∏ j, (exp (n * π * I / (N * p j)) - exp (-(n * π * I / (N * p j))))) /
            (exp (n * π * I / N) - exp (-(n * π * I / N))) := by
  have hP : ((∏ j, p j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast prod_ne_zero_iff.2 fun j _ => hp j
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  refine sum_congr rfl fun n _ => ?_
  have h₁ : ((n ^ 2 : ℕ) : ℂ) * (π * I / (2 * (∏ j, p j : ℕ) * N)) =
      n ^ 2 * π * I / (2 * (∏ j, p j : ℕ) * N) := by
    push_cast
    ring
  have h₂ (j : Fin 3) : ((2 * (n * ((∏ i, p i) / p j)) : ℕ) : ℂ) *
      (π * I / (2 * (∏ j, p j : ℕ) * N)) = n * π * I / (N * p j) := by
    have hj : (p j : ℂ) ≠ 0 := by exact_mod_cast hp j
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div (dvd_prod_of_mem p (mem_univ j)) hj, Nat.cast_two]
    field_simp
  have h₃ : ((2 * (n * ∏ i, p i) : ℕ) : ℂ) * (π * I / (2 * (∏ j, p j : ℕ) * N)) =
      n * π * I / N := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
    field_simp
  simp only [← exp_nat_mul, ← exp_neg, h₁, h₂, h₃]

section ThreeSphere

variable {K : Type*} [Field K]

/-- The sum of a periodic function over a period does not change under a shift. -/
theorem sum_range_shift {h : ℤ → K} {M : ℕ} (hM : ∀ z, h (z + M) = h z) (c : ℤ) :
    ∑ n ∈ range M, h (n + c) = ∑ n ∈ range M, h n := by
  have key (c : ℤ) : ∑ n ∈ range M, h (n + (c + 1)) = ∑ n ∈ range M, h (n + c) := by
    have h₁ := sum_range_succ (fun n : ℕ => h (n + c)) M
    have h₂ := sum_range_succ' (fun n : ℕ => h (n + c)) M
    have h₃ : h (M + c) = h ((0 : ℕ) + c) := by rw [add_comm, hM, Nat.cast_zero, zero_add]
    rw [h₁, h₃] at h₂
    refine Eq.trans (sum_congr rfl fun n _ => congrArg h ?_) (add_right_cancel h₂).symm
    push_cast
    ring
  induction c with
  | zero => simp
  | succ c ih => rw [key, ih]
  | pred c ih => rw [← ih, ← key, sub_add_cancel]

/-- For three fibres of the orders `1, 1, m` the manifold is the 3-sphere, whose invariant is
one. -/
theorem brieskornGaussSum_sphere (k N : ℕ) {ρ : K} (hρ : IsPrimitiveRoot ρ (4 * (k + 1) * N)) :
    brieskornGaussSum ![1, 1, k + 1] N ρ =
      2 * (ρ ^ (k + 2) ^ 2 - ρ ^ k ^ 2) * ∑ n ∈ range (2 * (k + 1) * N), (ρ ^ n ^ 2)⁻¹ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [brieskornGaussSum]
  have h₀ : ρ ≠ 0 := hρ.ne_zero (by positivity)
  have hg (c : ℤ) : ∑ n ∈ range (2 * (k + 1) * N), ρ ^ (-(n : ℤ) ^ 2 + 2 * n * c) =
      ρ ^ (c ^ 2) * ∑ n ∈ range (2 * (k + 1) * N), ρ ^ (-(n : ℤ) ^ 2) := by
    have hper (z : ℤ) : ρ ^ (-(z + (2 * (k + 1) * N : ℕ)) ^ 2) = ρ ^ (-z ^ 2) := by
      have : -(z + (2 * (k + 1) * N : ℕ)) ^ 2 = -z ^ 2 +
          ((4 * (k + 1) * N : ℕ) : ℤ) * (-z - (k + 1) * N) := by push_cast; ring
      rw [this, zpow_add₀ h₀, zpow_mul, zpow_natCast, hρ.pow_eq_one, one_zpow, mul_one]
    rw [← sum_range_shift (h := fun z => ρ ^ (-z ^ 2)) hper (-c), mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← zpow_add₀ h₀]
    congr 1
    ring
  have hP : ∏ j, (![1, 1, k + 1] : Fin 3 → ℕ) j = k + 1 := by simp [Fin.prod_univ_three]
  have hs : brieskornGaussSum ![1, 1, k + 1] N ρ = ∑ n ∈ range (2 * (k + 1) * N),
      (ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (k + 2 : ℤ)) + ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (-(k + 2) : ℤ)) -
        (ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (k : ℤ)) + ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (-k : ℤ)))) := by
    rw [brieskornGaussSum, hP, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    have ha : ρ ^ (2 * (n * (k + 1))) ≠ 0 := pow_ne_zero _ h₀
    have hd : ρ ^ (2 * (n * (k + 1))) - (ρ ^ (2 * (n * (k + 1))))⁻¹ = 0 ↔ N ∣ n := by
      rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ ha, ← pow_add, hρ.pow_eq_one_iff_dvd,
        show 2 * (n * (k + 1)) + 2 * (n * (k + 1)) = 4 * (k + 1) * n by ring,
        Nat.mul_dvd_mul_iff_left (by positivity)]
    have hR : ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (k + 2 : ℤ)) +
        ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (-(k + 2) : ℤ)) - (ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (k : ℤ)) +
          ρ ^ (-(n : ℤ) ^ 2 + 2 * n * (-k : ℤ))) = (ρ ^ n ^ 2)⁻¹ *
        ((ρ ^ (2 * (n * (k + 1))) - (ρ ^ (2 * (n * (k + 1))))⁻¹) *
          (ρ ^ (2 * n) - (ρ ^ (2 * n))⁻¹)) := by
      rw [← zpow_natCast ρ (n ^ 2), ← zpow_natCast ρ (2 * (n * (k + 1))), ← zpow_natCast ρ (2 * n)]
      simp only [mul_sub, sub_mul, ← zpow_neg, ← zpow_add₀ h₀]
      push_cast
      ring_nf
    rw [hR]
    by_cases h : N ∣ n
    · rw [if_neg (not_not.2 h), hd.2 h, zero_mul, mul_zero]
    · rw [if_pos h, mul_div_assoc, Fin.prod_univ_three]
      simp only [Matrix.cons_val]
      rw [Nat.div_one, Nat.div_self k.succ_pos, mul_one, mul_div_right_comm, mul_div_assoc,
        div_self (mt hd.1 h), mul_one]
  rw [hs, sum_sub_distrib, sum_add_distrib, sum_add_distrib, hg, hg, hg, hg]
  have hG : ∑ n ∈ range (2 * (k + 1) * N), ρ ^ (-(n : ℤ) ^ 2) =
      ∑ n ∈ range (2 * (k + 1) * N), (ρ ^ n ^ 2)⁻¹ :=
    sum_congr rfl fun n _ => by rw [zpow_neg]; norm_cast
  rw [hG, neg_sq, neg_sq]
  norm_cast
  ring

end ThreeSphere

section Values

/-- The order of the exceptional fibres does not matter. -/
theorem brieskornGaussSum_comp_perm {K : Type*} [Field K] (p : Fin 3 → ℕ) (N : ℕ) (ρ : K)
    (σ : Equiv.Perm (Fin 3)) : brieskornGaussSum (p ∘ σ) N ρ = brieskornGaussSum p N ρ := by
  have h : ∏ j, (p ∘ σ) j = ∏ j, p j := Equiv.prod_comp σ p
  rw [brieskornGaussSum, brieskornGaussSum, h]
  exact sum_congr rfl fun n _ => congrArg (fun x => (ρ ^ n ^ 2)⁻¹ * x / _) <|
    Equiv.prod_comp σ fun j =>
      ρ ^ (2 * (n * ((∏ i, p i) / p j))) - (ρ ^ (2 * (n * ((∏ i, p i) / p j))))⁻¹

/-- The number `601` is a prime. -/
instance fact_prime_601 : Fact (Nat.Prime 601) := ⟨by norm_num⟩

/-- A power of `7` in the field with `601` elements, as the class of a natural number. -/
theorem seven_pow_eq (m : ℕ) : (7 : ZMod 601) ^ m = ((7 ^ (m % 600) % 601 : ℕ) : ZMod 601) := by
  have h : (7 : ZMod 601) ^ 600 = 1 := ZMod.pow_card_sub_one_eq_one (by decide)
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  conv_lhs => rw [← Nat.div_add_mod m 600, pow_add, pow_mul, h, one_pow, one_mul]

/-- An inverse in the field with `601` elements, as the class of a natural number. -/
theorem natCast_inv_eq (x : ℕ) : (x : ZMod 601)⁻¹ = ((x ^ 599 % 601 : ℕ) : ZMod 601) := by
  rw [ZMod.natCast_mod, Nat.cast_pow]
  rcases eq_or_ne (x : ZMod 601) 0 with h | h
  · simp [h]
  · exact inv_eq_of_mul_eq_one_right ((pow_succ' _ _).symm.trans (ZMod.pow_card_sub_one_eq_one h))

/-- A difference in the field with `601` elements, as the class of a natural number. -/
theorem natCast_sub_eq (x y : ℕ) : (x : ZMod 601) - y = ((x + 600 * y : ℕ) : ZMod 601) := by
  push_cast
  rw [show (600 : ZMod 601) = -1 by decide]
  ring

/-- The Poincaré sphere `Σ(2, 3, 5)` at a fifth root of unity `q`, computed in the field with `601`
elements, where `ρ = 7` has the order `4 · 30 · 5` and `q = ρ ^ 120`. The invariant of the sphere is
`∑ q ^ (m - 1) (1 - q ^ m) ⋯ (1 - q ^ (2m - 1)) / (1 - q)`, with nonzero terms for `m = 1, 2`
only. -/
theorem brieskornGaussSum_poincare :
    brieskornGaussSum ![2, 3, 5] 5 (7 : ZMod 601) =
      -2 * 7 ^ 121 * (1 - 7 ^ 120 + 7 ^ 120 * (1 - 7 ^ 240) * (1 - 7 ^ 360)) *
        ∑ n ∈ range 300, ((7 : ZMod 601) ^ n ^ 2)⁻¹ := by
  have h₁ : brieskornGaussSum ![2, 3, 5] 5 (7 : ZMod 601) = (60 : ℕ) := by
    rw [brieskornGaussSum]
    simp only [Fin.prod_univ_three, Matrix.cons_val, seven_pow_eq, natCast_inv_eq, natCast_sub_eq,
      ← Nat.cast_mul, div_eq_mul_inv, ← Nat.cast_sum]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (by decide +kernel)
  have h₂ : ∑ n ∈ range 300, ((7 : ZMod 601) ^ n ^ 2)⁻¹ = (62 : ℕ) := by
    simp only [seven_pow_eq, natCast_inv_eq, ← Nat.cast_sum]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (by decide +kernel)
  rw [h₁, h₂]
  simp only [seven_pow_eq]
  decide +kernel

end Values

end Published3.BrieskornGaussSumTests
