import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.Periodic

/-!
# The Gauss sums of the Kirby colour on curled unknots

For a primitive `2p`-th root of unity `a` the sum of `(-1)^i a^(±(i² + 2i)) [i+1]²` over the
`⌊(p-1)/2⌋` colours is a non-zero multiple of a quadratic Gauss sum, whose product with its
inverse counterpart is `p`; so it is non-zero.
-/

noncomputable section

open Finset

namespace Canon

/-- A `p`-periodic function has the same sum over any translate of a period. -/
theorem sum_range_periodic_shift {g : ℤ → ℂ} {p : ℕ} (hg : Function.Periodic g (p : ℤ)) (c : ℤ) :
    ∑ k ∈ range p, g ((k : ℤ) + c) = ∑ k ∈ range p, g k := by
  have one : ∀ d : ℤ, ∑ k ∈ range p, g ((k : ℤ) + (d + 1)) = ∑ k ∈ range p, g ((k : ℤ) + d) := by
    intro d
    have h1 := Finset.sum_range_succ (fun k : ℕ => g ((k : ℤ) + d)) p
    have h2 := Finset.sum_range_succ' (fun k : ℕ => g ((k : ℤ) + d)) p
    have h3 : g ((p : ℤ) + d) = g d := by rw [add_comm]; exact hg d
    rw [h1, h3] at h2
    push_cast at h2
    simp only [zero_add] at h2
    have h4 := add_right_cancel h2
    rw [h4]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ring
  induction c with
  | zero => simp
  | succ n ih => rw [one]; exact ih
  | pred n ih =>
    have h := one (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h
    rw [← h]
    exact ih

/-- The quadratic Gauss sum `∑ b^(k²)` over one period. -/
def gaussPeriodSum (b : ℂˣ) (p : ℕ) : ℂ := ∑ k ∈ range p, (b : ℂ) ^ ((k : ℤ) ^ 2)

section

variable {p : ℕ} {a : ℂˣ}

theorem primitiveRoot_zpow_half (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : p ≠ 0) :
    (a : ℂ) ^ (p : ℤ) = -1 := by
  rw [zpow_natCast]
  exact (ha.pow (by omega) (mul_comm 2 p)).eq_neg_one_of_two_right

theorem periodic_neg_zpow_sq (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : p ≠ 0) :
    Function.Periodic (fun k : ℤ => (-(a : ℂ)) ^ (k ^ 2)) (p : ℤ) := by
  intro k
  have h0 : -(a : ℂ) ≠ 0 := neg_ne_zero.mpr a.ne_zero
  have hp' := primitiveRoot_zpow_half ha hp
  have h1 : (-(a : ℂ)) ^ (p : ℤ) = -((-1 : ℂ) ^ (p : ℤ)) := by
    rw [← neg_one_mul (a : ℂ), mul_zpow, hp', mul_neg_one]
  simp only []
  rw [show (k + (p : ℤ)) ^ 2 = k ^ 2 + (p : ℤ) * (2 * k + p) by ring, zpow_add₀ h0, zpow_mul, h1]
  rcases Int.even_or_odd (p : ℤ) with h | h
  · rw [Even.neg_one_zpow h, Even.neg_one_zpow ((even_two_mul k).add h), mul_one]
  · rw [Odd.neg_one_zpow h, neg_neg, one_zpow, mul_one]

theorem gaussPeriodSum_mul_inv (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : p ≠ 0) :
    gaussPeriodSum (-a) p * gaussPeriodSum (-a)⁻¹ p = (p : ℂ) := by
  have h0 : -(a : ℂ) ≠ 0 := neg_ne_zero.mpr a.ne_zero
  have hper := periodic_neg_zpow_sq ha hp
  have hsq : IsPrimitiveRoot ((-(a : ℂ)) ^ 2) p := by
    rw [neg_sq]
    exact ha.pow (by omega) rfl
  rw [mul_comm]
  simp only [gaussPeriodSum, Units.val_neg, Units.val_inv_eq_inv_val, inv_zpow, Finset.sum_mul_sum]
  calc ∑ k ∈ range p, ∑ j ∈ range p, ((-(a : ℂ)) ^ ((k : ℤ) ^ 2))⁻¹ * (-(a : ℂ)) ^ ((j : ℤ) ^ 2)
      = ∑ k ∈ range p, ∑ d ∈ range p,
          (-(a : ℂ)) ^ ((d : ℤ) ^ 2) * (((-(a : ℂ)) ^ 2) ^ d) ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, ← sum_range_periodic_shift hper (k : ℤ), Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ h0]
        congr 1
        push_cast
        ring
    _ = ∑ d ∈ range p, (-(a : ℂ)) ^ ((d : ℤ) ^ 2) *
          ∑ k ∈ range p, (((-(a : ℂ)) ^ 2) ^ d) ^ k := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = ∑ d ∈ range p, if d = 0 then (p : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        split_ifs with h
        · subst h; simp
        · have hne : ((-(a : ℂ)) ^ 2) ^ d ≠ 1 :=
            hsq.pow_ne_one_of_pos_of_lt h (Finset.mem_range.mp hd)
          rw [geom_sum_eq hne, ← pow_mul _ d, mul_comm d p, pow_mul, hsq.pow_eq_one, one_pow,
            sub_self, zero_div, mul_zero]
    _ = (p : ℂ) := by simp [Nat.pos_of_ne_zero hp]

theorem gaussPeriodSum_ne_zero (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : p ≠ 0) :
    gaussPeriodSum (-a) p ≠ 0 := by
  intro h
  have := gaussPeriodSum_mul_inv ha hp
  rw [h, zero_mul] at this
  exact hp (by exact_mod_cast this.symm)

/-- The term `(-1)^j a^(j²) (a^(2j) - a^(-2j))²` that the colour `j - 1` contributes. -/
def kinkTerm (a : ℂˣ) (j : ℤ) : ℂ :=
  (-(a : ℂ)) ^ (j ^ 2) * ((a : ℂ) ^ (2 * j) - (a : ℂ) ^ (-(2 * j))) ^ 2

theorem kinkTerm_neg (j : ℤ) : kinkTerm a (-j) = kinkTerm a j := by
  simp only [kinkTerm, neg_sq, mul_neg, neg_neg]
  ring

theorem kinkTerm_eq (j : ℤ) : kinkTerm a j =
    (a : ℂ) ^ (-4 : ℤ) * (-(a : ℂ)) ^ ((j + 2) ^ 2) - 2 * (-(a : ℂ)) ^ (j ^ 2) +
      (a : ℂ) ^ (-4 : ℤ) * (-(a : ℂ)) ^ ((j - 2) ^ 2) := by
  have h : ∀ m : ℤ, (a : ℂ) ^ (2 * m) = (-(a : ℂ)) ^ (2 * m) := fun m =>
    (Even.neg_zpow (even_two_mul m) _).symm
  have h0 : -(a : ℂ) ≠ 0 := neg_ne_zero.mpr a.ne_zero
  rw [kinkTerm, ← mul_neg 2 j, h, h, show (-4 : ℤ) = 2 * (-2) by ring, h, sub_sq, mul_assoc,
    ← zpow_add₀ h0, sq ((-(a : ℂ)) ^ (2 * j)), sq ((-(a : ℂ)) ^ (2 * -j))]
  simp only [mul_add, mul_sub, mul_left_comm _ (2 : ℂ), ← zpow_add₀ h0]
  ring_nf

theorem periodic_kinkTerm (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : p ≠ 0) :
    Function.Periodic (kinkTerm a) (p : ℤ) := by
  intro j
  have hper : ∀ k : ℤ, (-(a : ℂ)) ^ ((k + (p : ℤ)) ^ 2) = (-(a : ℂ)) ^ (k ^ 2) :=
    periodic_neg_zpow_sq ha hp
  simp only [kinkTerm_eq]
  rw [show j + (p : ℤ) + 2 = (j + 2) + p by ring, show j + (p : ℤ) - 2 = (j - 2) + p by ring]
  rw [hper, hper, hper]

theorem sum_kinkTerm (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : p ≠ 0) :
    ∑ j ∈ range p, kinkTerm a j = 2 * ((a : ℂ) ^ (-4 : ℤ) - 1) * gaussPeriodSum (-a) p := by
  have hper := periodic_neg_zpow_sq ha hp
  simp only [kinkTerm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_range_periodic_shift hper 2]
  simp only [sub_eq_add_neg (G := ℤ)]
  rw [sum_range_periodic_shift hper (-2)]
  simp only [gaussPeriodSum, Units.val_neg]
  ring

theorem two_mul_sum_kinkTerm (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    2 * ∑ i ∈ range ((p - 1) / 2), kinkTerm a ((i : ℤ) + 1) = ∑ j ∈ range p, kinkTerm a j := by
  obtain ⟨N, hN⟩ : ∃ N, (p - 1) / 2 = N := ⟨_, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [hN]
  have hrefl : ∀ i : ℕ, i < q → kinkTerm a ((q - 1 - i : ℕ) + 1 : ℤ) = kinkTerm a ((i : ℤ) + 1) :=
      by
    intro i hi
    rw [← kinkTerm_neg ((i : ℤ) + 1),
      ← periodic_kinkTerm ha (by omega) (-((i : ℤ) + 1))]
    congr 1
    push_cast [show i ≤ q - 1 by omega, show 1 ≤ q by omega]
    ring
  rw [Finset.sum_range_succ' _ q]
  have hz : kinkTerm a ((0 : ℕ) : ℤ) = 0 := by simp [kinkTerm]
  rw [hz, add_zero]
  push_cast
  have key : ∀ M : ℕ, M ≤ q → ∑ i ∈ Finset.Ico (q - M) q, kinkTerm a ((i : ℤ) + 1) =
      ∑ i ∈ range M, kinkTerm a ((i : ℤ) + 1) := by
    intro M hM
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), ← hrefl M (by omega),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : q - (M + 1) < q), add_comm,
        show q - (M + 1) + 1 = q - M by omega, show q - (M + 1) = q - 1 - M by omega]
  rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
  · obtain rfl : N = m := by omega
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ 2 * N)]
    conv_rhs => rw [show ∑ i ∈ Finset.Ico N (2 * N), kinkTerm a ((i : ℤ) + 1) =
      ∑ i ∈ range N, kinkTerm a ((i : ℤ) + 1) from by
        simpa [show 2 * N - N = N by omega] using key N (by omega)]
    ring
  · obtain rfl : N = m := by omega
    have hmid : kinkTerm a ((N : ℤ) + 1) = 0 := by
      have h := primitiveRoot_zpow_half ha (by omega)
      rw [show ((2 * N + 1 + 1 : ℕ) : ℤ) = 2 * ((N : ℤ) + 1) by push_cast; ring] at h
      simp [kinkTerm, zpow_neg, h]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ 2 * N + 1), Finset.sum_range_succ,
      hmid, add_zero]
    conv_rhs => rw [show ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1), kinkTerm a ((i : ℤ) + 1) =
      ∑ i ∈ range N, kinkTerm a ((i : ℤ) + 1) from by
        simpa [show 2 * N + 1 - N = N + 1 by omega] using key N (by omega)]
    ring

/-- The Kirby colour's Gauss sum on the unknot with framing `+1` does not vanish. -/
theorem kirbyGaussSum_ne_zero (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    ∑ i ∈ range ((p - 1) / 2), (-(a : ℂ)) ^ (i ^ 2 + 2 * i) * qInt (a ^ 2) ((i : ℤ) + 1) ^ 2
      ≠ 0 := by
  intro hzero
  have h4 : (a : ℂ) ^ 4 ≠ 1 := ha.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hsum : ∑ i ∈ range ((p - 1) / 2), kinkTerm a ((i : ℤ) + 1) = 0 := by
    rw [← mul_zero (-(a : ℂ) * ((a : ℂ) ^ 2 - (((a : ℂ) ^ 2))⁻¹) ^ 2), ← hzero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := sub_mul_qNat (a ^ 2) (i + 1)
    have hq : qInt (a ^ 2) ((i : ℤ) + 1) = qNat (a ^ 2) (i + 1) := by
      rw [qInt, if_pos (by omega)]; congr 1
    push_cast at h
    rw [hq, kinkTerm, show (((i : ℤ) + 1)) ^ 2 = ((i ^ 2 + 2 * i + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, show 2 * ((i : ℤ) + 1) = ((2 * (i + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_mul, ← inv_pow, ← h, pow_succ]
    ring
  have := two_mul_sum_kinkTerm ha hp
  rw [hsum, mul_zero, sum_kinkTerm ha (by omega), eq_comm, mul_eq_zero,
    mul_eq_zero, sub_eq_zero] at this
  rcases this with (h | h) | h
  · norm_num at h
  · rw [zpow_neg, inv_eq_one] at h
    exact h4 (by simpa using h)
  · exact gaussPeriodSum_ne_zero ha (by omega) h

end

end Canon
