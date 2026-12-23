import Canon.RepresentationTheory.QuantumGroup.Verma

open Finset

namespace QuantumGroup

namespace VermaAgreement

variable {R : Type*} [CommRing R]

/-- One step of the comparison of the printed factor `(v^i - v^{-i}) / (v - v⁻¹)` with
`balancedInt`: multiplying `v^m` by `v - v⁻¹` gives `v^(m+1) - v^(m-1)`, for a unit `v` of a
commutative ring.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.1, p. 1282. -/
theorem sub_inv_mul_zpow (v : Rˣ) (m : ℤ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) * ((v ^ m : Rˣ) : R) =
      ((v ^ (m + 1) : Rˣ) : R) - ((v ^ (m - 1) : Rˣ) : R) := by
  rw [sub_mul, ← Units.val_mul, ← Units.val_mul, zpow_add_one, zpow_sub_one, mul_comm v,
    mul_comm v⁻¹]

/-- The printed factor `(v^n - v^{-n}) / (v - v⁻¹)` against the sum that `balancedInt` takes at
a natural number `n`, with the division cleared: that sum times `v - v⁻¹` is `v^n - v^{-n}`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.1, p. 1282. -/
theorem sub_inv_mul_sum_range (v : Rˣ) (n : ℕ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) *
        ∑ k ∈ range n, ((v ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R) =
      ((v ^ (n : ℤ) : Rˣ) : R) - ((v ^ (-(n : ℤ)) : Rˣ) : R) := by
  rw [Finset.mul_sum]
  have hstep : ∀ k ∈ range n,
      ((v : R) - ((v⁻¹ : Rˣ) : R)) * ((v ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R) =
        ((v ^ ((n : ℤ) - 2 * (k : ℕ)) : Rˣ) : R) -
          ((v ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
    intro k _
    rw [sub_inv_mul_zpow]
    congr 3
    · ring
    · push_cast
      ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub']
  congr 3
  ring

/-- The factor `(v^i - v^{-i}) / (v - v⁻¹)` of the printed `[k]_γ!` against `balancedInt`, with
the division cleared: `(v - v⁻¹) · balancedInt v i = v^i - v^{-i}`, for every unit `v` of a
commutative ring and every integer `i` (so in particular for every `i ≥ 0`). At `v_γ` this is
the factor `(v_γ^i - v_γ^{-i}) / (v_γ - v_γ^{-1})` of the printed `γ`-quantum factorial.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.1, p. 1282. -/
theorem sub_inv_mul_balancedInt (v : Rˣ) (i : ℤ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) * balancedInt v i =
      ((v ^ i : Rˣ) : R) - ((v ^ (-i) : Rˣ) : R) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rcases n with _ | n
    · simp [balancedInt]
    · have hs : ((n + 1 : ℕ) : ℤ).sign = 1 := Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero n)
      rw [balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul, sub_inv_mul_sum_range]
  · rcases n with _ | n
    · simp [balancedInt]
    · have hs : (-((n + 1 : ℕ) : ℤ)).sign = -1 := by
        rw [Int.sign_neg, Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero n)]
      rw [balancedInt, hs, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_one,
        neg_one_mul, mul_neg, sub_inv_mul_sum_range, neg_neg, neg_sub]

/-- The printed root parameter `v_γ = v^{(γ|γ)/2}` against `rootParameter`: where
`B γ γ = 2 d`, `rootParameter v B γ = v^d`, and hence `(rootParameter v B γ)^2 = v^{B γ γ}`.
The hypothesis is the case in which the printed exponent `(γ|γ)/2` is an integer.
Not claimed: the value for odd `B γ γ`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.1, p. 1282. -/
theorem rootParameter_eq_zpow_of_eq_two_mul {Q : Type*} [AddCommGroup Q] (v : Rˣ)
    (B : Q →+ Q →+ ℤ) (γ : Q) (d : ℤ) (h : B γ γ = 2 * d) :
    rootParameter v B γ = v ^ d ∧ rootParameter v B γ ^ 2 = v ^ (B γ γ) := by
  have hd : rootParameter v B γ = v ^ d := by
    rw [rootParameter, h, Int.mul_ediv_cancel_left d two_ne_zero]
  refine ⟨hd, ?_⟩
  rw [hd, h, ← zpow_natCast, ← zpow_mul, mul_comm]
  rfl

end VermaAgreement

end QuantumGroup
