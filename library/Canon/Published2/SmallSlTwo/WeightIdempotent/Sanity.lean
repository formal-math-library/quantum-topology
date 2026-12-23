/-
Tests of the weight idempotents of the small quantum group.
-/
import Canon.Lemmas.Links2.SmallSlTwo.WeightIdempotent
import Canon.Published2.SmallSlTwo.WeightIdempotent
import Mathlib.Algebra.Field.ZMod

namespace Published2.SmallSlTwoTest

open QuantumGroup QuantumGroup.SmallSlTwo Published2.SmallSlTwo

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- At `ℓ = 1` the idempotent is `1`. -/
theorem weightIdempotent_one (j : ℤ) : weightIdempotent (1 : kˣ) 1 j = 1 := by
  have h := K_pow (1 : kˣ) 1
  rw [pow_one] at h
  simp [weightIdempotent, h]

/-- In the representation of dimension two, the idempotents `π₁` and `π₂` are the projections onto
the two weight spaces and `π₀` is `0`; here `ℓ = 3` and `ζ = 2` in the field with seven elements. -/
theorem map_weightIdempotent_three [Fact (Nat.Prime 7)] (ζ : (ZMod 7)ˣ) (hζ : (ζ : ZMod 7) = 2)
    (φ : SmallSlTwo ζ 3 →ₐ[ZMod 7] Matrix (Fin 2) (Fin 2) (ZMod 7))
    (hφ : φ (K ζ 3) = Matrix.diagonal ![2, 4]) :
    φ (weightIdempotent ζ 3 0) = Matrix.diagonal ![0, 0] ∧
      φ (weightIdempotent ζ 3 1) = Matrix.diagonal ![1, 0] ∧
      φ (weightIdempotent ζ 3 2) = Matrix.diagonal ![0, 1] := by
  have h3 : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by rfl)
  have h : ∀ j : ℤ, φ (weightIdempotent ζ 3 j) = Matrix.diagonal ((5 : ZMod 7) •
      ∑ i ∈ Finset.Icc (1 : ℕ) 3, (2 : ZMod 7) ^ (2 * i * j : ℤ) • ![2, 4] ^ i) := by
    intro j
    simp only [weightIdempotent, map_smul, map_sum, map_pow, hφ, hζ, Matrix.diagonal_pow,
      ← Matrix.diagonal_smul, Nat.cast_ofNat, h3]
    rw [Matrix.diagonal_smul]
    exact congrArg _ (map_sum (Matrix.diagonalAddMonoidHom (Fin 2) (ZMod 7)) _ _).symm
  have e : Finset.Icc 1 3 = {1, 2, 3} := by decide
  refine ⟨(h 0).trans ?_, (h 1).trans ?_, (h 2).trans ?_⟩ <;> congr 1 <;> ext i <;>
    fin_cases i <;> simp [e] <;> first | rfl | exact Or.inr rfl

variable [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The idempotents add up to `1`. -/
theorem sum_weightIdempotent : ∑ j ∈ Finset.range ℓ, weightIdempotent ζ ℓ j = 1 := by
  have h := K_pow_eq_sum ζ ℓ 0
  rw [pow_zero] at h
  rw [h]
  simp

omit hodd in
/-- On a power of `K` the idempotent `π_j` acts through the value of `K`. -/
theorem K_pow_mul_weightIdempotent (n : ℕ) (j : ℤ) :
    K ζ ℓ ^ n * weightIdempotent ζ ℓ j = (ζ : k) ^ (-(2 * n * j) : ℤ) • weightIdempotent ζ ℓ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, K_mul_weightIdempotent, mul_smul_comm, ih, smul_smul,
      ← zpow_add₀ ζ.ne_zero]
    congr 2
    push_cast
    ring

/-- The idempotents are orthogonal idempotents. -/
theorem weightIdempotent_mul (i j : Fin ℓ) :
    weightIdempotent ζ ℓ i.val * weightIdempotent ζ ℓ j.val =
      if i = j then weightIdempotent ζ ℓ i.val else 0 := by
  have hs : ∑ n ∈ Finset.Icc 1 ℓ, (ζ : k) ^ (2 * ((i.val : ℤ) - j.val) * n : ℤ) =
      if i = j then (ℓ : k) else 0 := by
    have h := sum_zpow ζ ℓ ((i.val : ℤ) - j.val)
    have h1 : (∑ n ∈ Finset.Icc 1 ℓ, (ζ : k) ^ (2 * ((i.val : ℤ) - j.val) * n : ℤ)) =
        ∑ n ∈ Finset.range ℓ, (ζ : k) ^ (2 * ((i.val : ℤ) - j.val) * n : ℤ) := by
      have e : Finset.Icc 1 ℓ = Finset.Ico (0 + 1) (ℓ + 1) := by ext; simp
      rw [e,
        ← Finset.sum_Ico_add' (fun n : ℕ => (ζ : k) ^ (2 * ((i.val : ℤ) - j.val) * n : ℤ)) 0 ℓ 1,
        ← Finset.range_eq_Ico, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_sub fun n : ℕ => (ζ : k) ^ (2 * ((i.val : ℤ) - j.val) * n : ℤ)]
      rw [zpow_eq_one ζ ℓ (Dvd.intro_left _ rfl)]
      simp
    rw [h1, h]
    refine if_congr ⟨fun hd => ?_, ?_⟩ rfl rfl
    · have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      exact Fin.ext (by omega)
    · rintro rfl
      simp
  have e : ∀ n ∈ Finset.Icc 1 ℓ, ((ζ : k) ^ (2 * n * (i.val : ℤ) : ℤ) • K ζ ℓ ^ n) *
      weightIdempotent ζ ℓ j.val = (ζ : k) ^ (2 * ((i.val : ℤ) - j.val) * n : ℤ) •
        weightIdempotent ζ ℓ j.val := fun n _ => by
    rw [smul_mul_assoc, K_pow_mul_weightIdempotent, smul_smul, ← zpow_add₀ ζ.ne_zero]
    congr 2
    ring
  conv_lhs => rw [weightIdempotent]
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl e, ← Finset.sum_smul, hs, smul_smul]
  split_ifs with h
  · rw [h, inv_mul_cancel₀ (natCast_ne_zero ζ ℓ), one_smul]
  · simp

omit hodd hζ in
/-- The element `E` raises the weight: `E π_j = π_(j-1) E`. -/
theorem E_mul_weightIdempotent (j : ℤ) :
    E ζ ℓ * weightIdempotent ζ ℓ j = weightIdempotent ζ ℓ (j - 1) * E ζ ℓ := by
  rw [weightIdempotent, weightIdempotent, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, K_pow_mul_E, smul_smul, ← pow_mul,
    ← zpow_natCast (ζ : k) (2 * n), ← zpow_add₀ ζ.ne_zero]
  congr 2
  push_cast
  ring

end Published2.SmallSlTwoTest
