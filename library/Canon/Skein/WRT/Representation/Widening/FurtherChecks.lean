import Canon.Skein.WRT.Representation
import Mathlib.RingTheory.RootsOfUnity.Complex


namespace SO3EvaluationWidening.FurtherChecks

theorem mem_points_iff_exists_exp (A : ℂ) :
    A ∈ SO3Evaluation.points ↔ ∃ p : ℕ, Odd p ∧ 1 < p ∧ ∃ s : ℤ, Int.gcd s (2 * p) = 1 ∧
      A = Complex.exp (Real.pi * Complex.I * s / p) := by
  show (∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p)) ↔ _
  constructor
  · rintro ⟨p, hodd, hp3, hprim⟩
    obtain ⟨i, -, hcop, hA⟩ := (Complex.isPrimitiveRoot_iff A (2 * p) (by omega)).1 hprim
    refine ⟨p, hodd, by omega, (i : ℤ), ?_, ?_⟩
    · have h2 : ((2 * p : ℕ) : ℤ) = 2 * (p : ℤ) := by push_cast; ring
      rw [← h2]
      first
        | exact hcop
        | (rw [Int.gcd_natCast_natCast]; exact hcop)
    · have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [← hA]
      congr 1
      push_cast
      first
        | (field_simp; ring)
        | field_simp
        | ring
  · rintro ⟨p, hodd, hp1, s, hs, rfl⟩
    refine ⟨p, hodd, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := hodd
      omega
    · have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hζ := Complex.isPrimitiveRoot_exp (2 * p) (by omega)
      have hs' : s.gcd ((2 * p : ℕ) : ℤ) = 1 := by push_cast; exact hs
      have key : IsPrimitiveRoot
          (Complex.exp (2 * Real.pi * Complex.I / ((2 * p : ℕ) : ℂ)) ^ s) (2 * p) := by
        first
          | exact hζ.zpow_of_gcd_eq_one s hs'
          | (obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg s
             · subst hn
               rw [zpow_natCast]
               exact hζ.pow_of_coprime n (by simpa using hs')
             · subst hn
               rw [zpow_neg, zpow_natCast]
               exact (hζ.pow_of_coprime n (by simpa using hs')).inv)
      convert key using 1
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      first
        | (field_simp; ring)
        | field_simp
        | ring

theorem mem_points_iff_exists_exp_three_le (A : ℂ) :
    A ∈ SO3Evaluation.points ↔ ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ ∃ s : ℤ, Int.gcd s (2 * p) = 1 ∧
      A = Complex.exp (Real.pi * Complex.I * s / p) := by
  rw [mem_points_iff_exists_exp]
  constructor
  · rintro ⟨p, hodd, hp, rest⟩
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨2 * k + 1, ⟨k, rfl⟩, by omega, rest⟩
  · rintro ⟨p, hodd, hp, rest⟩
    exact ⟨p, hodd, by omega, rest⟩

end SO3EvaluationWidening.FurtherChecks
