import Canon.RepresentationTheory.QuantumGroup.SawinCondition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace QuantumGroup.SawinConditionSanity

open QuantumGroup

/-- The Cartan matrix of `B₃` in the convention `A i j = α_j(h_i)`, `α_2` short. -/
def cartanB₃ : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, -1; 0, -2, 2]

/-- The symmetriser of `cartanB₃`. -/
def symB₃ : Fin 3 → ℕ := ![2, 2, 1]

/-- `l′ = l` for odd `l` and `l / 2` for even `l`: `3, 2, 7, 5` at `l = 3, 4, 7, 10`. -/
theorem sawinHalf_values :
    sawinHalf 3 = 3 ∧ sawinHalf 4 = 2 ∧ sawinHalf 7 = 7 ∧ sawinHalf 10 = 5 := by
  decide

/-- `l ∣ 2l′`, so `q^{2l′} = 1` for `q` of order `l`. -/
theorem dvd_two_mul_sawinHalf (l : ℕ) : l ∣ 2 * sawinHalf l := by
  unfold sawinHalf
  split_ifs with h
  · exact dvd_mul_left l 2
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp h
    have hk : (k + k) / 2 = k := by omega
    rw [hk]
    exact ⟨1, by omega⟩

/-- `d = (2, 1)` is a normalised symmetriser of `B₂`. -/
theorem isNormalisedSymmetriser_B₂ :
    IsNormalisedSymmetriser (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![2, 1] :=
  ⟨fun i => by fin_cases i <;> decide, fun i j => by fin_cases i <;> fin_cases j <;> rfl,
    fun _ => ⟨1, rfl⟩⟩

/-- `(2, 1)` is the only normalised symmetriser of `B₂`. -/
theorem isNormalisedSymmetriser_B₂_iff (d : Fin 2 → ℕ) :
    IsNormalisedSymmetriser (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) d ↔ d = ![2, 1] := by
  constructor
  · rintro ⟨-, hs, hm⟩
    have h01 := hs 0 1
    have a01 : (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := rfl
    have a10 : (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -2 := rfl
    rw [a01, a10] at h01
    obtain ⟨j, hj⟩ := hm 0
    have e : d 0 = 2 * d 1 := by omega
    fin_cases j
    · exfalso
      change d 0 = 1 at hj
      omega
    · change d 1 = 1 at hj
      funext i
      fin_cases i
      · change d 0 = 2
        omega
      · exact hj
  · rintro rfl
    exact QuantumGroup.SawinConditionSanity.isNormalisedSymmetriser_B₂

/-- Near miss on positivity: `d = (1, 0)` for `A₁ × A₁` is symmetric with minimum `1`, and there
is a `d i = 0`. -/
theorem not_isNormalisedSymmetriser_A₁A₁_zero :
    ¬ IsNormalisedSymmetriser (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 0] :=
  fun h => absurd (h.1 1) (by decide)

/-- Near miss on symmetry: `d = (1, 1)` for `B₂` is positive with minimum `1`, and
`d 0 * A 0 1 = -1 ≠ -2 = d 1 * A 1 0`. -/
theorem not_isNormalisedSymmetriser_B₂_one_one :
    ¬ IsNormalisedSymmetriser (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 1] := fun h =>
  absurd (h.2.1 0 1) (by decide)

/-- Near miss on the minimum: `d = (4, 2)` for `B₂` is positive and symmetric, with minimum `2`. -/
theorem not_isNormalisedSymmetriser_B₂_four_two :
    ¬ IsNormalisedSymmetriser (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![4, 2] := by
  intro h
  obtain ⟨j, hj⟩ := h.2.2 0
  fin_cases j <;> exact absurd hj (by decide)

/-- `d = (2, 2, 1)` is a normalised symmetriser of `B₃`. -/
theorem isNormalisedSymmetriser_B₃ : IsNormalisedSymmetriser cartanB₃ symB₃ :=
  ⟨fun i => by fin_cases i <;> decide, fun i j => by fin_cases i <;> fin_cases j <;> rfl,
    fun _ => ⟨2, rfl⟩⟩

end QuantumGroup.SawinConditionSanity
