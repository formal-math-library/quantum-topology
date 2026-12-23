import Canon.QuantumModular.PeriodicSign
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the periodic signs

The sign of the Brieskorn sphere `Σ(2, 3, 7)` and that of a second triple are tabulated, the sign
of `M(2, 3)` is the even character modulo `12` and that of `M(2, 5)` gives the two Rogers–Ramanujan
classes.  The first sign is odd and periodic and has the symmetry in two of the labels, the second
is even and periodic and has the symmetries of the Kac table.
-/

namespace QuantumModular.PeriodicSignSanity

/-- For `Σ(2, 3, 7)` a period of the sign has the classes `1, 41, 55, 71` with `+1` and the
opposite classes `83, 43, 29, 13` with `-1`. -/
theorem brieskornSign_two_three_seven : ∀ n : Fin 84,
    brieskornSign ![2, 3, 7] ![1, 1, 1] (n : ℕ) =
      if (n : ℕ) = 1 ∨ (n : ℕ) = 41 ∨ (n : ℕ) = 55 ∨ (n : ℕ) = 71 then 1
      else if (n : ℕ) = 83 ∨ (n : ℕ) = 43 ∨ (n : ℕ) = 29 ∨ (n : ℕ) = 13 then -1 else 0 := by
  decide +kernel

/-- The triple `(1, 1, 2)` of `(2, 3, 7)` has other classes: `5` carries `-1` and `1` none. -/
theorem brieskornSign_second_triple :
    brieskornSign ![2, 3, 7] ![1, 1, 2] 5 = -1 ∧ brieskornSign ![2, 3, 7] ![1, 1, 2] (-5) = 1 ∧
      brieskornSign ![2, 3, 7] ![1, 1, 2] 1 = 0 := by
  decide +kernel

/-- Outside its range the classes coincide and their signs add up: at the triple `(0, 0, 0)` the
class `42` carries eight of them, four of each sign. -/
theorem brieskornSign_degenerate : brieskornSign ![2, 3, 7] ![0, 0, 0] 42 = 0 := by
  decide +kernel

/-- The Brieskorn sign is odd. -/
theorem brieskornSign_neg (p ℓ : Fin 3 → ℕ) (n : ℤ) :
    brieskornSign p ℓ (-n) = -brieskornSign p ℓ n := by
  rw [brieskornSign, brieskornSign, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun e => ?_
  simp only [Equiv.neg_apply, Pi.neg_apply, Units.val_neg, mul_neg, neg_mul, neg_neg]
  rw [apply_ite Neg.neg, neg_zero]
  refine if_congr ?_ rfl rfl
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨1 - k, by linear_combination -hk⟩

/-- The Brieskorn sign has period `2P`. -/
theorem brieskornSign_periodic (p ℓ : Fin 3 → ℕ) (n : ℤ) :
    brieskornSign p ℓ (n + 2 * (p 0 * p 1 * p 2 : ℕ)) = brieskornSign p ℓ n := by
  refine Finset.sum_congr rfl fun e _ => if_congr (iff_of_eq ?_) rfl rfl
  rw [Int.ModEq, Int.ModEq, Int.add_emod_right]

/-- The source's symmetry: two of the labels may be reflected at once. -/
theorem brieskornSign_reflect (p ℓ : Fin 3 → ℕ) (h₀ : ℓ 0 ≤ p 0) (h₁ : ℓ 1 ≤ p 1) (n : ℤ) :
    brieskornSign p ![p 0 - ℓ 0, p 1 - ℓ 1, ℓ 2] n = brieskornSign p ℓ n := by
  refine Fintype.sum_equiv (Equiv.piCongrRight ![Equiv.neg ℤˣ, Equiv.neg ℤˣ, Equiv.refl ℤˣ])
    _ _ fun e => ?_
  have h2 : (2 : ℤ) ∣ e 0 + e 1 := by
    rcases Int.units_eq_one_or (e 0) with h | h <;> rcases Int.units_eq_one_or (e 1) with h' | h' <;>
      simp [h, h']
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Equiv.neg_apply, Equiv.refl_apply, neg_mul_neg]
  refine if_congr ?_ rfl rfl
  obtain ⟨j, hj⟩ := h2
  push_cast [Nat.cast_sub h₀, Nat.cast_sub h₁]
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k - j, by linear_combination hk - (p 0 : ℤ) * p 1 * p 2 * hj⟩
  · exact ⟨k + j, by linear_combination hk + (p 0 : ℤ) * p 1 * p 2 * hj⟩

/-- The sign of the label `(1, 1)` of `M(2, 3)` is the even primitive character modulo `12`. -/
theorem minimalModelSign_two_three : ∀ n : Fin 12,
    minimalModelSign 2 3 1 1 (n : ℕ) =
      if (n : ℕ) = 1 ∨ (n : ℕ) = 11 then 1
      else if (n : ℕ) = 5 ∨ (n : ℕ) = 7 then -1 else 0 := by
  decide +kernel

/-- The labels `(1, 1)` and `(1, 2)` of `M(2, 5)`: the classes of the two Rogers–Ramanujan
series. -/
theorem minimalModelSign_two_five : ∀ n : Fin 20,
    minimalModelSign 2 5 1 1 (n : ℕ) =
        (if (n : ℕ) = 3 ∨ (n : ℕ) = 17 then 1
          else if (n : ℕ) = 7 ∨ (n : ℕ) = 13 then -1 else 0) ∧
      minimalModelSign 2 5 1 2 (n : ℕ) =
        (if (n : ℕ) = 1 ∨ (n : ℕ) = 19 then 1
          else if (n : ℕ) = 9 ∨ (n : ℕ) = 11 then -1 else 0) := by
  decide +kernel

/-- Outside its range two classes coincide and their signs add up. -/
theorem minimalModelSign_degenerate : minimalModelSign 2 3 0 0 0 = 0 := by
  decide +kernel

/-- The sign of the minimal model is even. -/
theorem minimalModelSign_neg (s t a b : ℕ) (n : ℤ) :
    minimalModelSign s t a b (-n) = minimalModelSign s t a b n := by
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun e => ?_
  simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Units.val_neg, neg_mul_neg]
  refine if_congr ?_ rfl rfl
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k, by linear_combination -hk⟩

/-- The sign of the minimal model has period `2st`. -/
theorem minimalModelSign_periodic (s t a b : ℕ) (n : ℤ) :
    minimalModelSign s t a b (n + 2 * s * t) = minimalModelSign s t a b n := by
  refine Finset.sum_congr rfl fun e _ => if_congr (iff_of_eq ?_) rfl rfl
  rw [Int.ModEq, Int.ModEq, Int.add_emod_right]

/-- The Kac symmetry `(a, b) ↦ (s - a, t - b)`. -/
theorem minimalModelSign_kac (s t a b : ℕ) (ha : a ≤ s) (hb : b ≤ t) (n : ℤ) :
    minimalModelSign s t (s - a) (t - b) n = minimalModelSign s t a b n := by
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun e => ?_
  have h2 : (2 : ℤ) ∣ e.1 + e.2 := by
    rcases Int.units_eq_one_or e.1 with h | h <;> rcases Int.units_eq_one_or e.2 with h' | h' <;>
      simp [h, h']
  simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Units.val_neg, neg_mul_neg]
  refine if_congr ?_ rfl rfl
  obtain ⟨j, hj⟩ := h2
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k - j, by linear_combination hk - (s : ℤ) * t * hj⟩
  · exact ⟨k + j, by linear_combination hk + (s : ℤ) * t * hj⟩

/-- Exchanging the two moduli with the two entries of the label changes nothing. -/
theorem minimalModelSign_swap (s t a b : ℕ) (n : ℤ) :
    minimalModelSign t s b a n = minimalModelSign s t a b n := by
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun e => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm e.1 e.2]
  refine if_congr ?_ rfl rfl
  rw [add_comm, mul_right_comm]

end QuantumModular.PeriodicSignSanity
