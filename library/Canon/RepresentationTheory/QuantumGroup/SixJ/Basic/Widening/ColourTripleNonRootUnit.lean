import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex


namespace QuantumGroup.ColourTripleNonRootUnit

theorem not_isTuraevViroRoot_two {r : ℕ} (hr : 0 < r) :
    ¬ IsTuraevViroRoot r (Units.mk0 (2 : ℂ) two_ne_zero) := by
  intro h
  have h1 := congrArg Units.val h.pow_eq_one
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  have e : ((2 : ℂ) ^ 2) ^ r = ((4 ^ r : ℕ) : ℂ) := by push_cast; norm_num
  have h2 : ((4 ^ r : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by rw [← e, h1, Nat.cast_one]
  have h3 : 4 ^ r = 1 := by exact_mod_cast h2
  exact absurd h3 (Nat.one_lt_pow hr.ne' (by norm_num)).ne'

theorem colorWeight_two_one_of_admissible :
    IsAdmissibleColorTriple 3 1 1 0 ∧
      colorWeight (Units.mk0 (2 : ℂ) two_ne_zero) 1 = -5 / 2 ∧
        ¬ IsTuraevViroRoot 3 (Units.mk0 (2 : ℂ) two_ne_zero) := by
  have h2 : balancedInt (Units.mk0 (2 : ℂ) two_ne_zero) 2 = 2 + 2⁻¹ := by
    norm_num [balancedInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val,
      show Int.sign 2 = 1 from rfl]
  refine ⟨by unfold IsAdmissibleColorTriple; decide, ?_, not_isTuraevViroRoot_two (by norm_num)⟩
  norm_num [colorWeight, h2]

theorem isAdmissibleColorTriple_level_two :
    ¬ 3 ≤ 2 ∧ levelColors 2 = {0} ∧ IsAdmissibleColorTriple 2 0 0 0 := by
  refine ⟨by norm_num, by decide, ?_⟩
  unfold IsAdmissibleColorTriple
  decide

theorem colorWeight_turaevViroRoot_three_one :
    IsTuraevViroRoot 3 (turaevViroRoot 3) ∧ IsAdmissibleColorTriple 3 1 1 0 ∧
      colorWeight (turaevViroRoot 3) 1 = 1 := by
  have hp : IsPrimitiveRoot ((turaevViroRoot 3 : ℂˣ) : ℂ) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hq : ((turaevViroRoot 3 : ℂˣ) : ℂ) ≠ 0 := hp.ne_zero (by norm_num)
  have hsum : ((turaevViroRoot 3 : ℂˣ) : ℂ) + ((turaevViroRoot 3 : ℂˣ) : ℂ)⁻¹ = -1 := by
    have h := hp.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add] at h
    field_simp
    linear_combination h
  have h2 : balancedInt (turaevViroRoot 3) 2 =
      ((turaevViroRoot 3 : ℂˣ) : ℂ) + ((turaevViroRoot 3 : ℂˣ) : ℂ)⁻¹ := by
    norm_num [balancedInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val,
      show Int.sign 2 = 1 from rfl]
  refine ⟨?_, by unfold IsAdmissibleColorTriple; decide, ?_⟩
  · unfold IsTuraevViroRoot
    rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]
    exact hp.pow_of_coprime 2 (by norm_num)
  · norm_num [colorWeight, h2, hsum]

end QuantumGroup.ColourTripleNonRootUnit
