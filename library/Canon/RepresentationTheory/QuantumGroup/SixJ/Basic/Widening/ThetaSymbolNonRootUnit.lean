import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex


namespace QuantumGroup.ThetaSymbolNonRootUnit

theorem not_isTuraevViroRoot_two {r : ℕ} (hr : 0 < r) :
    ¬ IsTuraevViroRoot r (Units.mk0 (2 : ℂ) two_ne_zero) := by
  intro h
  have h1 := congrArg Units.val h.pow_eq_one
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  have e : ((2 : ℂ) ^ 2) ^ r = ((4 ^ r : ℕ) : ℂ) := by push_cast; norm_num
  have h2 : ((4 ^ r : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by rw [← e, h1, Nat.cast_one]
  have h3 : 4 ^ r = 1 := by exact_mod_cast h2
  exact absurd h3 (Nat.one_lt_pow hr.ne' (by norm_num)).ne'

theorem thetaSymbol_two_one_one_zero :
    IsAdmissibleColorTriple 3 1 1 0 ∧
      thetaSymbol (Units.mk0 (2 : ℂ) two_ne_zero) 1 1 0 = -2 / 5 ∧
        ¬ IsTuraevViroRoot 3 (Units.mk0 (2 : ℂ) two_ne_zero) := by
  refine ⟨by unfold IsAdmissibleColorTriple; decide, ?_, not_isTuraevViroRoot_two (by norm_num)⟩
  norm_num [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ, Units.val_zpow_eq_zpow_val]

theorem thetaSymbol_turaevViroRoot_three_one_one_zero :
    IsTuraevViroRoot 3 (turaevViroRoot 3) ∧ IsAdmissibleColorTriple 3 1 1 0 ∧
      thetaSymbol (turaevViroRoot 3) 1 1 0 = 1 := by
  have hp : IsPrimitiveRoot ((turaevViroRoot 3 : ℂˣ) : ℂ) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hq : ((turaevViroRoot 3 : ℂˣ) : ℂ) ≠ 0 := hp.ne_zero (by norm_num)
  have hsum : ((turaevViroRoot 3 : ℂˣ) : ℂ) + ((turaevViroRoot 3 : ℂˣ) : ℂ)⁻¹ = -1 := by
    have h := hp.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add] at h
    field_simp
    linear_combination h
  have hval : thetaSymbol (turaevViroRoot 3) 1 1 0 =
      -(((turaevViroRoot 3 : ℂˣ) : ℂ) + ((turaevViroRoot 3 : ℂˣ) : ℂ)⁻¹)⁻¹ := by
    simp [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
      Finset.sum_range_succ]
    ring_nf
  refine ⟨?_, by unfold IsAdmissibleColorTriple; decide, ?_⟩
  · unfold IsTuraevViroRoot
    rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]
    exact hp.pow_of_coprime 2 (by norm_num)
  · rw [hval, hsum]
    norm_num

end QuantumGroup.ThetaSymbolNonRootUnit
