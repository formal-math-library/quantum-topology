import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex


namespace QuantumGroup.SpinWeightNonRootUnit

theorem not_isTuraevViroRoot_two {r : ℕ} (hr : 0 < r) :
    ¬ IsTuraevViroRoot r (Units.mk0 (2 : ℂ) two_ne_zero) := by
  intro h
  have h1 := congrArg Units.val h.pow_eq_one
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  have e : ((2 : ℂ) ^ 2) ^ r = ((4 ^ r : ℕ) : ℂ) := by push_cast; norm_num
  have h2 : ((4 ^ r : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by rw [← e, h1, Nat.cast_one]
  have h3 : 4 ^ r = 1 := by exact_mod_cast h2
  exact absurd h3 (Nat.one_lt_pow hr.ne' (by norm_num)).ne'

theorem spinGlobalDimension_three_eq (q : ℂˣ) :
    spinGlobalDimension q 3 = 1 + ((q : ℂ) + (q : ℂ)⁻¹) ^ 2 := by
  have hc : spinColors 3 = {0, 1 / 2} := by
    ext x
    simp only [spinColors, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have : n < 2 := by omega
      interval_cases n <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
  have h1 : balancedInt q 1 = 1 := by
    norm_num [balancedInt, Units.val_zpow_eq_zpow_val]
  have h2 : balancedInt q 2 = (q : ℂ) + (q : ℂ)⁻¹ := by
    norm_num [balancedInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val,
      show Int.sign 2 = 1 from rfl]
  have w0 : spinWeight q 0 = 1 := by norm_num [spinWeight, h1]
  have w1 : spinWeight q (1 / 2) = -((q : ℂ) + (q : ℂ)⁻¹) := by
    have e : ⌊(2 : ℚ) * (1 / 2)⌋ = 1 := by norm_num
    rw [spinWeight, e]
    norm_num [h2]
  rw [spinGlobalDimension, hc, Finset.sum_pair (by norm_num), w0, w1]
  ring

theorem spinGlobalDimension_two_three :
    (1 / 2 : ℚ) ∈ spinColors 3 ∧
      spinWeight (Units.mk0 (2 : ℂ) two_ne_zero) (1 / 2) = -5 / 2 ∧
        spinGlobalDimension (Units.mk0 (2 : ℂ) two_ne_zero) 3 = 29 / 4 ∧
          ¬ IsTuraevViroRoot 3 (Units.mk0 (2 : ℂ) two_ne_zero) := by
  have h2 : balancedInt (Units.mk0 (2 : ℂ) two_ne_zero) 2 = 2 + 2⁻¹ := by
    norm_num [balancedInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val,
      show Int.sign 2 = 1 from rfl]
  refine ⟨Finset.mem_image.2 ⟨1, by norm_num, by norm_num⟩, ?_, ?_,
    not_isTuraevViroRoot_two (by norm_num)⟩
  · have e : ⌊(2 : ℚ) * (1 / 2)⌋ = 1 := by norm_num
    rw [spinWeight, e]
    norm_num [h2]
  · rw [spinGlobalDimension_three_eq]
    norm_num

theorem spinGlobalDimension_turaevViroRoot_three :
    IsTuraevViroRoot 3 (turaevViroRoot 3) ∧ spinGlobalDimension (turaevViroRoot 3) 3 = 2 := by
  have hp : IsPrimitiveRoot ((turaevViroRoot 3 : ℂˣ) : ℂ) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hq : ((turaevViroRoot 3 : ℂˣ) : ℂ) ≠ 0 := hp.ne_zero (by norm_num)
  have hsum : ((turaevViroRoot 3 : ℂˣ) : ℂ) + ((turaevViroRoot 3 : ℂˣ) : ℂ)⁻¹ = -1 := by
    have h := hp.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add] at h
    field_simp
    linear_combination h
  refine ⟨?_, ?_⟩
  · unfold IsTuraevViroRoot
    rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]
    exact hp.pow_of_coprime 2 (by norm_num)
  · rw [spinGlobalDimension_three_eq, hsum]
    norm_num

end QuantumGroup.SpinWeightNonRootUnit
