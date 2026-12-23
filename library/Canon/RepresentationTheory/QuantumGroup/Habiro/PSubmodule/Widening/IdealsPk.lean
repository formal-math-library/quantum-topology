import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Mathlib.Algebra.Field.ZMod

namespace PSubmoduleWidening.IdealsPk

open Polynomial QuantumSl2

/-- `5` is prime, so that `ZMod 5` is a field. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The instance: over `ZMod 5` with `v = 2`, `P_k = 0` for every `k ≥ 2`, since every
generator `P̃_n'` with `n ≥ 2` is `0` (its `{n}!` has the factor `{2} = v² - v⁻² = 4 - 4 = 0`). -/
theorem pFiltration_zmod_five_eq_bot (k : ℕ) (hk : 2 ≤ k) :
    pFiltration (Units.mk0 (2 : ZMod 5) (by decide)) k = ⊥ := by
  have h2 : balancedNum (Units.mk0 (2 : ZMod 5) (by decide)) 2 = 0 := by
    simp only [balancedNum, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
    rw [sub_eq_zero]
    exact eq_inv_of_mul_eq_one_left (by decide)
  have hz : ∀ n : ℕ, 2 ≤ n → habiroPTilde (Units.mk0 (2 : ZMod 5) (by decide)) n = 0 := by
    intro n hn
    have h0 : balancedFallingProd (Units.mk0 (2 : ZMod 5) (by decide)) (n : ℤ) n = 0 := by
      refine Finset.prod_eq_zero (i := n - 2) (Finset.mem_range.2 (by omega)) ?_
      rw [show (n : ℤ) - ((n - 2 : ℕ) : ℤ) = 2 by omega]
      exact h2
    rw [habiroPTilde, habiroPPrime, h0, inv_zero, C_0, zero_mul, mul_zero]
  rw [pFiltration, Submodule.span_eq_bot]
  rintro _ ⟨n, hn, rfl⟩
  exact hz n (le_trans hk hn)

/-- At the same instance the step before is not `0`: `P_1` contains
`P̃_1' = P_1 / (v - v⁻¹) ≠ 0`, where `v - v⁻¹ = 2 - 3 ≠ 0`. -/
theorem pFiltration_zmod_five_one_ne_bot :
    pFiltration (Units.mk0 (2 : ZMod 5) (by decide)) 1 ≠ ⊥ := by
  have h1 : balancedFallingProd (Units.mk0 (2 : ZMod 5) (by decide)) ((1 : ℕ) : ℤ) 1 ≠ 0 := by
    simp only [balancedFallingProd, Finset.prod_range_one, balancedNum, Nat.cast_one,
      CharP.cast_eq_zero, sub_zero, zpow_neg, Units.val_inv_eq_inv_val,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_one]
    rw [Ne, sub_eq_zero]
    intro h
    have h' : (2 : ZMod 5) * 2 = 1 := by
      nth_rewrite 2 [h]
      exact mul_inv_cancel₀ (by decide)
    exact absurd h' (by decide)
  have hne : habiroPTilde (Units.mk0 (2 : ZMod 5) (by decide)) 1 ≠ 0 := by
    rw [habiroPTilde, habiroPPrime]
    refine mul_ne_zero (C_ne_zero.2 (inv_ne_zero (pow_ne_zero _ (by decide)))) ?_
    exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero h1))
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
  intro h
  have hm : habiroPTilde (Units.mk0 (2 : ZMod 5) (by decide)) 1 ∈
      pFiltration (Units.mk0 (2 : ZMod 5) (by decide)) 1 :=
    Submodule.subset_span ⟨1, Set.self_mem_Ici, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  exact hne hm

/-- The source's assumption, as we formalise it, fails in Lean over `ZMod 5` with `v = 2`: `v^{2i} = 1` for `i = 2`, whereas
the source's `v ∈ ℚ(v)` has `v^{2i} ≠ 1` for every `i ≥ 1`. -/
theorem not_regime_zmod_five :
    ((Units.mk0 (2 : ZMod 5) (by decide) : (ZMod 5)ˣ) : ZMod 5) ^ (2 * 2) = 1 := by
  decide

end PSubmoduleWidening.IdealsPk
