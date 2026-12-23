import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Mathlib.Data.Complex.Basic

namespace PSubmoduleWidening.FiltrationPk

open Polynomial QuantumSl2

/-- The instance: at `v = i` in `ℂ`, `P_k = 0` for every `k ≥ 2`, since every generator
`P̃_n'` with `n ≥ 2` is `0` (its `{n}!` has the factor `{2} = i² - i⁻² = 0`). -/
theorem pFiltration_I_eq_bot (k : ℕ) (hk : 2 ≤ k) :
    pFiltration (Units.mk0 Complex.I Complex.I_ne_zero) k = ⊥ := by
  have hz : ∀ n : ℕ, 2 ≤ n → habiroPTilde (Units.mk0 Complex.I Complex.I_ne_zero) n = 0 := by
    intro n hn
    have h0 : balancedFallingProd (Units.mk0 Complex.I Complex.I_ne_zero) (n : ℤ) n = 0 := by
      refine Finset.prod_eq_zero (i := n - 2) (Finset.mem_range.2 (by omega)) ?_
      rw [show (n : ℤ) - ((n - 2 : ℕ) : ℤ) = 2 by omega]
      simp [balancedNum, zpow_neg]
    rw [habiroPTilde, habiroPPrime, h0, inv_zero, C_0, zero_mul, mul_zero]
  rw [pFiltration, Submodule.span_eq_bot]
  rintro _ ⟨n, hn, rfl⟩
  exact hz n (le_trans hk hn)

/-- At the same instance the step before is not `0`: `P_1` contains `P̃_1' ≠ 0`. -/
theorem pFiltration_I_one_ne_bot :
    pFiltration (Units.mk0 Complex.I Complex.I_ne_zero) 1 ≠ ⊥ := by
  have h1 : balancedFallingProd (Units.mk0 Complex.I Complex.I_ne_zero) ((1 : ℕ) : ℤ) 1 ≠ 0 := by
    simp [balancedFallingProd, balancedNum, sub_eq_add_neg, ← two_mul]
  have hne : habiroPTilde (Units.mk0 Complex.I Complex.I_ne_zero) 1 ≠ 0 := by
    rw [habiroPTilde, habiroPPrime]
    refine mul_ne_zero (C_ne_zero.2 (inv_ne_zero (pow_ne_zero _ Complex.I_ne_zero))) ?_
    exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero h1))
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
  intro h
  have hm : habiroPTilde (Units.mk0 Complex.I Complex.I_ne_zero) 1 ∈
      pFiltration (Units.mk0 Complex.I Complex.I_ne_zero) 1 :=
    Submodule.subset_span ⟨1, Set.self_mem_Ici, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  exact hne hm

/-- The source's assumption, as we formalise it, fails in Lean at `v = i` in `ℂ`: `v^{2i} = 1` for `i = 2`, whereas the
source's `v ∈ ℚ(v)` has `v^{2i} ≠ 1` for every `i ≥ 1`. -/
theorem not_regime_I :
    ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ (2 * 2) = 1 := by
  simp

end PSubmoduleWidening.FiltrationPk
