import Canon.RingTheory.ClusterAlgebra.MatrixType
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace MatrixTypeRegime

open Matrix ClusterAlgebra

/-- A label whose Cartan matrix is symmetric is simply laced: the matrices of `B_n`, `C_n`, `F₄`,
`G₂` are not symmetric (a `-2` or `-3` faces a `-1`), those of `A_n`, `D_n`, `E₆`, `E₇`, `E₈` are
simply laced.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem clusterDynkinType_isSimplyLaced_of_isSymm (τ : CartanMatrix.ClusterDynkinType)
    (h : τ.cartanMatrix.2.IsSymm) : τ.cartanMatrix.2.IsSimplyLaced := by
  cases τ with
  | A n hn => exact CartanMatrix.isSimplyLaced_A n
  | D n hn => exact CartanMatrix.isSimplyLaced_D n
  | E₆ => exact CartanMatrix.isSimplyLaced_E₆
  | E₇ => exact CartanMatrix.isSimplyLaced_E₇
  | E₈ => exact CartanMatrix.isSimplyLaced_E₈
  | B n hn =>
    exfalso
    replace h : (CartanMatrix.C n).IsSymm := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have key := congrFun (congrFun h ⟨m, by omega⟩) ⟨m + 1, by omega⟩
    simp [CartanMatrix.C, Fin.ext_iff] at key
    omega
  | C n hn =>
    exfalso
    replace h : (CartanMatrix.B n).IsSymm := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have key := congrFun (congrFun h ⟨m + 1, by omega⟩) ⟨m + 2, by omega⟩
    simp [CartanMatrix.B, Fin.ext_iff] at key
  | F₄ =>
    exfalso
    replace h : CartanMatrix.F₄.IsSymm := h
    have key := congrFun (congrFun h 1) 2
    revert key
    decide
  | G₂ =>
    exfalso
    replace h : CartanMatrix.G₂.IsSymm := h
    have key := congrFun (congrFun h 0) 1
    revert key
    decide

/-- Off FG's regime `x₁ ∈ F*` the first step of `rankTwoXAux` divides by `0` and returns the
fallback `0`; with `x₂ ≠ -1` the relation `x₁ x₃ = (1 + x₂)^b` of that step holds exactly on
the regime, where `x₃` is the printed `(1 + x₂)^b / x₁`.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem rankTwoXAux_one_regime {F : Type*} [Field F] (b c : ℕ) (x₁ x₂ : F) (h₂ : x₂ ≠ -1) :
    rankTwoXAux b c (0 : F) x₂ 1 = (x₂, 0) ∧
      (x₁ * (rankTwoXAux b c x₁ x₂ 1).2 = (1 + x₂) ^ b ↔ x₁ ≠ 0) := by
  have hs : ∀ y₁ : F, rankTwoXAux b c y₁ x₂ 1 = (x₂, (1 + x₂) ^ b / y₁) := by
    intro y₁
    simp [rankTwoXAux]
  have hp : (1 + x₂) ^ b ≠ 0 := pow_ne_zero _ fun h => h₂ (by linear_combination h)
  refine ⟨by rw [hs, div_zero], ?_⟩
  rw [hs]
  by_cases hx : x₁ = 0
  · subst hx
    simp only [zero_mul, ne_eq, not_true_eq_false, iff_false]
    exact fun h => hp h.symm
  · simp only [hx, ne_eq, not_false_eq_true, iff_true]
    field_simp

/-- Off FG's regime `x₁, x₂ ∈ F*` the sequence
`rankTwoXSequence` takes the division fallback `0` at `m = 3` (when `x₁ = 0`) and at `m = 0`
(when `x₂ = 0`); with `x₁, x₂ ≠ -1` the relations (59) at `m = 2` (exponent `b`) and `m = 1`
(exponent `c`) hold exactly when `x₁ ≠ 0`, resp. `x₂ ≠ 0`.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem rankTwoXSequence_regime {F : Type*} [Field F] (b c : ℕ) (x₁ x₂ : F) (h₁ : x₁ ≠ -1)
    (h₂ : x₂ ≠ -1) :
    rankTwoXSequence b c (0 : F) x₂ 3 = 0 ∧ rankTwoXSequence b c x₁ (0 : F) 0 = 0 ∧
      (rankTwoXSequence b c x₁ x₂ 1 * rankTwoXSequence b c x₁ x₂ 3 =
        (1 + rankTwoXSequence b c x₁ x₂ 2) ^ b ↔ x₁ ≠ 0) ∧
      (rankTwoXSequence b c x₁ x₂ 0 * rankTwoXSequence b c x₁ x₂ 2 =
        (1 + rankTwoXSequence b c x₁ x₂ 1) ^ c ↔ x₂ ≠ 0) := by
  have e1 : ∀ y₁ y₂ : F, rankTwoXSequence b c y₁ y₂ 1 = y₁ := by
    intro y₁ y₂
    norm_num [rankTwoXSequence, rankTwoXAux]
  have e2 : ∀ y₁ y₂ : F, rankTwoXSequence b c y₁ y₂ 2 = y₂ := by
    intro y₁ y₂
    norm_num [rankTwoXSequence, rankTwoXAux]
  have e3 : ∀ y₁ y₂ : F, rankTwoXSequence b c y₁ y₂ 3 = (1 + y₂) ^ b / y₁ := by
    intro y₁ y₂
    norm_num [rankTwoXSequence]
    rw [show Int.toNat 2 = 2 from rfl]
    simp [rankTwoXAux]
  have e0 : ∀ y₁ y₂ : F, rankTwoXSequence b c y₁ y₂ 0 = (1 + y₁) ^ c / y₂ := by
    intro y₁ y₂
    norm_num [rankTwoXSequence]
    rw [show Int.toNat 2 = 2 from rfl]
    simp [rankTwoXAux]
  have hp₁ : (1 + x₁) ^ c ≠ 0 := pow_ne_zero _ fun h => h₁ (by linear_combination h)
  have hp₂ : (1 + x₂) ^ b ≠ 0 := pow_ne_zero _ fun h => h₂ (by linear_combination h)
  refine ⟨by rw [e3, div_zero], by rw [e0, div_zero], ?_, ?_⟩
  · rw [e1, e2, e3]
    by_cases hx : x₁ = 0
    · subst hx
      simp only [zero_mul, ne_eq, not_true_eq_false, iff_false]
      exact fun h => hp₂ h.symm
    · simp only [hx, ne_eq, not_false_eq_true, iff_true]
      field_simp
  · rw [e0, e1, e2]
    by_cases hx : x₂ = 0
    · subst hx
      simp only [mul_zero, ne_eq, not_true_eq_false, iff_false]
      exact fun h => hp₁ h.symm
    · simp only [hx, ne_eq, not_false_eq_true, iff_true]
      field_simp

end MatrixTypeRegime
