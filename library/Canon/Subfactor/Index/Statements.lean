import Canon.Subfactor.Index

/-!
# Statements on the values of the Jones index
-/

open scoped ENNReal

namespace VonNeumannAlgebra

universe u

/-- **Jones' index theorem** (restriction below `4`). For an inclusion `N ≤ M` of factors of
type II₁, an index `[M : N] < 4` equals `4 cos² (π / n)` for some integer `n ≥ 3`.

Catalogue: qt-thm-jones-index-theorem-2
First proved or stated (we believe): Jones (1983), Index for subfactors. -/
theorem jonesIndex_eq_four_mul_cos_sq_of_lt_four {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : jonesIndex N M < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ jonesIndex N M = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) := sorry

/-- **Jones' index theorem** (restriction and realisation). (1) An index below `4` of an
inclusion of factors of type II₁ is of the form `4 cos² (π / n)`, `n ≥ 3`. (2) Each of these
numbers is the index of some inclusion of factors of type II₁. (3) So is every `r` in `[4, ∞]`.
Some finite index is not an integer, the set of all indices is
`{4 cos² (π / n) : n ≥ 3} ∪ [4, ∞]`, and its part in `[1, 4)` is the countable set
`{4 cos² (π / n) : n ≥ 3}`.

Catalogue: qt-thm-jones-index-theorem
First proved or stated (we believe): Jones (1983), Index for subfactors. -/
theorem jonesIndex_values :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (N M : VonNeumannAlgebra H), N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M →
        jonesIndex N M < 4 →
        ∃ n : ℕ, 3 ≤ n ∧ jonesIndex N M = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2)) ∧
      (∀ n : ℕ, 3 ≤ n →
        ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
          N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
            jonesIndex N M = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2)) ∧
      (∀ r : ℝ≥0∞, 4 ≤ r →
        ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
          N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M = r) ∧
      (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
          N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ ∧
            ∀ k : ℕ, jonesIndex N M ≠ k) ∧
      {r : ℝ≥0∞ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
          N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M = r} =
        {r : ℝ≥0∞ | ∃ n : ℕ, 3 ≤ n ∧ r = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2)} ∪
          Set.Ici 4 ∧
      ({r : ℝ≥0∞ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
          N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M = r} ∩ Set.Ico 1 4 =
        {r : ℝ≥0∞ | ∃ n : ℕ, 3 ≤ n ∧ r = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2)} ∧
        {r : ℝ≥0∞ | ∃ n : ℕ, 3 ≤ n ∧
          r = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2)}.Countable) := sorry

end VonNeumannAlgebra
