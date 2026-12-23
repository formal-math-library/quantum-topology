import Canon.FusionRules.SmallRank
import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight
import Canon.Published3.PrincipalGraph.SuTwoFive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the principal graph of quantum `SU(2)` at level five

* The table of the edges (`adj_eq`), and the levels: the vertices are at the distances
  `0, 1, 2, 2, 3, 3` from the base vertex (`walks`).
* The graph is the fusion graph of the three-dimensional representation: the two kinds of vertices
  are labelled by the simple objects of the integer-spin part of `SU(2)` at level five, and the
  edges count fusion with this representation (`adj_eq_fusion`).
* The index is the one of the source: the weights of the vertices are quantum dimensions at a
  fourteenth root of unity (`isPerronFrobeniusWeight`), and the square of the eigenvalue is a root
  above `5` of the polynomial `x³ - 6 x² + 5 x - 1` (`index_eq`).
-/

namespace Published3.SuTwoFiveSanity

/-- The table of the edges. -/
theorem adj_eq : suTwoFiveGraph.base = 0 ∧ suTwoFiveGraph.adj =
    ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1], ![0, 1, 0, 0, 0, 1],
      ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0]] := by
  decide +kernel

/-- Walks of length `k` from the base vertex end at the vertices whose distance from it is `k`, or
smaller than `k` by an even number. -/
theorem walks : ∀ (k : Fin 8) (v : Fin 6),
    (Matrix.of suTwoFiveGraph.adj ^ k.val) suTwoFiveGraph.base v ≠ 0 ↔
      ∃ j : Fin 4, k.val = ![0, 1, 2, 2, 3, 3] v + 2 * j.val := by
  decide +kernel

/-- Label the vertices `0`, `3`, `2`, at an even distance from the base, and the vertices `4`, `5`,
`1`, at an odd distance, by the simple objects `1`, `α`, `β` of the integer-spin part of `SU(2)` at
level five, where `β` has dimension three for `SU(2)`.  Then the edges from the even vertex `i` to
the odd vertex `j` count the copies of `j` in `i ⊗ β`, and all edges join an even vertex to an odd
one. -/
theorem adj_eq_fusion : ∀ i j : Fin 3,
    suTwoFiveGraph.adj (![0, 3, 2] i) (![4, 5, 1] j) = FusionRules.a15Half i 2 j ∧
      suTwoFiveGraph.adj (![0, 3, 2] i) (![0, 3, 2] j) = 0 ∧
      suTwoFiveGraph.adj (![4, 5, 1] i) (![4, 5, 1] j) = 0 := by
  decide +kernel

/-- The quantum dimension `[n] = sin (n π / 7) / sin (π / 7)` of the representation of dimension
`n` of `SU(2)` at level five. -/
noncomputable def quantumDim (n : ℝ) : ℝ :=
  Real.sin (n * (Real.pi / 7)) / Real.sin (Real.pi / 7)

/-- Fusion with the three-dimensional representation, for the dimensions. -/
theorem quantumDim_three_mul (n : ℝ) :
    quantumDim 3 * quantumDim n = quantumDim (n - 2) + quantumDim n + quantumDim (n + 2) := by
  have h0 : Real.sin (Real.pi / 7) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have h1 := Real.sin_three_mul (Real.pi / 7)
  have h2 := Real.cos_two_mul' (Real.pi / 7)
  have h3 := Real.sin_sq_add_cos_sq (Real.pi / 7)
  unfold quantumDim
  rw [sub_mul, add_mul, Real.sin_sub, Real.sin_add, h1, h2]
  generalize Real.sin (n * (Real.pi / 7)) = t
  field_simp
  linear_combination (-2 * t) * h3

/-- The weights of the vertices are the quantum dimensions of the representations of dimensions
`1`, `3`, `3`, `5`, `1`, `5`, and the eigenvalue is the one of the representation of dimension
three. -/
theorem isPerronFrobeniusWeight :
    IsPerronFrobeniusWeight suTwoFiveGraph (quantumDim 3)
      fun v => quantumDim (![1, 3, 3, 5, 1, 5] v) := by
  have hpi := Real.pi_pos
  have h0 (n : ℝ) (h : 0 < n) (h' : n < 7) : 0 < Real.sin (n * (Real.pi / 7)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hd (n : ℝ) (h : 0 < n) (h' : n < 7) : 0 < quantumDim n :=
    div_pos (h0 n h h') (by simpa using h0 1 (by norm_num) (by norm_num))
  have h1 : quantumDim 1 = 1 := by
    rw [quantumDim, one_mul]
    exact div_self (by simpa using (h0 1 (by norm_num) (by norm_num)).ne')
  refine ⟨h1, fun v => ?_, fun v => ?_⟩
  · fin_cases v <;> exact hd _ (by norm_num) (by norm_num)
  · have h7 : quantumDim 7 = 0 := by
      rw [quantumDim, mul_div_cancel₀ _ (by norm_num : (7 : ℝ) ≠ 0), Real.sin_pi, zero_div]
    have e3 := quantumDim_three_mul 3
    have e5 := quantumDim_three_mul 5
    norm_num [h1, h7] at e3 e5
    rw [adj_eq.2]
    fin_cases v <;> simp [Fin.sum_univ_six, h1] <;> linarith

/-- The square of the eigenvalue, which is the index, is the root above `5` of the polynomial of the
source. -/
theorem index_eq {β : ℝ} {μ : Fin 6 → ℝ} (h : IsPerronFrobeniusWeight suTwoFiveGraph β μ) :
    (β ^ 2) ^ 3 - 6 * (β ^ 2) ^ 2 + 5 * β ^ 2 - 1 = 0 ∧ 5 < β ^ 2 := by
  obtain ⟨h0, hpos, h⟩ := h
  rw [adj_eq.1] at h0
  rw [adj_eq.2] at h
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have e4 := h 4
  have e5 := h 5
  simp only [Fin.sum_univ_six] at e0 e1 e2 e3 e4 e5
  simp [h0] at e0 e1 e2 e3 e4 e5
  rw [e0] at e1 e2 e3
  have hβ : 0 < β := e0 ▸ hpos 1
  have h5 : 0 < β ^ 2 - 1 := by nlinarith [mul_pos hβ (hpos 5)]
  have h3 : β ^ 2 * μ 3 = 2 * β ^ 2 - 1 := by linear_combination -β * e3 - e5 + e1
  have h2 : (β ^ 2 - 1) * μ 2 = 2 * β ^ 2 - 1 := by
    linear_combination -β * e2 - e5 + e1 - e4
  have key : (β ^ 2) ^ 3 - 6 * (β ^ 2) ^ 2 + 5 * β ^ 2 - 1 = 0 := by
    linear_combination (β ^ 2 - 1) * h3 + β ^ 2 * h2 - β ^ 2 * (β ^ 2 - 1) * e1
  refine ⟨key, ?_⟩
  by_contra hlt
  nlinarith [mul_nonneg (mul_pos (pow_pos hβ 2) h5).le (sub_nonneg.2 (not_lt.1 hlt))]

end Published3.SuTwoFiveSanity
