import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The weights along the initial chain of a principal graph

Along the initial chain of a principal graph with eigenvalue `δ > 2` the weights satisfy
`c 0 = 1`, `c 1 = δ` and `c (j + 2) = δ c (j + 1) - c j`. They increase, their ratios decrease,
and below the Haagerup index `(5 + √13) / 2` they leave little room above the chain.
-/

namespace Canon.Subfactor.IndexGap

variable {c : ℕ → ℝ} {δ : ℝ}

/-- The chain recursion with `δ > 2`. -/
structure IsChainWeight (c : ℕ → ℝ) (δ : ℝ) : Prop where
  two_lt : 2 < δ
  zero : c 0 = 1
  one : c 1 = δ
  succ_succ : ∀ j, c (j + 2) = δ * c (j + 1) - c j

namespace IsChainWeight

variable (h : IsChainWeight c δ)
include h

/-- The chain weights are at least one and increase by at least `δ - 2`. -/
theorem pos_and_lt_succ (j : ℕ) : 1 ≤ c j ∧ c j + (δ - 2) ≤ c (j + 1) := by
  induction j with
  | zero =>
    rw [h.zero, h.one]
    exact ⟨le_rfl, by linarith [h.two_lt]⟩
  | succ j ih =>
    have := h.two_lt
    refine ⟨by linarith, ?_⟩
    rw [h.succ_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 this.le) (show (0 : ℝ) ≤ c (j + 1) - 1 by linarith)]

/-- The chain weights are at least one. -/
theorem one_le (j : ℕ) : 1 ≤ c j := (h.pos_and_lt_succ j).1

/-- The chain weights are positive. -/
theorem pos (j : ℕ) : 0 < c j := lt_of_lt_of_le one_pos (h.one_le j)

/-- The chain weights increase. -/
theorem lt_succ (j : ℕ) : c j < c (j + 1) := by
  linarith [(h.pos_and_lt_succ j).2, h.two_lt]

/-- The third chain weight. -/
theorem two : c 2 = δ ^ 2 - 1 := by
  rw [h.succ_succ, h.one, h.zero]; ring

/-- The fourth chain weight. -/
theorem three : c 3 = δ * (δ ^ 2 - 2) := by
  rw [h.succ_succ, h.two, h.one]; ring

/-- The fifth chain weight. -/
theorem four : c 4 = δ ^ 4 - 3 * δ ^ 2 + 1 := by
  rw [h.succ_succ, h.three, h.two]; ring

/-- Cassini's identity. -/
theorem sq_succ (j : ℕ) : c (j + 1) ^ 2 = 1 + c (j + 2) * c j := by
  induction j with
  | zero => rw [h.one, h.two, h.zero]; ring
  | succ j ih =>
    linear_combination ih + c (j + 2) * h.succ_succ j - c (j + 1) * h.succ_succ (j + 1)

/-- Two steps along the chain gain more than `δ`. -/
theorem gap (j : ℕ) : δ < c (j + 2) - c j := by
  induction j with
  | zero => rw [h.two, h.zero]; nlinarith [h.two_lt]
  | succ j ih =>
    have := h.two_lt
    have h2 : 0 ≤ (δ - 2) * c (j + 1) :=
      mul_nonneg (by linarith) (h.pos _).le
    have h3 : 0 ≤ (δ - 2) * c (j + 2) :=
      mul_nonneg (by linarith) (h.pos _).le
    have h4 := h.succ_succ (j + 1)
    have h5 := h.succ_succ j
    have h6 := h.lt_succ (j + 1)
    show δ < c (j + 3) - c (j + 1)
    linarith

/-- An end at a branch leaves more than the eigenvalue to the other vertex. -/
theorem leaf_gap (j : ℕ) : δ < δ * c (j + 2) - 2 * c (j + 1) := by
  linarith [h.gap (j + 1), h.succ_succ (j + 1)]

/-- A bound on the ratio of consecutive weights holds further up the chain. -/
theorem ratio_le {k j : ℕ} (hkj : k ≤ j) {A B : ℝ} (hB : 0 ≤ B)
    (hk : B * c (k + 1) ≤ A * c k) : B * c (j + 1) ≤ A * c j := by
  induction j, hkj using Nat.le_induction with
  | base => exact hk
  | succ j _ ih =>
    have h1 := h.sq_succ j
    have h2 := h.pos j
    have h3 := h.pos (j + 1)
    nlinarith [mul_le_mul_of_nonneg_left ih h3.le]

/-- A bound on the ratio of consecutive chain weights. -/
theorem delta_mul_le (j : ℕ) : δ * c (j + 2) ≤ (δ ^ 2 - 1) * c (j + 1) :=
  h.ratio_le (show 1 ≤ j + 1 by omega) (by linarith [h.two_lt]) (by rw [h.one, h.two]; linarith)

end IsChainWeight

/-- Below the Haagerup index `x² - 5x + 3 < 0` above `4`. -/
theorem quadratic_neg {x : ℝ} (h4 : 4 < x) (hx : x < (5 + √13) / 2) : x ^ 2 - 5 * x + 3 < 0 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg 13]

/-- A decimal bound below the Haagerup index. -/
theorem index_lt {x : ℝ} (h4 : 4 < x) (hx : x < (5 + √13) / 2) : x < 4303 / 1000 := by
  nlinarith [quadratic_neg h4 hx]

/-- A decimal bound on the eigenvalue below the Haagerup index. -/
theorem delta_lt {δ : ℝ} (hx : δ ^ 2 < 4303 / 1000) : δ < 2075 / 1000 := by
  nlinarith

end Canon.Subfactor.IndexGap
