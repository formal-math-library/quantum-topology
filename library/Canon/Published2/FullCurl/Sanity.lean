import Canon.Combinatorics.Young.Kappa
import Canon.Lemmas.Links2.FullCurl
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.Published2.FullCurl
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the framing factor and the framing operator

* The formula of Aiston and Morton in the parameters `x`, `v`, `s`, and the one with the number `κ`.
* One and two strands: a curl, and the squares of the two eigenvalues of a crossing.
* The two-dimensional representation of the braids on three strands, written out: the full twist is
  the scalar of the diagram `(2, 1)`.
* The operator on `h₁ ^ 2`, on which it is not a scalar.
-/

namespace Published2.FullCurl.Sanity

open YoungDiagram

variable {R : Type*} [CommRing R]

/-- In the parameters `x`, `v`, `s` of Aiston and Morton. -/
theorem framingFactor_units (x v s : Rˣ) (μ : YoungDiagram) :
    framingFactor ((x * v⁻¹ : Rˣ) : R) (x * s : Rˣ) (x * s⁻¹ : Rˣ) μ =
      (x ^ (μ.card ^ 2) * v ^ (-μ.card : ℤ) * s ^ (2 * μ.contentSum) : Rˣ) := by
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ μ.card.choose 2 + μ.contentSum by linarith [neg_contentSum_le_choose μ])
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ μ.card.choose 2 - μ.contentSum by linarith [contentSum_le_choose μ])
  have hc : μ.card ^ 2 = μ.card + (p + m) := by
    have h2 : μ.card.choose 2 * 2 = μ.card * (μ.card - 1) :=
      Nat.choose_two_right μ.card ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    have h3 : μ.card * (μ.card - 1) + μ.card = μ.card ^ 2 := by
      rcases μ.card with _ | n
      · rfl
      · simp only [Nat.add_sub_cancel]
        ring
    lia
  rw [framingFactor, hp, hm, Int.toNat_natCast, Int.toNat_natCast, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, hc,
    show 2 * μ.contentSum = (p : ℤ) - m by lia, zpow_sub, zpow_neg, zpow_natCast, zpow_natCast,
    zpow_natCast, pow_add, pow_add, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow]
  simp only [Units.val_mul]
  ring

/-- Twice the content sum is the number `κ`. -/
private theorem two_mul_contentSum (μ : YoungDiagram) : 2 * μ.contentSum = μ.kappa := by
  have h : ∀ x : ℕ × ℕ, x ∈ μ.cells ↔
      x.1 ∈ Finset.range (μ.colLen 0) ∧ x.2 ∈ Finset.range (μ.rowLen x.1) := by
    intro x
    rw [mem_cells, Finset.mem_range, Finset.mem_range, ← mem_iff_lt_rowLen, ← mem_iff_lt_colLen]
    exact ⟨fun hx => ⟨μ.up_left_mem le_rfl (Nat.zero_le _) hx, hx⟩, fun hx => hx.2⟩
  rw [contentSum, Finset.sum_finset_product _ _ (fun i => Finset.range (μ.rowLen i)) h,
    Finset.mul_sum, kappa]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction μ.rowLen i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- With `x = 1`, in the number `κ` of the diagram. -/
theorem framingFactor_kappa (v s : Rˣ) (μ : YoungDiagram) :
    framingFactor ((v⁻¹ : Rˣ) : R) s (s⁻¹ : Rˣ) μ = (v ^ (-μ.card : ℤ) * s ^ μ.kappa : Rˣ) := by
  have h := framingFactor_units 1 v s μ
  simpa only [one_mul, one_pow, two_mul_contentSum] using h

/-- One strand has a curl and no crossing. -/
theorem framingFactor_box (u a b : R) : framingFactor u a b (ofRowLens [1] (by decide)) = u := by
  have h1 : (ofRowLens [1] (by decide)).card = 1 := by decide
  have h2 : (ofRowLens [1] (by decide)).contentSum = 0 := by decide
  rw [framingFactor, h1, h2]
  simp

/-- Two strands: the full twist is the square of the crossing, which has the eigenvalues `a` and
`-b`. -/
theorem framingFactor_two (a b : R) :
    framingFactor 1 a b (ofRowLens [2] (by decide)) = a ^ 2 ∧
      framingFactor 1 a b (ofRowLens [1, 1] (by decide)) = (-b) ^ 2 := by
  have h1 : (ofRowLens [2] (by decide)).card = 2 := by decide
  have h2 : (ofRowLens [2] (by decide)).contentSum = 1 := by decide
  have h3 : (ofRowLens [1, 1] (by decide)).card = 2 := by decide
  have h4 : (ofRowLens [1, 1] (by decide)).contentSum = -1 := by decide
  rw [framingFactor, framingFactor, h1, h2, h3, h4]
  simp

/-- Three strands: for two matrices with the braid relation and the eigenvalues `a`, `-b`, the full
twist `(A B) ^ 3` is the scalar of the diagram `(2, 1)`. -/
theorem framingFactor_three (a b : R) :
    let A : Matrix (Fin 2) (Fin 2) R := !![a, a; 0, -b]
    let B : Matrix (Fin 2) (Fin 2) R := !![-b, 0; b, a]
    A * B * A = B * A * B ∧ (A - a • 1) * (A + b • 1) = 0 ∧ (B - a • 1) * (B + b • 1) = 0 ∧
      (A * B) ^ 3 = framingFactor 1 a b (ofRowLens [2, 1] (by decide)) • 1 := by
  have h1 : (ofRowLens [2, 1] (by decide)).card = 3 := by decide
  have h2 : (ofRowLens [2, 1] (by decide)).contentSum = 0 := by decide
  have h3 : framingFactor 1 a b (ofRowLens [2, 1] (by decide)) = a ^ 3 * b ^ 3 := by
    rw [framingFactor, h1, h2]
    simp [Nat.choose]
  rw [h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The operator on `h₁ ^ 2 = s₂ + s₁₁`, where `s₂ = h₂` and `s₁₁ = h₁ ^ 2 - h₂`. -/
theorem framingOperator_sq (u a b : R) :
    framingOperator u a b (MvPolynomial.X 0 ^ 2) =
      (u ^ 2 * a ^ 2) • MvPolynomial.X 1 +
        (u ^ 2 * b ^ 2) • (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) := by
  have h2 : SymmetricFunction.schur R (ofRowLens [2] (by decide)) = MvPolynomial.X 1 :=
    SymmetricFunction.SmallDiagrams.schur_row_eq_X R SymmetricFunction.TwoBoxes.row_values.1
      SymmetricFunction.TwoBoxes.row_values.2.1
  have h11 := SymmetricFunction.TwoBoxes.schur_column R
  have h : MvPolynomial.X 0 ^ 2 = SymmetricFunction.schur R (ofRowLens [2] (by decide)) +
      SymmetricFunction.schur R (ofRowLens [1, 1] (by decide)) := by
    rw [h2, h11]
    ring
  have c1 : (ofRowLens [2] (by decide)).card = 2 := by decide
  have c2 : (ofRowLens [2] (by decide)).contentSum = 1 := by decide
  have c3 : (ofRowLens [1, 1] (by decide)).card = 2 := by decide
  have c4 : (ofRowLens [1, 1] (by decide)).contentSum = -1 := by decide
  rw [h, map_add, framingOperator_schur, framingOperator_schur, ← h, h2, h11, framingFactor,
    framingFactor, c1, c2, c3, c4]
  simp [sq]

end Published2.FullCurl.Sanity
