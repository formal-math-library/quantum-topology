import Canon.Published3.SymmetricFunction.CoLegSum
import Canon.SymmetricFunction.ModifiedMacdonald
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Tests of the number `n(λ)` of a partition

* the formulas by the lengths of the rows, by the lengths of the columns and by the legs;
* the number is zero exactly for the partitions with at most one part;
* values for a row, a column and a hook, and the effect of the transposition;
* it is the exponent of `t` in the normalisation of the modified Macdonald functions.
-/

namespace Published3

variable (μ : YoungDiagram)

/-- A sum over the boxes is a sum over the columns. -/
theorem sum_cells_eq_sum_col (f : ℕ × ℕ → ℕ) :
    ∑ b ∈ μ.cells, f b =
      ∑ j ∈ Finset.range (μ.rowLen 0), ∑ i ∈ Finset.range (μ.colLen j), f (i, j) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun b _ => ⟨b.2, b.1⟩) (fun c _ => (c.2, c.1)) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    have hb' : (b.1, b.2) ∈ μ := (YoungDiagram.mem_cells b).1 hb
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (YoungDiagram.mem_iff_lt_rowLen.1
      (μ.up_left_mem (Nat.zero_le _) le_rfl hb')),
      Finset.mem_range.2 (YoungDiagram.mem_iff_lt_colLen.1 hb')⟩
  · intro c hc
    exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2
      (Finset.mem_range.1 (Finset.mem_sigma.1 hc).2))
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

/-- A sum over the boxes is a sum over the rows. -/
theorem sum_cells_eq_sum_row (f : ℕ × ℕ → ℕ) :
    ∑ b ∈ μ.cells, f b =
      ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.range (μ.rowLen i), f (i, j) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun b _ => ⟨b.1, b.2⟩) (fun c _ => (c.1, c.2)) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    have hb' : (b.1, b.2) ∈ μ := (YoungDiagram.mem_cells b).1 hb
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (YoungDiagram.mem_iff_lt_colLen.1
      (μ.up_left_mem le_rfl (Nat.zero_le _) hb')),
      Finset.mem_range.2 (YoungDiagram.mem_iff_lt_rowLen.1 hb')⟩
  · intro c hc
    exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2
      (Finset.mem_range.1 (Finset.mem_sigma.1 hc).2))
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

/-- Property. The number is `∑ i μ_i`, with the parts numbered from `0`. -/
theorem coLegSum_eq_sum_rowLen :
    coLegSum μ = ∑ i ∈ Finset.range (μ.colLen 0), i * μ.rowLen i := by
  rw [coLegSum, sum_cells_eq_sum_row]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_comm]

/-- Property. The number is the sum of the binomial coefficients of the lengths of the columns
over `2`. -/
theorem coLegSum_eq_sum_choose :
    coLegSum μ = ∑ j ∈ Finset.range (μ.rowLen 0), (μ.colLen j).choose 2 := by
  rw [coLegSum, sum_cells_eq_sum_col]
  exact Finset.sum_congr rfl fun j _ =>
    (Finset.sum_range_id _).trans (Nat.choose_two_right _).symm

/-- Property. The number is the sum of the legs: of the boxes below each box in its column. -/
theorem coLegSum_eq_sum_leg :
    coLegSum μ = ∑ b ∈ μ.cells, (μ.colLen b.2 - 1 - b.1) := by
  rw [coLegSum, sum_cells_eq_sum_col, sum_cells_eq_sum_col]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_range_reflect (fun i => i) _).symm

/-- Property. The number is zero exactly when the partition has at most one part. -/
theorem coLegSum_eq_zero_iff : coLegSum μ = 0 ↔ μ.colLen 0 ≤ 1 := by
  rw [coLegSum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_contra hc
    exact one_ne_zero (h (1, 0) ((YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hc))))
  · intro h b hb
    have hb' : (b.1, b.2) ∈ μ := (YoungDiagram.mem_cells b).1 hb
    have := YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) hb')
    omega

/-- Value. The numbers of the partitions `(3)`, `(2, 1)`, `(1, 1, 1)` and `(3, 2, 2)`. -/
theorem coLegSum_values :
    coLegSum (YoungDiagram.ofRowLens [3] (by decide)) = 0 ∧
      coLegSum (YoungDiagram.ofRowLens [2, 1] (by decide)) = 1 ∧
      coLegSum (YoungDiagram.ofRowLens [1, 1, 1] (by decide)) = 3 ∧
      coLegSum (YoungDiagram.ofRowLens [3, 2, 2] (by decide)) = 6 := by
  decide

/-- Non-example. The number is not the sum of the column numbers of the boxes, which is that of the
transposed diagram: they differ for the partition `(2)`. -/
theorem coLegSum_transpose_ne :
    coLegSum (YoungDiagram.ofRowLens [2] (by decide)).transpose ≠
      coLegSum (YoungDiagram.ofRowLens [2] (by decide)) := by
  decide

/-- Property. The number is the exponent of `t` in the normalisation of the modified Macdonald
functions. -/
theorem isModifiedMacdonald_iff {K : Type*} [Field K] [CharZero K] (q t : K)
    (H : MvPolynomial ℕ K) :
    SymmetricFunction.IsModifiedMacdonald q t μ H ↔
      ∃ P, SymmetricFunction.IsMacdonaldFunction q t⁻¹ μ P ∧
        H = (t ^ coLegSum μ * SymmetricFunction.integralFormFactor q t⁻¹ μ) •
          SymmetricFunction.powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) P :=
  Iff.rfl

end Published3
