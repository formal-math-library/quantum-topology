import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The reduced sum of the knot `7₃`

Over `0 ≤ a ≤ b < N` and `0 ≤ c, d` with `c + d ≤ b` the terms
`(q)_b² / ((q)_a (q)_c (q)_d) q ^ E` at `q = exp (2π i / N)`, with
`2 E = a² - 2ab - 2b² + 4bc + 2bd - c² - 2cd + N (a + 2b - 3c - 2d) - a - 2b + 3c + 2d`.

## Main definitions

* `VolumeConjecture.Expansion.SevenThree.braidWord`: the word.
* `VolumeConjecture.Expansion.SevenThree.sumData`: the data of the sum, in the indices
  `(a, b, c, d)`.

## Main results

* `VolumeConjecture.Expansion.SevenThree.mem_indices`: its range.
* `VolumeConjecture.Expansion.SevenThree.summand_eq`: its summand.
-/

noncomputable section

open Canon Canon.QuantumDilog

namespace VolumeConjecture.Expansion.SevenThree

/-- A word whose closure is `7₃` up to mirror image and reversal. -/
def braidWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (0, true), (0, true), (1, true), (0, false), (1, true)]

/-- The data of the sum, in the indices `(a, b, c, d)`.  The last two symbols have exponent `0`
and only cut the range. -/
def sumData : DilogData 4 where
  numTerms := 6
  term :=
    ![⟨2, ![0, 1, 0, 0], 0, 0⟩, ⟨-1, ![1, 0, 0, 0], 0, 0⟩, ⟨-1, ![0, 0, 1, 0], 0, 0⟩,
      ⟨-1, ![0, 0, 0, 1], 0, 0⟩, ⟨0, ![-1, 1, 0, 0], 0, 0⟩, ⟨0, ![0, 1, -1, -1], 0, 0⟩]
  quad := ![![1/2, -1, 0, 0], ![0, -1, 2, 1], ![0, 0, -1/2, -1], ![0, 0, 0, 0]]
  linN := ![1/2, 1, -3/2, -1]
  lin := ![-1/2, -1, 3/2, 1]

/-- The range is `0 ≤ a ≤ b < N`, `0 ≤ c, d` and `c + d ≤ b`. -/
theorem mem_indices {N : ℕ} {k : Fin 4 → ℤ} :
    k ∈ sumData.indices N ↔
      0 ≤ k 0 ∧ k 0 ≤ k 1 ∧ 0 ≤ k 2 ∧ 0 ≤ k 3 ∧ k 2 + k 3 ≤ k 1 ∧ k 1 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq (N : ℕ) (a b c d : ℕ) :
    sumData.summand N ![(a : ℤ), b, c, d] =
      qPochhammer (root N) b ^ 2 /
          (qPochhammer (root N) a * qPochhammer (root N) c * qPochhammer (root N) d) *
        Complex.exp (2 * Real.pi * Complex.I / N *
          ((a ^ 2 - 2 * a * b - 2 * b ^ 2 + 4 * b * c + 2 * b * d - c ^ 2 - 2 * c * d +
            N * (a + 2 * b - 3 * c - 2 * d) - a - 2 * b + 3 * c + 2 * d) / 2 : ℂ)) := by
  rw [DilogData.summand]
  congr 1
  · show ∏ i : Fin 6, _ = _
    simp [sumData, DilogTerm.index, Fin.sum_univ_four, Fin.prod_univ_six, div_eq_mul_inv]
    ring
  · congr 2
    simp [DilogData.phase, sumData, Fin.sum_univ_four]
    ring

end VolumeConjecture.Expansion.SevenThree

end
