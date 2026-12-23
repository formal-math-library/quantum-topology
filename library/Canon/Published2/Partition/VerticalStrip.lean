/-
Vertical strips: adding at most one cell to each row of a Young diagram.
-/
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Vertical strips

A vertical strip is a skew diagram with at most one cell in each row.  By the Pieri rule the
product of the Schur function of a partition `μ` with an elementary symmetric function is the sum
of the Schur functions of the partitions that arise from `μ` by adding a vertical strip.  Such a
partition is given by the set of the rows that become longer.

## Main definitions

* `Published2.Partition.IsVerticalStrip μ ν`: the skew diagram `ν - μ` is a vertical strip.
* `Published2.Partition.CanAddStrip μ S`: one cell can be added to each row of `μ` in the set `S`.
* `Published2.Partition.addStrip μ S h`: the diagram with these cells added.
-/

namespace Published2.Partition

/-- The skew diagram `ν - μ` is a **vertical strip**: the Young diagram `μ` is contained in `ν`,
and each row of `ν` has at most one cell outside `μ`.

Original citation: Macdonald, Symmetric Functions and Hall Polynomials.
See more: Grinberg, Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Section 2.7 and Exercise
2.7.5(b) -/
def IsVerticalStrip (μ ν : YoungDiagram) : Prop :=
  μ ≤ ν ∧ ∀ i, ν.rowLen i ≤ μ.rowLen i + 1

/-- A vertical strip with one cell in each row of the finite set `S`, and none in the other rows,
can be added to the partition `μ`: the numbers `μ_i + 1`, for `i` in `S`, and `μ_i`, for the other
rows, are again weakly decreasing.

Original citation: Macdonald, Symmetric Functions and Hall Polynomials.
See more: Grinberg, Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Section 2.7 and Exercise
2.7.5(b)
Convention: rows are numbered from 0, and a row of `S` may be empty in `μ`. -/
def CanAddStrip (μ : YoungDiagram) (S : Finset ℕ) : Prop :=
  Antitone fun i => μ.rowLen i + if i ∈ S then 1 else 0

/-- The partition obtained from `μ` by adding a vertical strip with one cell in each row of `S`:
the Young diagram of `μ` together with the cell behind the last cell of each of these rows.

Original citation: Macdonald, Symmetric Functions and Hall Polynomials.
See more: Grinberg, Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Section 2.7 and Exercise
2.7.5(b) -/
def addStrip (μ : YoungDiagram) (S : Finset ℕ) (h : CanAddStrip μ S) : YoungDiagram where
  cells := μ.cells ∪ S.image fun i => (i, μ.rowLen i)
  isLowerSet := by
    have key : ∀ i j : ℕ, (i, j) ∈ μ.cells ∪ S.image (fun i => (i, μ.rowLen i)) ↔
        j < μ.rowLen i + if i ∈ S then 1 else 0 := by
      intro i j
      simp only [Finset.mem_union, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        Finset.mem_image, Prod.mk.injEq]
      by_cases hi : i ∈ S
      · rw [if_pos hi, Nat.lt_succ_iff_lt_or_eq]
        exact or_congr_right ⟨fun ⟨_, _, h1, h2⟩ => h1 ▸ h2.symm, fun h => ⟨i, hi, rfl, h.symm⟩⟩
      · rw [if_neg hi, add_zero]
        exact or_iff_left fun ⟨_, h0, h1, _⟩ => hi (h1 ▸ h0)
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hm
    rw [Finset.mem_coe, key] at hm ⊢
    exact (Prod.mk_le_mk.1 hle).2.trans_lt (hm.trans_le (h (Prod.mk_le_mk.1 hle).1))

end Published2.Partition
