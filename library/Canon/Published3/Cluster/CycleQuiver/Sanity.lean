/-
Tests for the quiver that is an oriented cycle.
-/
import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.ExchangeMatrix
import Canon.Published3.Cluster.CycleQuiver
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Tests for the oriented cycle as a quiver

* Values: no arrows for two vertices, the oriented triangle, the oriented square.
* Arrows: for at least three vertices there is exactly one arrow from each vertex to the next, and
  the arrows at a vertex cancel.
* Symmetry: the matrix is skew-symmetric and the rotation preserves it.
* Mutation: at the last of `N + 1` vertices it leaves the oriented cycle on the other `N`; the
  oriented square becomes a Dynkin quiver of type `D₄` after two mutations, so the two have the same
  exchange type.
* The Donaldson–Thomas transformation of the source, for three and for four vertices.  It fails for
  the cycle with the opposite orientation.
-/

namespace Published3.CycleQuiverSanity

/-- Two vertices: the two arrows cancel. -/
theorem cycleQuiver_two : cycleQuiver 2 = 0 := by
  decide

/-- Three vertices: the oriented triangle. -/
theorem cycleQuiver_three : cycleQuiver 3 = !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
  decide

/-- Four vertices: the oriented square, without its diagonals. -/
theorem cycleQuiver_four :
    cycleQuiver 4 = !![0, 1, 0, -1; -1, 0, 1, 0; 0, -1, 0, 1; 1, 0, -1, 0] := by
  decide

/-- The next vertex, by the numbers of the vertices. -/
theorem eq_finRotate_iff {N : ℕ} (i j : Fin N) :
    j = finRotate N i ↔ (j : ℕ) = i + 1 ∨ ((i : ℕ) + 1 = N ∧ (j : ℕ) = 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.isLt; omega⟩
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.ext_iff, coe_finRotate]
  split_ifs with h
  · have := congrArg Fin.val h
    rw [Fin.val_last] at this
    omega
  · have : (i : ℕ) ≠ n := fun e => h (Fin.ext e)
    omega

/-- With at least three vertices the entry at `(i, j)` is `1` exactly when `j` comes next after
`i`. -/
theorem cycleQuiver_eq_one_iff {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) :
    cycleQuiver N i j = 1 ↔ j = finRotate N i := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [cycleQuiver, Matrix.of_apply, eq_finRotate_iff]
  split_ifs <;> simp <;> omega

/-- The matrix is skew-symmetric. -/
theorem transpose_cycleQuiver (N : ℕ) : (cycleQuiver N).transpose = -cycleQuiver N := by
  ext i j
  simp [cycleQuiver]

/-- The arrows at a vertex cancel: as many arrive as leave. -/
theorem sum_cycleQuiver (N : ℕ) (i : Fin N) : ∑ j, cycleQuiver N i j = 0 := by
  simp only [cycleQuiver, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h : ∀ j, (i = finRotate N j) ↔ j = (finRotate N).symm i := fun j =>
    ⟨fun e => by rw [e, Equiv.symm_apply_apply], fun e => by rw [e, Equiv.apply_symm_apply]⟩
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]

/-- The rotation of the vertices preserves the matrix. -/
theorem cycleQuiver_finRotate (N : ℕ) (i j : Fin N) :
    cycleQuiver N (finRotate N i) (finRotate N j) = cycleQuiver N i j := by
  simp only [cycleQuiver, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The mutation of an oriented cycle with `N + 1` vertices at the last of them leaves the oriented
cycle on the other `N` vertices. -/
theorem matrixMutation_cycleQuiver_last {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    Cluster.matrixMutation id (cycleQuiver (N + 1)) (Fin.last N) i.castSucc j.castSucc =
      cycleQuiver N i j := by
  have hi := i.isLt
  have hj := j.isLt
  have h0 : Cluster.matrixMutation id (cycleQuiver (N + 1)) (Fin.last N) i.castSucc j.castSucc =
      cycleQuiver (N + 1) i.castSucc j.castSucc +
        (|cycleQuiver (N + 1) i.castSucc (Fin.last N)| *
            cycleQuiver (N + 1) (Fin.last N) j.castSucc +
          cycleQuiver (N + 1) i.castSucc (Fin.last N) *
            |cycleQuiver (N + 1) (Fin.last N) j.castSucc|) / 2 :=
    if_neg (not_or.2 ⟨(Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last j).ne⟩)
  have h1 : ((i : ℕ) + 1 = N ∧ (i : ℕ) ≠ 0 ∧ cycleQuiver (N + 1) i.castSucc (Fin.last N) = 1) ∨
      ((i : ℕ) + 1 ≠ N ∧ (i : ℕ) = 0 ∧ cycleQuiver (N + 1) i.castSucc (Fin.last N) = -1) ∨
      ((i : ℕ) + 1 ≠ N ∧ (i : ℕ) ≠ 0 ∧ cycleQuiver (N + 1) i.castSucc (Fin.last N) = 0) := by
    simp only [cycleQuiver, Matrix.of_apply, eq_finRotate_iff, Fin.val_last, Fin.val_castSucc,
      true_and]
    split_ifs <;> omega
  have h2 : ((j : ℕ) + 1 = N ∧ (j : ℕ) ≠ 0 ∧ cycleQuiver (N + 1) (Fin.last N) j.castSucc = -1) ∨
      ((j : ℕ) + 1 ≠ N ∧ (j : ℕ) = 0 ∧ cycleQuiver (N + 1) (Fin.last N) j.castSucc = 1) ∨
      ((j : ℕ) + 1 ≠ N ∧ (j : ℕ) ≠ 0 ∧ cycleQuiver (N + 1) (Fin.last N) j.castSucc = 0) := by
    simp only [cycleQuiver, Matrix.of_apply, eq_finRotate_iff, Fin.val_last, Fin.val_castSucc,
      true_and]
    split_ifs <;> omega
  rw [h0]
  rcases h1 with ⟨i1, i0, e1⟩ | ⟨i1, i0, e1⟩ | ⟨i1, i0, e1⟩ <;>
    rcases h2 with ⟨j1, j0, e2⟩ | ⟨j1, j0, e2⟩ | ⟨j1, j0, e2⟩ <;>
    rw [e1, e2] <;>
    simp only [cycleQuiver, Matrix.of_apply, eq_finRotate_iff, Fin.val_castSucc, abs_one, abs_neg,
      abs_zero] <;>
    split_ifs <;> omega

/-- The oriented square has the exchange type of the Dynkin quiver of type `D₄` whose centre is the
vertex `1`. -/
theorem sameExchangeType_cycleQuiver_four :
    Cluster.SameExchangeType (cycleQuiver 4)
      !![0, 1, 0, 0; -1, 0, -1, 1; 0, 1, 0, 0; 0, -1, 0, 0] := by
  refine ⟨Equiv.refl _, (Relation.ReflTransGen.refl.tail ⟨0, rfl⟩).tail ⟨1, ?_⟩⟩
  decide

/-- Three vertices: the mutations at the vertices `0`, `1`, `2`, `0`, the exchange of the names of
the vertices `1` and `2` and the rotation form a cluster Donaldson–Thomas transformation. -/
theorem isClusterDTSequence_cycleQuiver_three :
    Cluster.IsClusterDTSequence (cycleQuiver 3) [0, 1, 2, 0]
      ((finRotate 3).trans (Equiv.swap 1 2)) := by
  refine ⟨fun i j => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- Four vertices: the mutations at the vertices `0`, `1`, `2`, `3`, `1`, `0`, the exchange of the
names of the vertices `2` and `3` and the rotation form a cluster Donaldson–Thomas
transformation. -/
theorem isClusterDTSequence_cycleQuiver_four :
    Cluster.IsClusterDTSequence (cycleQuiver 4) [0, 1, 2, 3, 1, 0]
      ((finRotate 4).trans (Equiv.swap 2 3)) := by
  refine ⟨fun i j => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- The same transformation is no cluster Donaldson–Thomas transformation of the cycle with the
opposite orientation. -/
theorem not_isClusterDTSequence_neg_cycleQuiver_four :
    ¬ Cluster.IsClusterDTSequence (-cycleQuiver 4) [0, 1, 2, 3, 1, 0]
      ((finRotate 4).trans (Equiv.swap 2 3)) := by
  rintro ⟨-, h⟩
  revert h
  decide

end Published3.CycleQuiverSanity
