/-
Tests of the matrix of a directed graph.
-/
import Mathlib.Tactic
import Canon.Published3.Cluster.ArrowMatrix
import Canon.Cluster.ExceptionalQuiver
import Canon.Cluster.ExchangeMatrix

/-!
# The matrix of a directed graph, tested

The matrix is skew-symmetric, it is the usual one on quivers of Mathlib, and graphs without loops
and 2-cycles correspond to skew-symmetric integer matrices.  The matrices of the Markov quiver and
of an orientation of `E₆` are computed; mutation at a source turns its edges round.
-/

namespace Published3.ArrowMatrixSanity

open Matrix

variable {V : Type*}

/-- The matrix of a directed graph is skew-symmetric. -/
theorem transpose_arrowMatrix (a : V → V → ℕ) : (arrowMatrix a)ᵀ = -arrowMatrix a := by
  ext i j
  simp [arrowMatrix]

/-- For a quiver of Mathlib with finitely many arrows between any two vertices, a vertex `i` with an
arrow to `j` and none back has the number of these arrows as entry. -/
theorem arrowMatrix_quiver [Quiver V] [∀ i j : V, Fintype (i ⟶ j)] (i j : V) [IsEmpty (j ⟶ i)] :
    arrowMatrix (fun i j : V => Fintype.card (i ⟶ j)) i j = Fintype.card (i ⟶ j) := by
  simp [arrowMatrix]

/-- A single arrow from `0` to `1`. -/
theorem arrowMatrix_single :
    arrowMatrix (fun i j : Fin 2 => if i = 0 ∧ j = 1 then 1 else 0) = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The Markov quiver, an oriented triangle of double arrows, has the matrix of the Markov cluster
algebra. -/
theorem arrowMatrix_markov :
    arrowMatrix (fun i j : Fin 3 => if j = i + 1 then 2 else 0) =
      !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Edges add up: the matrix of the union of two graphs on the same vertices is the sum of their
matrices. -/
theorem arrowMatrix_add (a b : V → V → ℕ) :
    arrowMatrix (a + b) = arrowMatrix a + arrowMatrix b := by
  ext i j
  simp only [arrowMatrix, of_apply, Pi.add_apply, Matrix.add_apply]
  push_cast
  ring

/-- Reversing all the edges changes the sign of the matrix. -/
theorem arrowMatrix_reverse (a : V → V → ℕ) : arrowMatrix (fun i j => a j i) = -arrowMatrix a := by
  ext i j
  simp [arrowMatrix]

/-- Two opposite edges cancel. -/
theorem arrowMatrix_two_cycle :
    arrowMatrix (fun i j : Fin 2 => if i = j then 0 else 1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Directed graphs without loops and 2-cycles correspond to skew-symmetric integer matrices: every
such matrix belongs to exactly one graph. -/
theorem existsUnique_arrowMatrix (B : Matrix V V ℤ) (hB : Bᵀ = -B) :
    ∃! a : V → V → ℕ, (∀ i j, a i j = 0 ∨ a j i = 0) ∧ arrowMatrix a = B := by
  have hskew : ∀ i j, B j i = -B i j := fun i j => by
    simpa using congrFun (congrFun hB i) j
  refine ⟨fun i j => (B i j).toNat, ⟨fun i j => ?_, ?_⟩, ?_⟩
  · have := hskew i j
    dsimp only
    omega
  · ext i j
    have := hskew i j
    simp only [arrowMatrix, of_apply]
    omega
  · rintro a ⟨ha, rfl⟩
    funext i j
    have := ha i j
    simp only [arrowMatrix, of_apply]
    omega

/-- An orientation of the Dynkin diagram `E₆` has the matrix of an exceptional quiver of this
type. -/
theorem isExceptionalQuiver_arrowMatrix :
    Cluster.IsExceptionalQuiver .E₆ (arrowMatrix fun i j : Fin 6 =>
      Cluster.ExceptionalType.E₆.edges.count ((i : ℕ), (j : ℕ))) := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · rw [← Prod.forall']
    decide +kernel
  · intro i j k
    revert i j k
    simp only [← Prod.forall']
    decide +kernel

/-- Mutation at a source, a vertex which no edge enters, turns the edges at this vertex round and
keeps the others. -/
theorem matrixMutation_source [DecidableEq V] (a : V → V → ℕ) (k : V) (hk : ∀ i, a i k = 0) :
    Cluster.matrixMutation id (arrowMatrix a) k =
      arrowMatrix fun i j => if i = k ∨ j = k then a j i else a i j := by
  ext i j
  have hi := hk i
  have hj := hk j
  simp only [Cluster.matrixMutation, arrowMatrix, of_apply, id_eq]
  by_cases h : i = k ∨ j = k
  · rw [if_pos h, if_pos h, if_pos h.symm]
    ring
  · rw [if_neg h, if_neg h, if_neg (fun h' => h h'.symm), hi, hj]
    simp

end Published3.ArrowMatrixSanity
