/-
Tests of the transition matrix of the random walk on a link diagram.
-/
import Canon.Published3.Virtual.WalkMatrix
import Canon.Topology.Knot.Virtual.Link.Sanity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.LinearCombination

/-!
# The random walk on a link diagram, tested

## Main results

* `Published3.GaussDiagram.sum_walkMatrix`: the weights of the steps from a passage add up to one;
* `Published3.GaussDiagram.walkMatrix_one`: for `t = 1` the walker follows the strands;
* `Published3.GaussDiagram.walkMatrix_neg_sign`: opposite signs give the weights for `t⁻¹`;
* `Published3.GaussDiagram.walkMatrix_crossing`: the Burau matrix of a crossing;
* `Published3.GaussDiagram.walkMatrix_trefoil`: the steps on the diagram of the trefoil;
* `Published3.GaussDiagram.det_trefoil`: the Alexander polynomial of the trefoil.
-/

namespace Published3.GaussDiagram

open LinkGaussDiagram Matrix

variable {R : Type*} [CommRing R]

/-- The weights of the steps from a passage add up to one. -/
theorem sum_walkMatrix (A : LinkGaussDiagram) (t : Rˣ) (p : Fin A.m × Bool) :
    ∑ q, walkMatrix A t p q = 1 := by
  obtain ⟨a, b⟩ := p
  cases b <;> simp [walkMatrix, Finset.sum_add_distrib]

/-- For `t = 1` the walker never jumps: the matrix is that of the permutation which sends a passage
to the next one. -/
theorem walkMatrix_one (A : LinkGaussDiagram) :
    walkMatrix A (1 : Rˣ) = A.next.permMatrix R := by
  ext ⟨a, b⟩ q
  cases b <;> simp [walkMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- Changing the signs of all crossings replaces `t` by `t⁻¹`. -/
theorem walkMatrix_neg_sign (A : LinkGaussDiagram) (t : Rˣ) :
    walkMatrix ⟨A.m, A.next, -A.sign, A.free⟩ t = walkMatrix A t⁻¹ := by
  ext p q
  simp [walkMatrix]

/-- For the closed braid with two strands and one positive crossing the matrix is the Burau matrix
of the crossing, with `t⁻¹` in the place of `t`. -/
theorem walkMatrix_crossing (t : Rˣ) :
    (walkMatrix ⟨1, (Equiv.refl _).prodCongr Equiv.boolNot, 1, 0⟩ t).submatrix
      ![(0, true), (0, false)] ![(0, true), (0, false)] =
      !![1 - ((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R); 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [walkMatrix]

/-- The Gauss diagram of the trefoil with three positive crossings: along the knot one meets the
crossings 0, 1, 2, 0, 1, 2, alternately above and below. -/
theorem trefoil_one : trefoil 1 = ⟨3, (Equiv.addRight 1).prodCongr Equiv.boolNot, 1, 0⟩ := by
  change (⟨3, (trefoil 1).next, 1, 0⟩ : LinkGaussDiagram) = _
  congr 1
  decide

/-- The steps on the diagram of the trefoil with three positive crossings. -/
theorem walkMatrix_trefoil (t : Rˣ) (p q : Fin 3 × Bool) :
    walkMatrix ⟨3, (Equiv.addRight 1).prodCongr Equiv.boolNot, 1, 0⟩ t p q =
      if p.2 then (if (p.1 + 1, false) = q then ((t⁻¹ : Rˣ) : R) else 0) +
        if (p.1 + 1, true) = q then 1 - ((t⁻¹ : Rˣ) : R) else 0
      else if (p.1 + 1, true) = q then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  cases b <;> simp [walkMatrix]

/-- For the diagram of the trefoil with three positive crossings, `1` minus the matrix with the row
and the column of one passage removed has the determinant `t⁻³ (t² - t + 1)`: the Alexander
polynomial of the trefoil, up to a power of `t`. -/
theorem det_trefoil (t : Rˣ) :
    ((1 - walkMatrix ⟨3, (Equiv.addRight 1).prodCongr Equiv.boolNot, 1, 0⟩ t).submatrix
      ![(0, true), (1, false), (1, true), (2, false), (2, true)]
      ![(0, true), (1, false), (1, true), (2, false), (2, true)]).det =
      ((t⁻¹ : Rˣ) : R) ^ 3 * ((t : R) ^ 2 - t + 1) := by
  have h : (1 - walkMatrix ⟨3, (Equiv.addRight 1).prodCongr Equiv.boolNot, 1, 0⟩ t).submatrix
      ![(0, true), (1, false), (1, true), (2, false), (2, true)]
      ![(0, true), (1, false), (1, true), (2, false), (2, true)] =
      !![1, -((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R) - 1, 0, 0;
        0, 1, 0, 0, -1;
        0, 0, 1, -((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R) - 1;
        -1, 0, 0, 1, 0;
        ((t⁻¹ : Rˣ) : R) - 1, 0, 0, 0, 1] := by
    ext i j
    rw [submatrix_apply, Matrix.sub_apply, one_apply, walkMatrix_trefoil]
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  have e : t.val * (t⁻¹).val = 1 := t.mul_inv
  simp +decide [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination ((t⁻¹).val ^ 2 - (t⁻¹).val - (t⁻¹).val ^ 2 * t.val) * e

end Published3.GaussDiagram
