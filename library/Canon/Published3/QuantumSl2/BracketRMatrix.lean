/-
The R-matrix of the Kauffman bracket.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The R-matrix of the Kauffman bracket

The Kauffman bracket of a link diagram is also a state sum over labellings of the strands by two
states `+` and `-`.  A crossing of two upward strands contributes an entry of a matrix with four
rows and columns: `Published3.bracketRMatrix A` for a positive crossing, its inverse for a negative
one.
-/

namespace Published3

variable {k : Type*} [CommRing k]

/-- The R-matrix of the Kauffman bracket with parameter `A`: an invertible matrix whose rows and
columns are the pairs of states `++`, `+-`, `-+`, `--`, in this order, where the number `0` stands
for the state `+` and `1` for `-`.  The entry in the row `(c, d)` and the column `(a, b)` is the
weight of a positive crossing of two upward strands, with the states `a`, `b` at the lower ends
and `c`, `d` at the upper ends, from left to right.  The entries of the inverse matrix are the
weights of a negative crossing.

See more: korinman-stated-skein-survey p.5 -/
def bracketRMatrix (A : kˣ) : (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k)ˣ where
  val := !![(A : k), 0, 0, 0;
    0, 0, (A⁻¹ : kˣ), 0;
    0, (A⁻¹ : kˣ), A - (A⁻¹ ^ 3 : kˣ), 0;
    0, 0, 0, A].submatrix finProdFinEquiv finProdFinEquiv
  inv := !![((A⁻¹ : kˣ) : k), 0, 0, 0;
    0, (A⁻¹ : kˣ) - (A ^ 3 : kˣ), A, 0;
    0, A, 0, 0;
    0, 0, 0, (A⁻¹ : kˣ)].submatrix finProdFinEquiv finProdFinEquiv
  val_inv := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.submatrix_one_equiv finProdFinEquiv]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    linear_combination (-(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) * A.mul_inv
  inv_val := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.submatrix_one_equiv finProdFinEquiv]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    linear_combination (-(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) * A.mul_inv

end Published3
