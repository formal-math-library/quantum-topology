import Canon.Lemmas.Grid.TrefoilFive
import Canon.Lemmas.Grid.UnknotTwo
import Canon.Published.Grid.MinesweeperMatrix
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the minesweeper matrix

If one variable is put for all others, the entries are the powers of it whose exponents are minus
the winding numbers of the whole link. The matrix is written out for the smallest diagram of the
unknot and for a diagram of a trefoil of grid number five, where its determinant is
`(1 - u) ^ 4 * (1 - u + u ^ 2)`. The Hopf link shows that there is a variable for each component.
-/

namespace Published.Grid.MinesweeperMatrixSanity

open Published3.Grid _root_.Grid

variable {n : ℕ}

/-- In one variable `T`, put for every `t_c`, the entry at `(i, j)` is the power of `T` whose
exponent is minus the winding number of the whole link about `(i, j)`. -/
theorem minesweeperMatrix_one_variable (R : Type*) [CommSemiring R] (G : _root_.Grid.Diagram n)
    (i j : Fin n) :
    AddMonoidAlgebra.mapDomainRingHom R (∑ c, Pi.evalAddMonoidHom (fun _ : G.Component => ℤ) c)
      (minesweeperMatrix R G i j) = LaurentPolynomial.T (-∑ c, windingNumber G c i j) := by
  rw [minesweeperMatrix, Matrix.of_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, LaurentPolynomial.T]
  simp

/-- The smallest diagram of the unknot winds once about the middle of the grid, and one entry of its
matrix is not `1`. -/
theorem minesweeperMatrix_unknotTwo :
    minesweeperMatrix ℤ .unknotTwo = !![1, 1; 1, AddMonoidAlgebra.single (fun _ => -1) 1] := by
  have h : ∀ (c : Diagram.unknotTwo.Component) (i j : Fin 2),
      windingNumber .unknotTwo c i j = ![![0, 0], ![0, 1]] i j := by
    intro c
    simp only [windingNumber, Diagram.unknotTwo_columns]
    decide +kernel
  ext1 i j
  simp only [minesweeperMatrix, Matrix.of_apply, h]
  fin_cases i <;> fin_cases j <;> rfl

/-- The winding numbers of a diagram of a trefoil about the lattice points. -/
theorem windingNumber_trefoilFive (c : _root_.Grid.Diagram.trefoilFive.Component) (i j : Fin 5) :
    windingNumber .trefoilFive c i j =
      ![![0, 0, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 1, 2, 1, 0], ![0, 1, 2, 2, 1],
        ![0, 0, 1, 1, 1]] i j := by
  rw [windingNumber, _root_.Grid.Diagram.trefoilFive_columns]
  revert i j
  decide +kernel

/-- The matrix of a diagram of a trefoil, where `u` is the inverse of the variable. -/
theorem minesweeperMatrix_trefoilFive
    {u : AddMonoidAlgebra ℤ (_root_.Grid.Diagram.trefoilFive.Component → ℤ)}
    (hu : u = AddMonoidAlgebra.single (fun _ => -1) 1) :
    minesweeperMatrix ℤ .trefoilFive = !![1, 1, 1, 1, 1; 1, u, u, 1, 1; 1, u, u ^ 2, u, 1;
      1, u, u ^ 2, u ^ 2, u; 1, 1, u, u, u] := by
  ext1 i j
  simp only [minesweeperMatrix, Matrix.of_apply, windingNumber_trefoilFive]
  fin_cases i <;> fin_cases j <;>
    simp [hu, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_pow] <;> rfl

/-- The determinant for the trefoil is `(1 - u) ^ 4` times its Alexander polynomial
`1 - u + u ^ 2`, where `u` is the inverse of the variable. -/
theorem det_minesweeperMatrix_trefoilFive
    {u : AddMonoidAlgebra ℤ (_root_.Grid.Diagram.trefoilFive.Component → ℤ)}
    (hu : u = AddMonoidAlgebra.single (fun _ => -1) 1) :
    (minesweeperMatrix ℤ .trefoilFive).det = (1 - u) ^ 4 * (1 - u + u ^ 2) := by
  rw [minesweeperMatrix_trefoilFive hu]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- A diagram of grid number four of the Hopf link. -/
def hopf : Diagram 4 := ⟨1, finRotate 4 ^ 2, by decide⟩

/-- The winding numbers of the two components of the Hopf link: two squares that overlap. -/
theorem windingNumber_hopf (c : hopf.Component) (i j : Fin 4) : windingNumber hopf c i j =
    if c = hopf.comp 0 then ![![0, 0, 0, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 0, 0, 0]] i j
    else ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1]] i j := by
  revert c i j
  decide +kernel

/-- The matrix of the Hopf link, where `u` and `v` are the inverses of the variables of its two
components. -/
theorem minesweeperMatrix_hopf {u v : AddMonoidAlgebra ℤ (hopf.Component → ℤ)}
    (hu : u = AddMonoidAlgebra.single (fun c => if c = hopf.comp 0 then -1 else 0) 1)
    (hv : v = AddMonoidAlgebra.single (fun c => if c = hopf.comp 0 then 0 else -1) 1) :
    minesweeperMatrix ℤ hopf = !![1, 1, 1, 1; 1, u, u, 1; 1, u, u * v, v; 1, 1, v, v] := by
  have huv : u * v = AddMonoidAlgebra.single (fun _ => -1) 1 := by
    rw [hu, hv, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext c
    by_cases h : c = hopf.comp 0 <;> simp [h]
  rw [huv]
  ext1 i j
  simp only [minesweeperMatrix, Matrix.of_apply, windingNumber_hopf]
  fin_cases i <;> fin_cases j <;> simp [hu, hv, AddMonoidAlgebra.one_def, neg_ite] <;> rfl

/-- The Hopf link has the Alexander polynomial `1` in two variables. The determinant is
`(1 - u) ^ 2 * (1 - v) ^ 2`, with one factor for each column. -/
theorem det_minesweeperMatrix_hopf {u v : AddMonoidAlgebra ℤ (hopf.Component → ℤ)}
    (hu : u = AddMonoidAlgebra.single (fun c => if c = hopf.comp 0 then -1 else 0) 1)
    (hv : v = AddMonoidAlgebra.single (fun c => if c = hopf.comp 0 then 0 else -1) 1) :
    (minesweeperMatrix ℤ hopf).det = (1 - u) ^ 2 * (1 - v) ^ 2 := by
  rw [minesweeperMatrix_hopf hu hv]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Published.Grid.MinesweeperMatrixSanity
