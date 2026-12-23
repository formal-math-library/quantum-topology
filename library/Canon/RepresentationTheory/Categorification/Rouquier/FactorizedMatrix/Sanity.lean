import Canon.RepresentationTheory.Categorification.Rouquier.FactorizedMatrix
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for the matrix `Q` attached to a matrix `P`

The entry `Q i j` is `P i j` times `P j i` with `u` and `v` exchanged: this is checked on the
values at a point `(x, y)` of a commutative algebra, where it reads
`Q i j (x, y) = P i j (x, y) * P j i (y, x)`, and as a substitution of `(v, u)` in `P j i`.
A zero diagonal entry of `P` gives a zero diagonal entry of `Q`, exchanging the variables in
`Q i j` gives `Q j i`, and `Q` of the transpose is the transpose of `Q`.

For the matrix of a quiver, `P i j = (v - u) ^ d i j` off the diagonal with `d i j` the number
of arrows from `i` to `j`, one finds `Q i j = (-1) ^ d i j * (u - v) ^ (d i j + d j i)`.  The
two-by-two matrix with `P 0 1 = u - v` and `P 1 0 = 1` has `Q 0 1 = u - v` and `Q 1 0 = v - u`,
so that `Q` is not symmetric, and `P i j = P j i = u` gives `Q i j = u v`, not `u ^ 2`: the
exchange of the variables in the second factor cannot be dropped.
-/

namespace QuiverHecke

namespace FactorizedMatrixSanity

open MvPolynomial

section General

variable {k I : Type*} [CommRing k]

/-- The point `(x, y)` read after the exchange of the two variables is the point `(y, x)`. -/
theorem cons_comp_swap {A : Type*} (x y : A) :
    ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
  funext a
  fin_cases a <;> rfl

/-- Value. At a point `(x, y)` of a commutative `k`-algebra,
`Q i j (x, y) = P i j (x, y) * P j i (y, x)`. -/
theorem aeval_qOfP {A : Type*} [CommRing A] [Algebra k A]
    (P : Matrix I I (MvPolynomial (Fin 2) k)) (i j : I) (x y : A) :
    aeval ![x, y] (qOfP P i j) = aeval ![x, y] (P i j) * aeval ![y, x] (P j i) := by
  rw [qOfP, map_mul, aeval_rename, cons_comp_swap]

/-- Value. At a point `(x, y)` of `k` itself, `Q i j (x, y) = P i j (x, y) * P j i (y, x)`. -/
theorem eval_qOfP (P : Matrix I I (MvPolynomial (Fin 2) k)) (i j : I) (x y : k) :
    eval ![x, y] (qOfP P i j) = eval ![x, y] (P i j) * eval ![y, x] (P j i) := by
  rw [qOfP, map_mul, eval_rename, cons_comp_swap]

/-- Value. The entry `Q i j` is `P i j` times the polynomial obtained from `P j i` by
substituting `v` for `u` and `u` for `v`. -/
theorem qOfP_eq_mul_aeval (P : Matrix I I (MvPolynomial (Fin 2) k)) (i j : I) :
    qOfP P i j = P i j * aeval ![X 1, X 0] (P j i) := by
  have h := aeval_qOfP P i j (X 0 : MvPolynomial (Fin 2) k) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) k) = X := by
    funext a
    fin_cases a <;> rfl
  rwa [hX, aeval_X_left, AlgHom.id_apply, AlgHom.id_apply] at h

/-- Property. A zero diagonal entry of `P` gives a zero diagonal entry of `Q`. -/
theorem qOfP_diag (P : Matrix I I (MvPolynomial (Fin 2) k)) (i : I) (h : P i i = 0) :
    qOfP P i i = 0 := by
  rw [qOfP, h, zero_mul]

/-- Property. If the diagonal of `P` vanishes then so does the diagonal of `Q`. -/
theorem qOfP_diag_of_forall (P : Matrix I I (MvPolynomial (Fin 2) k)) (h : ∀ i, P i i = 0)
    (i : I) : qOfP P i i = 0 :=
  qOfP_diag P i (h i)

/-- Property. Exchanging the variables in `Q i j` gives `Q j i`:
`Q i j (v, u) = Q j i (u, v)`. -/
theorem rename_swap_qOfP (P : Matrix I I (MvPolynomial (Fin 2) k)) (i j : I) :
    rename (Equiv.swap (0 : Fin 2) 1) (qOfP P i j) = qOfP P j i := by
  rw [qOfP, qOfP, map_mul, rename_rename, mul_comm]
  congr 1
  have h : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1 = id := by
    funext a
    exact Equiv.swap_apply_self 0 1 a
  rw [h, rename_id_apply]

/-- Property. The matrix `Q` of the transpose of `P` is the transpose of the matrix `Q` of
`P`. -/
theorem qOfP_transpose (P : Matrix I I (MvPolynomial (Fin 2) k)) :
    qOfP P.transpose = (qOfP P).transpose :=
  rfl

/-- Value. The zero matrix gives the zero matrix. -/
theorem qOfP_zero : qOfP (0 : Matrix I I (MvPolynomial (Fin 2) k)) = 0 := by
  funext i j
  exact zero_mul _

/-- Value. Constant entries are multiplied: `P i j = a` and `P j i = b` give `Q i j = a b`. -/
theorem qOfP_C (P : Matrix I I (MvPolynomial (Fin 2) k)) (i j : I) (a b : k) (hij : P i j = C a)
    (hji : P j i = C b) : qOfP P i j = C (a * b) := by
  rw [qOfP, hij, hji, rename_C, C_mul]

/-- Value. `P i j = u - v` and `P j i = 1` give `Q i j = u - v` and `Q j i = v - u`. -/
theorem qOfP_sub_one (P : Matrix I I (MvPolynomial (Fin 2) k)) (i j : I)
    (hij : P i j = X 0 - X 1) (hji : P j i = 1) :
    qOfP P i j = X 0 - X 1 ∧ qOfP P j i = X 1 - X 0 := by
  constructor
  · rw [qOfP, hij, hji, map_one, mul_one]
  · rw [qOfP, hij, hji, one_mul, map_sub, rename_X, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right]

/-- Value. `P i j = P j i = u` gives `Q i j = u v`. -/
theorem qOfP_X_zero (P : Matrix I I (MvPolynomial (Fin 2) k)) (i j : I) (hij : P i j = X 0)
    (hji : P j i = X 0) : qOfP P i j = X 0 * X 1 := by
  rw [qOfP, hij, hji, rename_X, Equiv.swap_apply_left]

/-- Example. The matrix of a quiver with `d i j` arrows from `i` to `j`: if
`P i j = (v - u) ^ d i j` and `P j i = (v - u) ^ d j i` then
`Q i j = (-1) ^ d i j * (u - v) ^ (d i j + d j i)`. -/
theorem qOfP_quiver (P : Matrix I I (MvPolynomial (Fin 2) k)) (d : I → I → ℕ) (i j : I)
    (hij : P i j = (X 1 - X 0) ^ d i j) (hji : P j i = (X 1 - X 0) ^ d j i) :
    qOfP P i j = (-1) ^ d i j * (X 0 - X 1) ^ (d i j + d j i) := by
  rw [qOfP, hij, hji, map_pow, map_sub, rename_X, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, pow_add, ← mul_assoc, ← mul_pow]
  congr 2
  ring

end General

section Examples

/-- Example. Over the integers, the two-by-two matrix with `P 0 1 = u - v`, `P 1 0 = 1` and
zero diagonal gives `Q 0 1 = u - v`, `Q 1 0 = v - u` and zero diagonal. -/
theorem qOfP_example :
    qOfP (!![0, X 0 - X 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) =
      !![0, X 0 - X 1; X 1 - X 0, 0] := by
  funext i j
  fin_cases i <;> fin_cases j
  · exact zero_mul _
  · exact (qOfP_sub_one _ 0 1 rfl rfl).1
  · exact (qOfP_sub_one _ 0 1 rfl rfl).2
  · exact zero_mul _

/-- The polynomials `u - v` and `v - u` over the integers are different. -/
theorem X_zero_sub_X_one_ne :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ≠ X 1 - X 0 := by
  intro h
  have h1 := congrArg (eval ![(1 : ℤ), 0]) h
  simp at h1

/-- Counterexample. The matrix `Q` need not be symmetric: in the example above
`Q 0 1 ≠ Q 1 0`. -/
theorem qOfP_example_not_symmetric :
    qOfP (!![0, X 0 - X 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) 0 1 ≠
      qOfP (!![0, X 0 - X 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) 1 0 := by
  rw [(qOfP_sub_one _ 0 1 rfl rfl).1, (qOfP_sub_one _ 0 1 rfl rfl).2]
  exact X_zero_sub_X_one_ne

/-- Counterexample. The exchange of the variables in the second factor cannot be dropped:
for the matrix with `P 0 1 = P 1 0 = u` over the integers, `Q 0 1` is not the plain product
`P 0 1 * P 1 0 = u ^ 2`. -/
theorem qOfP_ne_mul :
    qOfP (!![0, X 0; X 0, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) 0 1 ≠
      (!![0, X 0; X 0, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) 0 1 *
        (!![0, X 0; X 0, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) 1 0 := by
  rw [qOfP_X_zero _ 0 1 rfl rfl]
  intro h
  have h1 := congrArg (eval ![(1 : ℤ), 0]) h
  simp at h1

end Examples

end FactorizedMatrixSanity

end QuiverHecke
