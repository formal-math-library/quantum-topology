/-
Tests for Fricke's relation of the four-holed sphere.
-/
import Canon.Published3.CharacterVariety.FourHoledSphere
import Canon.Published3.CharacterVariety.FrickePolynomial
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `Published3.IsFrickeTriple`

* Examples: the traces of any four matrices of `SL₂` with trivial product satisfy the relation; not
  all seven numbers do.
* Properties: the relation with four equal traces; the second root of the relation in one variable;
  the relation is kept when the holes are renumbered; if one hole is filled, it becomes the relation
  of the pair of pants, and for boundary traces `0, 0, 0, t` that of the one-holed torus.
-/

namespace Published3

namespace FourHoledSphereSanity

open Matrix

variable {R : Type*} [CommRing R]

/-- The traces of three matrices and of their products. -/
theorem of_matrices (A B C : Matrix (Fin 2) (Fin 2) R) (hA : A.det = 1) (hB : B.det = 1)
    (hC : C.det = 1) : IsFrickeTriple A.trace B.trace C.trace (A * B * C).trace
      (A * B).trace (B * C).trace (C * A).trace := by
  rw [det_fin_two] at hA hB hC
  have key : (A * B * C).trace ^ 2 - (A * B * C).trace * (A.trace * (B * C).trace +
      B.trace * (C * A).trace + C.trace * (A * B).trace - A.trace * B.trace * C.trace) +
        (A.trace ^ 2 * ((B 0 0 * B 1 1 - B 0 1 * B 1 0) * (C 0 0 * C 1 1 - C 0 1 * C 1 0)) +
          B.trace ^ 2 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * (C 0 0 * C 1 1 - C 0 1 * C 1 0)) +
          C.trace ^ 2 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)) +
          (A * B).trace * ((A * B).trace - A.trace * B.trace) *
            (C 0 0 * C 1 1 - C 0 1 * C 1 0) +
          (B * C).trace * ((B * C).trace - B.trace * C.trace) *
            (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
          (C * A).trace * ((C * A).trace - C.trace * A.trace) *
            (B 0 0 * B 1 1 - B 0 1 * B 1 0) +
          (A * B).trace * (B * C).trace * (C * A).trace -
          4 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) *
            (C 0 0 * C 1 1 - C 0 1 * C 1 0))) = 0 := by
    simp only [trace_fin_two, mul_apply, Fin.sum_univ_two]
    ring
  rw [hA, hB, hC] at key
  rw [IsFrickeTriple]
  linear_combination key

/-- The traces of a representation of the group of the four-holed sphere in `SL₂`. -/
theorem of_specialLinearGroup (A B C D : SpecialLinearGroup (Fin 2) R) (h : A * B * C * D = 1) :
    IsFrickeTriple A.1.trace B.1.trace C.1.trace D.1.trace
      (A * B).1.trace (B * C).1.trace (C * A).1.trace := by
  have hD : D.1.trace = (A * B * C).1.trace := by
    rw [eq_inv_of_mul_eq_one_right h, SpecialLinearGroup.coe_inv, adjugate_fin_two,
      trace_fin_two, trace_fin_two]
    exact add_comm _ _
  rw [hD]
  exact of_matrices A.1 B.1 C.1 A.2 B.2 C.2

/-- When the four loops have one trace `a`, the relation depends only on `c = a ^ 2`. -/
theorem four_equal (a x y z : R) : IsFrickeTriple a a a a x y z ↔
    x ^ 2 + y ^ 2 + z ^ 2 + x * y * z - 2 * a ^ 2 * (x + y + z) + (a ^ 2) ^ 2 + 4 * a ^ 2 - 4 =
      0 := by
  rw [IsFrickeTriple]
  constructor <;> intro h <;> linear_combination h

/-- The relation is quadratic in `z`, and the sum of its two roots is `c a + b d - x y`. -/
theorem other_root (a b c d x y z : R) : IsFrickeTriple a b c d x y z ↔
    IsFrickeTriple a b c d x y (c * a + b * d - x * y - z) := by
  rw [IsFrickeTriple, IsFrickeTriple]
  constructor <;> intro h <;> linear_combination h

/-- The relation is kept when the first three holes are permuted cyclically. -/
theorem cyclic (a b c d x y z : R) :
    IsFrickeTriple a b c d x y z ↔ IsFrickeTriple b c a d y z x := by
  rw [IsFrickeTriple, IsFrickeTriple]
  constructor <;> intro h <;> linear_combination h

/-- If the fourth hole is filled, so that `d = 2` and `x = c`, `y = a`, `z = b`, the traces of the
three other loops are free, as for the pair of pants. -/
theorem filled (a b c : R) : IsFrickeTriple a b c 2 c a b := by
  rw [IsFrickeTriple]
  ring

/-- With the boundary traces `0, 0, 0, d` the relation is, up to the signs of the variables, that of
the torus with one hole of trace `2 - d ^ 2`. -/
theorem torus (d x y z : R) : IsFrickeTriple 0 0 0 d x y z ↔
    MvPolynomial.eval ![-x, -y, -z] (frickePolynomial R) = 2 - d ^ 2 := by
  simp only [frickePolynomial, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat]
  show x ^ 2 + y ^ 2 + z ^ 2 + x * y * z = _ ↔
    (-x) ^ 2 + (-y) ^ 2 + (-z) ^ 2 - -x * -y * -z - 2 = 2 - d ^ 2
  constructor <;> intro h <;> linear_combination h

/-- Not all seven numbers satisfy the relation. -/
theorem not_zero : ¬ IsFrickeTriple (2 : ℤ) 2 2 2 0 0 0 := by decide

/-- The traces of the trivial representation. -/
theorem trivial_traces : IsFrickeTriple (2 : ℤ) 2 2 2 2 2 2 := by decide

/-- The traces of three integral matrices, of their product and of the products of two of them. -/
theorem integral_traces : ∃ A B C : Matrix (Fin 2) (Fin 2) ℤ, A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
    ![A.trace, B.trace, C.trace, (A * B * C).trace, (A * B).trace, (B * C).trace, (C * A).trace] =
      ![3, 4, 5, 30, 8, 16, 5] :=
  ⟨!![2, 1; 1, 1], !![1, 2; 1, 3], !![0, -1; 1, 5], by decide, by decide, by decide, by decide⟩

/-- The seven traces of these matrices satisfy the relation. -/
theorem integral_example : IsFrickeTriple (3 : ℤ) 4 5 30 8 16 5 := by decide

end FourHoledSphereSanity

end Published3
