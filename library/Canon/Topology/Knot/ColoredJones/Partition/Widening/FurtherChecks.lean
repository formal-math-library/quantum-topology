import Canon.Topology.Knot.ColoredJones.Partition

namespace LieAlgebra.SpecialUnitary

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The basic inner product is invariant: `{[Z, X], Y} + {X, [Z, Y]} = 0` on `su(n)`.
See more: andersen-asymptotic-faithfulness, §2, p. 5, prose.
Catalogue: qt-def-basic-inner-product-on-a-simple-lie-algebra. -/
theorem basicInnerProduct_lie (X Y Z : su n) :
    basicInnerProduct n ⁅Z, X⁆ Y + basicInnerProduct n X ⁅Z, Y⁆ = 0 := by
  change -((((Z : Matrix n n ℂ) * X - X * Z) * Y).trace.re / (8 * Real.pi ^ 2)) +
    -(((X : Matrix n n ℂ) * (Z * Y - Y * Z)).trace.re / (8 * Real.pi ^ 2)) = 0
  have h : ((((Z : Matrix n n ℂ) * X - X * Z) * Y).trace +
      ((X : Matrix n n ℂ) * (Z * Y - Y * Z)).trace).re = 0 := by
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (Z : Matrix n n ℂ), Matrix.mul_assoc, sub_add_sub_cancel, sub_self,
      Complex.zero_re]
  rw [← neg_add, ← add_div, ← Complex.add_re, h, zero_div, neg_zero]

end LieAlgebra.SpecialUnitary
