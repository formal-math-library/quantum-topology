/-
The shape parameters of the complete hyperbolic structure on the figure-eight knot complement.
-/
import Canon.Geometry.Hyperbolic.FigureEightGluingEquations
import Canon.Lemmas.Hyperbolic.FigureEightEdgeClasses

/-!
# The complete structure of the figure-eight knot complement

The complement of the figure-eight knot is glued from two ideal tetrahedra.  The shape parameters of
the two tetrahedra that solve the gluing equations form a family, and exactly one of its members is
complete: the one whose tetrahedra are both regular.

## Main definitions

* `Published2.FigureEightShapes.regular`: the two regular ideal tetrahedra.
-/

open Complex

namespace Published2.FigureEightShapes

/-- The real and the imaginary part of the shape parameter of the regular ideal tetrahedron. -/
private theorem exp_eq : exp (Real.pi / 3 * I) = ⟨1 / 2, √3 / 2⟩ := by
  have h : (Real.pi / 3 * I : ℂ) = (Real.pi / 3 : ℝ) * I := by push_cast; rfl
  rw [h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp

/-- The equation of the shape parameter of the regular ideal tetrahedron. -/
private theorem exp_sq : exp (Real.pi / 3 * I) ^ 2 = exp (Real.pi / 3 * I) - 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [exp_eq, sq]
  apply Complex.ext
  · simp only [mul_re, sub_re, one_re]
    linear_combination -h / 4
  · simp only [mul_im, sub_im, one_im]
    ring

/-- The shape parameters of the **complete hyperbolic structure on the figure-eight knot
complement**: both ideal tetrahedra are regular, and all their shape parameters are `e^{πi/3}`.

See more: thurston-gt3m-notes p.65 ; thurston-gt3m-notes p.63 -/
noncomputable def regular : FigureEightKnot.ShapedIdealTriangulation where
  shape _ _ := exp (Real.pi / 3 * I)
  im_pos _ _ := by
    rw [exp_eq]
    positivity
  shape_succ _ _ := by
    have h := exp_sq
    have h0 := exp_ne_zero (Real.pi / 3 * I)
    generalize exp (Real.pi / 3 * I) = z at h h0 ⊢
    field_simp
    linear_combination h
  edge_prod e := by
    have h : exp (Real.pi / 3 * I) ^ 6 = 1 := by
      rw [← exp_nat_mul]
      convert exp_two_pi_mul_I using 2
      push_cast
      ring
    rcases FigureEightKnot.edge_eq_or e with rfl | rfl
    · rw [FigureEightKnot.prod_edge_zero_one]
      linear_combination h
    · rw [FigureEightKnot.prod_edge_zero_two]
      linear_combination h

end Published2.FigureEightShapes
