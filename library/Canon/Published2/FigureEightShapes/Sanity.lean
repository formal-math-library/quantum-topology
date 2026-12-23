/-
Tests for `Canon.Published2.FigureEightShapes`: the complete structure of the figure-eight knot
complement.
-/
import Canon.Geometry.Hyperbolic.FigureEightGluingEquations.Sanity
import Canon.Lemmas.Links3.Hyperbolic.SixthRoot
import Canon.Published2.FigureEightShapes
import Canon.Topology.Knot.VolumeConjecture.FigureEightLogHolonomy
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tests for the complete structure of the figure-eight knot complement

* All dihedral angles of the two tetrahedra are `π/3`.
* Among the solutions of the gluing equations it is the only one for which the holonomy of the cusp
  consists of translations (`eq_regular_iff`); the holonomy of one generator decides this
  (`eq_regular_of_holonomy`).
* There are solutions with other tetrahedra.
-/

namespace Published2.FigureEightShapes.Sanity

open Complex FigureEightKnot

/-- The shape parameters in coordinates. -/
theorem shape_eq (t : Fin 2) (i : Fin 3) : regular.shape t i = ⟨1 / 2, √3 / 2⟩ := by
  have h : (Real.pi / 3 * I : ℂ) = (Real.pi / 3 : ℝ) * I := by push_cast; rfl
  change exp (Real.pi / 3 * I) = _
  rw [h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp

/-- All dihedral angles are `π/3`: the two tetrahedra are regular. -/
theorem arg_shape (t : Fin 2) (i : Fin 3) : arg (regular.shape t i) = Real.pi / 3 := by
  have h : (Real.pi / 3 * I : ℂ) = (Real.pi / 3 : ℝ) * I := by push_cast; rfl
  change arg (exp (Real.pi / 3 * I)) = _
  rw [h, arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

/-- The holonomy of the cusp has the derivatives `(z / w)²` and `w (1 - z)` along two generators of
its fundamental group, for the first parameters `z` and `w` of the two tetrahedra.  It consists of
translations, so that the structure is complete, exactly for the regular tetrahedra. -/
theorem eq_regular_iff (s : ShapedIdealTriangulation) :
    s = regular ↔ (s.shape 0 0 / s.shape 1 0) ^ 2 = 1 ∧ s.shape 1 0 * (1 - s.shape 0 0) = 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rintro rfl
    rw [shape_eq, shape_eq]
    constructor
    · rw [div_self fun h => by simpa using congrArg re h, one_pow]
    · apply Complex.ext
      · simp only [mul_re, sub_re, one_re, sub_im, one_im]
        linear_combination h3 / 4
      · simp only [mul_im, sub_re, one_re, sub_im, one_im]
        ring
  · rintro ⟨h1, h2⟩
    have hz := s.im_pos 0 0
    have hw := s.im_pos 1 0
    have hw0 : s.shape 1 0 ≠ 0 := fun h => by simp [h] at hw
    have hzw : s.shape 0 0 = s.shape 1 0 := by
      rw [sq, mul_self_eq_one_iff, div_eq_iff hw0, div_eq_iff hw0, one_mul] at h1
      refine h1.resolve_right fun h => ?_
      rw [h, neg_one_mul, neg_im] at hz
      linarith
    rw [← hzw] at h2
    have key : s.shape 0 0 = ⟨1 / 2, √3 / 2⟩ := by
      generalize s.shape 0 0 = z at h2 hz
      have hre : z.re * (1 - z.re) + z.im * z.im = 1 := by simpa using congrArg re h2
      have him : z.im * (1 - 2 * z.re) = 0 := by
        have := congrArg im h2
        simp only [mul_im, sub_re, one_re, sub_im, one_im] at this
        linear_combination this
      have h : z.re = 1 / 2 := by linarith [(mul_eq_zero.1 him).resolve_left hz.ne']
      have h' : (2 * z.im) ^ 2 = 3 := by
        rw [h] at hre
        linear_combination 4 * hre
      refine Complex.ext h ?_
      rw [← h', Real.sqrt_sq (by linarith)]
      ring
    exact ShapedIdealTriangulation.eq_of_shape_zero s regular (by rw [key, shape_eq])
      (by rw [← hzw, key, shape_eq])

/-- A solution of the gluing equations is the complete one already when the generator of the cusp
with the derivative `w (1 - z)` acts by a translation. -/
theorem eq_regular_of_holonomy (s : ShapedIdealTriangulation)
    (h : s.shape 1 0 * (1 - s.shape 0 0) = 1) : s = regular := by
  have h1 := s.gluing_condition
  have h2 : s.shape 1 0 = s.shape 0 0 := by
    linear_combination (1 - s.shape 0 0 * (s.shape 1 0 - 1)) * h - h1
  have h3 : s.shape 0 0 = exp (Real.pi / 3 * I) := by
    have h4 : (s.shape 0 0 - exp (Real.pi / 3 * I)) *
        (s.shape 0 0 - (1 - exp (Real.pi / 3 * I))) = 0 := by
      rw [h2] at h
      linear_combination -h - Published3.SixthRoot.sq_eq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · have h6 := s.im_pos 0 0
      rw [sub_eq_zero.1 h5, sub_im, one_im, zero_sub, neg_pos] at h6
      exact (h6.not_gt Published3.SixthRoot.im_pos).elim
  exact s.eq_of_shape_zero _ h3 (h2.trans h3)

/-- The logarithmic holonomy parameters of the complete structure vanish. -/
theorem logHolonomy_regular (h : regular.shape 0 0 * regular.shape 1 0 * (regular.shape 0 0 - 1) *
    (regular.shape 1 0 - 1) = 1) : logHolonomy (regular.shape 0 0) (regular.shape 1 0) h = 0 := by
  have h1 := ((eq_regular_iff regular).1 rfl).2
  have h2 : regular.shape 0 0 * (1 - regular.shape 0 0) = 1 := h1
  rw [logHolonomy, h1, h2, log_one, mul_zero]
  rfl

/-- The complete structure can be deformed: there are solutions of the gluing equations with other
tetrahedra, for instance with `z = (1 + √7 i) / 2` and `w = (1 + i) / 2`. -/
theorem exists_ne_regular : ∃ s : ShapedIdealTriangulation, s ≠ regular := by
  have h7 : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨s, -, hs⟩ := exists_of_gluing_condition ⟨1 / 2, √7 / 2⟩ ⟨1 / 2, 1 / 2⟩
    (by positivity) (by norm_num) (by
      have h1 : (⟨1 / 2, √7 / 2⟩ : ℂ) * (⟨1 / 2, √7 / 2⟩ - 1) = -2 := by
        apply Complex.ext
        · simp only [mul_re, sub_re, one_re, sub_im, one_im, neg_re, re_ofNat]
          linear_combination -h7 / 4
        · simp only [mul_im, sub_re, one_re, sub_im, one_im, neg_im, im_ofNat]
          ring
      have h2 : (⟨1 / 2, 1 / 2⟩ : ℂ) * (⟨1 / 2, 1 / 2⟩ - 1) = -1 / 2 := by
        apply Complex.ext <;> norm_num
      rw [h1, h2]
      norm_num)
  refine ⟨s, fun h => ?_⟩
  rw [h, shape_eq] at hs
  have h3 : √3 / 2 = 1 / 2 := congrArg im hs
  have h4 : √3 = 1 := by linarith
  norm_num at h4

end Published2.FigureEightShapes.Sanity
