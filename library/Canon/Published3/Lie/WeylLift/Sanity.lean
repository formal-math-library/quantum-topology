import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Published3.Lie.WeylLift
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the Weyl element

For the standard triple of two by two matrices it is `!![0, 1; -1, 0]`.  For every `sl₂` triple it
conjugates `e` to `-f`, `f` to `-e` and `h` to `-h`, so that it exchanges the eigenvectors of `h` of
opposite eigenvalues.
-/

namespace Published3.WeylLiftSanity

/-- The standard representation. -/
theorem weylElement_matrix :
    weylElement !![0, 1; 0, 0] !![0, 0; 1, 0] = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  have he : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two]
  have hf : (-!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two]
  rw [weylElement, IsNilpotent.exp_eq_sum he, IsNilpotent.exp_eq_sum hf]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ, Matrix.one_fin_two]

variable {A : Type*} [Ring A] [Algebra ℚ A] {e f h : A}

/-- The Weyl element of the zero triple is one. -/
theorem weylElement_zero : weylElement (0 : A) 0 = 1 := by
  simp [weylElement, IsNilpotent.exp_zero]

/-- The Weyl element is invertible. -/
theorem isUnit_weylElement (he : IsNilpotent e) (hf : IsNilpotent f) : IsUnit (weylElement e f) :=
  ((IsNilpotent.isUnit_exp he).mul (IsNilpotent.isUnit_exp hf.neg)).mul (IsNilpotent.isUnit_exp he)

/-- The Weyl element conjugates `e` to `-f`. -/
theorem weylElement_mul_e (he : IsNilpotent e) (hf : IsNilpotent f) (h1 : e * f - f * e = h)
    (h2 : h * e - e * h = (2 : ℚ) • e) (h3 : h * f - f * h = -((2 : ℚ) • f)) :
    weylElement e f * e = -f * weylElement e f :=
  IsNilpotent.exp_triple_mul he hf h1 h2 h3

/-- The two products of three exponentials agree. -/
theorem weylElement_eq (he : IsNilpotent e) (hf : IsNilpotent f) (h1 : e * f - f * e = h)
    (h2 : h * e - e * h = (2 : ℚ) • e) (h3 : h * f - f * h = -((2 : ℚ) • f)) :
    weylElement e f = weylElement (-f) (-e) := by
  have key := IsNilpotent.exp_mul_eq_mul_exp he hf.neg (weylElement_mul_e he hf h1 h2 h3)
  calc weylElement e f = weylElement e f * IsNilpotent.exp e * IsNilpotent.exp (-e) := by
        rw [mul_assoc, IsNilpotent.exp_mul_exp_neg_self he, mul_one]
    _ = weylElement (-f) (-e) := by
        rw [key, weylElement, weylElement, neg_neg, mul_assoc, mul_assoc (IsNilpotent.exp e * _),
          IsNilpotent.exp_mul_exp_neg_self he, mul_one, mul_assoc]

/-- The Weyl element conjugates `f` to `-e`. -/
theorem weylElement_mul_f (he : IsNilpotent e) (hf : IsNilpotent f) (h1 : e * f - f * e = h)
    (h2 : h * e - e * h = (2 : ℚ) • e) (h3 : h * f - f * h = -((2 : ℚ) • f)) :
    weylElement e f * f = -e * weylElement e f := by
  have key := weylElement_mul_e (e := -f) (f := -e) (h := -h) hf.neg he.neg
    (by rw [← h1]; noncomm_ring) (by rw [smul_neg, ← h3]; noncomm_ring)
    (by rw [smul_neg, neg_neg, ← h2]; noncomm_ring)
  rw [← weylElement_eq he hf h1 h2 h3, mul_neg, neg_neg] at key
  rw [neg_mul, ← key, neg_neg]

/-- The Weyl element conjugates `h` to `-h`. -/
theorem weylElement_mul_h (he : IsNilpotent e) (hf : IsNilpotent f) (h1 : e * f - f * e = h)
    (h2 : h * e - e * h = (2 : ℚ) • e) (h3 : h * f - f * h = -((2 : ℚ) • f)) :
    weylElement e f * h = -h * weylElement e f := by
  have hwe := weylElement_mul_e he hf h1 h2 h3
  have hwf := weylElement_mul_f he hf h1 h2 h3
  rw [← h1, mul_sub, ← mul_assoc, ← mul_assoc, hwe, hwf, mul_assoc, mul_assoc, hwe, hwf]
  noncomm_ring

end Published3.WeylLiftSanity
