/-
Tests of matrix units.
-/
import Canon.Published2.MatrixUnits
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of matrix units

The matrices with a single entry `1` are a system of matrix units, for which the decomposition gives
the entries of a matrix back.  In general it takes the units of the system to these matrices and the
elements of the commutant to scalar matrices.  The complex numbers have no `2 × 2` matrix units, and
a system that is conjugate to the standard one need not be self-adjoint.
-/

namespace Published2.MatrixUnitsSanity

open Matrix StarSubalgebra

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A]

/-- The matrices with a single entry `1` are a system of matrix units. -/
theorem isMatrixUnits_single : IsMatrixUnits fun i j : ι => single i j (1 : A) where
  mul_eq i j k := by simp
  mul_eq_zero i j k l h := by simp [h]
  sum_eq_one := by
    ext i j
    simp [Matrix.sum_apply, single_apply, one_apply, ite_and, eq_comm]
  star_eq i j := by simp [star_eq_conjTranspose]

variable {R : Type*} [CommSemiring R] [StarRing R] [Algebra R A] [StarModule R A] {e : ι → ι → A}

/-- For the standard units the decomposition gives the entries of a matrix back, as scalar
matrices. -/
theorem matrixEquiv_single_apply (a : Matrix ι ι A) (i j : ι) :
    ((isMatrixUnits_single (ι := ι) (A := A)).matrixEquiv R a i j : Matrix ι ι A) =
      scalar ι (a i j) := by
  ext k l
  show (∑ m, single m i 1 * a * single j m 1 : Matrix ι ι A) k l = _
  simp [Matrix.sum_apply, single_mul_mul_single, single_apply, diagonal_apply, ite_and]

/-- The decomposition takes the units of the system to the matrices with a single entry `1`. -/
theorem matrixEquiv_apply_unit (h : IsMatrixUnits e) (i j : ι) :
    h.matrixEquiv R (e i j) = single i j 1 := by
  rw [← StarAlgEquiv.eq_symm_apply]
  let C := centralizer R (Set.range fun p : ι × ι => e p.1 p.2)
  show e i j = ∑ p, ∑ q, (((single i j 1 : Matrix ι ι C) p q : C) : A) * e p q
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    simp [single_apply_of_ne, hq.symm]
  · simp
  · intro p _ hp
    simp [single_apply_of_ne, hp.symm]
  · simp

/-- The decomposition takes the elements of the commutant to the scalar matrices. -/
theorem matrixEquiv_apply_coe (h : IsMatrixUnits e)
    (c : centralizer R (Set.range fun p : ι × ι => e p.1 p.2)) :
    h.matrixEquiv R (c : A) = scalar ι c := by
  rw [← StarAlgEquiv.eq_symm_apply]
  show (c : A) = ∑ p, ∑ q, ((scalar ι c : Matrix ι ι (centralizer R _)) p q : A) * e p q
  have hp : ∀ p, ∑ q, ((scalar ι c : Matrix ι ι (centralizer R _)) p q : A) * e p q = c * e p p :=
    fun p => by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [hq.symm]
      · simp
  simp_rw [hp, ← Finset.mul_sum, h.sum_eq_one, mul_one]

/-- The complex numbers have no system of `2 × 2` matrix units. -/
theorem not_exists_isMatrixUnits_complex : ¬ ∃ e : Fin 2 → Fin 2 → ℂ, IsMatrixUnits e := by
  rintro ⟨e, h⟩
  have h01 : e 0 0 = e 1 1 := by rw [← h.mul_eq 0 1 0, mul_comm, h.mul_eq]
  have h0 : e 1 1 = 0 := by
    rw [← h.mul_eq 1 1 1, ← h01]
    nth_rw 2 [h01]
    exact h.mul_eq_zero 0 0 1 1 zero_ne_one
  have h1 := h.sum_eq_one
  rw [Fin.sum_univ_two, h01, h0, add_zero] at h1
  exact zero_ne_one h1

/-- The system that is conjugate to the standard one by `!![1, 1; 0, 1]` is not self-adjoint. -/
theorem not_isMatrixUnits_conj : ¬ IsMatrixUnits fun i j : Fin 2 =>
    !![1, 1; 0, 1] * single i j 1 * (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h1 := congrFun (congrFun (h.star_eq 0 0) 1) 0
  simp [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, single_apply] at h1

end Published2.MatrixUnitsSanity
