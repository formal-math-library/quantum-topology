/-
Tests for the matrices of the annular differential.
-/
import Canon.Khovanov.AnnularComplex.Sanity
import Canon.Published2.AnnularKhovanov.Matrix

/-!
# Tests for the matrices of the annular differential

The matrices square to zero and together they are the annular differential. For the closure of the
braid with two strands and one crossing the matrix in degree zero has two entries `1`.
-/

namespace Published2.AnnularKhovanov.MatrixSanity

open Diagram Diagram.Example KhovanovB KhovanovB.AnnularComplexSanity

variable (A : AnnularPD) (k : ℤ)

/-- Value. The entries are those of the Khovanov differential. -/
theorem annularMatrix_apply (x y : {x : EnhancedState A.toPD // kDegree A x = k}) :
    annularMatrix A k x y = incidence A.toPD x.1 y.1 := by
  rw [annularMatrix, Matrix.of_apply, annularDifferential, kComponent_single, x.2, y.2, add_zero,
    if_pos rfl]
  rfl

/-- Property. The annular differential of any chain, at a generator of degree `k`, is given by the
matrix. -/
theorem annularDifferential_apply (f : EnhancedState A.toPD → ℤ)
    (y : {x : EnhancedState A.toPD // kDegree A x = k}) :
    annularDifferential ℤ A f y.1 = Matrix.vecMul (fun x => f x.1) (annularMatrix A k) y := by
  simp only [Matrix.vecMul, dotProduct, annularMatrix_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => kDegree A x = k) (by simp)
    fun x => f x * incidence A.toPD x y.1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.of_apply, add_zero, y.2, eq_comm (a := k)]
  split_ifs
  · rfl
  · exact mul_zero _

/-- Property. The matrices square to zero. -/
theorem annularMatrix_mul_self : annularMatrix A k * annularMatrix A k = 0 := by
  ext x y
  have h := congrFun (LinearMap.congr_fun (annularDifferential_sq ℤ A) (Pi.single x.1 1)) y.1
  exact (annularDifferential_apply A k _ y).symm.trans h

/-- Example. In degree zero, the matrix of the closed braid with two strands and one crossing sends
each of the two generators with different labels on the essential circles to `v₋`. -/
theorem annularMatrix_braid :
    annularMatrix annularBraid 0 ⟨braidGen false [1], by decide⟩ ⟨braidGen true [1], by decide⟩ = 1 ∧
      annularMatrix annularBraid 0 ⟨braidGen false [2], by decide⟩ ⟨braidGen true [1], by decide⟩ = 1 ∧
      annularMatrix annularBraid 0 ⟨braidGen true [], by decide⟩ = 0 := by
  refine ⟨?_, ?_, funext fun y => ?_⟩
  · rw [annularMatrix_apply]; decide
  · rw [annularMatrix_apply]; decide
  · rw [annularMatrix_apply]; revert y; decide

/-- Example. In the top degree the matrix of the closed braid vanishes. -/
theorem annularMatrix_braid_two : annularMatrix annularBraid 2 = 0 := by
  ext x y
  rw [annularMatrix_apply, Matrix.zero_apply]
  revert x y
  decide

end Published2.AnnularKhovanov.MatrixSanity
