import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Tests for the coordinate ring of the special linear group

Under the bijection of points with matrices of determinant one, convolution is the product of
matrices, the counit the identity and the antipode the inverse.
-/

noncomputable section

namespace HopfAlgebra.SpecialLinearGroupSanity

open Matrix TensorProduct HopfAlgebra

variable {k : Type} [CommRing k] {n : ℕ} {R : Type} [CommRing R] [Algebra k R]

/-- The matrix of the values of a point. -/
def valueMatrix (f : SpecialLinearFunctions k n →ₐ[k] R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ f (SpecialLinearFunctions.entry k n i j)

/-- The convolution of points is the product of their matrices. -/
theorem valueMatrix_mul (f g : SpecialLinearFunctions k n →ₐ[k] R) :
    valueMatrix (WithConv.toConv f * WithConv.toConv g).ofConv = valueMatrix f * valueMatrix g := by
  ext i j
  simp only [valueMatrix, Matrix.of_apply, AlgHom.convMul_apply, Matrix.mul_apply]
  rw [show Coalgebra.comul (R := k) (SpecialLinearFunctions.entry k n i j) =
    ∑ l, SpecialLinearFunctions.entry k n i l ⊗ₜ[k] SpecialLinearFunctions.entry k n l j from
      SpecialLinearFunctions.comulAlg_entry k n i j]
  simp [map_sum]

/-- The counit is the identity matrix. -/
theorem valueMatrix_counit :
    valueMatrix (Bialgebra.counitAlgHom k (SpecialLinearFunctions k n)) =
      (1 : Matrix (Fin n) (Fin n) k) :=
  Matrix.ext fun i j ↦ SpecialLinearFunctions.counitAlg_entry k n i j

/-- The antipode is the inverse matrix. -/
theorem valueMatrix_antipode (f : SpecialLinearFunctions k n →ₐ[k] R) (i j : Fin n) :
    f (HopfAlgebra.antipode k (SpecialLinearFunctions.entry k n i j)) =
      adjugate (valueMatrix f) i j := by
  rw [show HopfAlgebra.antipode k (SpecialLinearFunctions.entry k n i j) =
    adjugate (SpecialLinearFunctions.generic k n) i j from
      SpecialLinearFunctions.antipodeAlg_entry k n i j]
  exact congrFun (congrFun (AlgHom.map_adjugate f (SpecialLinearFunctions.generic k n)) i) j

/-- The comultiplication of the upper entry follows the rows of the first factor. -/
theorem comul_entry_upper :
    Coalgebra.comul (R := ℚ) (SpecialLinearFunctions.entry ℚ 2 0 1) =
      SpecialLinearFunctions.entry ℚ 2 0 0 ⊗ₜ[ℚ] SpecialLinearFunctions.entry ℚ 2 0 1 +
        SpecialLinearFunctions.entry ℚ 2 0 1 ⊗ₜ[ℚ] SpecialLinearFunctions.entry ℚ 2 1 1 := by
  rw [show Coalgebra.comul (R := ℚ) (SpecialLinearFunctions.entry ℚ 2 0 1) = _ from
    SpecialLinearFunctions.comulAlg_entry ℚ 2 0 1, Fin.sum_univ_two]

end HopfAlgebra.SpecialLinearGroupSanity

end
