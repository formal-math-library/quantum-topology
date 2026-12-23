/-
Tests for the R-matrix of the Kauffman bracket.
-/
import Canon.Published3.QuantumSl2.BracketRMatrix
import Canon.Lemmas.QuantumSl2.Fundamental
import Canon.QuantumGroup.JimboRMatrix.Sanity

/-!
# Tests for the R-matrix of the Kauffman bracket

The skein relation of the bracket, the value of a loop, the braid relation, and the comparisons
with the braiding of the fundamental module of quantum `sl₂` and with Jimbo's R-matrix.
-/

namespace Published3.BracketRMatrixSanity

open Matrix
open scoped TensorProduct

section CommRing

variable {k : Type*} [CommRing k] (A : kˣ)

/-- The weights of a positive crossing: both strands keep their states with the weight `A` when
these are equal; different states cross over with the weight `A⁻¹`; and the lower states `-+` may
also stay in place, with the weight `A - A⁻³`. -/
theorem val_apply (c d a b : Fin 2) :
    (bracketRMatrix A).1 (c, d) (a, b) =
      if (c, d) = (a, b) then (if a = b then (A : k) else if a = 1 then A - (A⁻¹ ^ 3 : kˣ) else 0)
      else if (c, d) = (b, a) then ((A⁻¹ : kˣ) : k) else 0 := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;> rfl

/-- The skein relation of the Kauffman bracket: `A R - A⁻¹ R⁻¹ = A² - A⁻²`. -/
theorem skein :
    (A : k) • (bracketRMatrix A).1 - ((A⁻¹ : kˣ) : k) • (bracketRMatrix A)⁻¹.1 =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) := by
  have h := A.mul_inv
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [bracketRMatrix, finProdFinEquiv]
  · ring
  · linear_combination (A : k) ^ 2 * h
  · linear_combination -((A⁻¹ : kˣ) : k) ^ 2 * h
  · ring

/-- The matrix `U = A (R - A)` of the second smoothing, a cup above a cap. -/
def cupCap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  (A : k) • ((bracketRMatrix A).1 - (A : k) • 1)

/-- A closed loop has the value `-A² - A⁻²`. -/
theorem loop_value :
    cupCap A * cupCap A = (-(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) • cupCap A := by
  have h := A.mul_inv
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [cupCap, bracketRMatrix, finProdFinEquiv, Matrix.mul_apply, Fintype.sum_prod_type]
  · linear_combination (-((A : k) * (A⁻¹ : kˣ)) - 1) * h
  · linear_combination -((A⁻¹ : kˣ) : k) ^ 2 * h
  · linear_combination -((A⁻¹ : kˣ) : k) ^ 2 * h
  · linear_combination ((A : k) * (A⁻¹ : kˣ) ^ 5 - 1 - A * (A⁻¹ : kˣ) - (A * (A⁻¹ : kˣ)) ^ 2) * h

/-- The braid relation for three strands, entry by entry. -/
theorem braid (i j l i' j' l' : Fin 2) :
    ∑ x, ∑ y, ∑ z, (bracketRMatrix A).1 (i, j) (x, y) * (bracketRMatrix A).1 (y, l) (z, l') *
        (bracketRMatrix A).1 (x, z) (i', j') =
      ∑ x, ∑ y, ∑ z, (bracketRMatrix A).1 (j, l) (x, y) * (bracketRMatrix A).1 (i, x) (i', z) *
        (bracketRMatrix A).1 (z, y) (j', l') := by
  have h := A.mul_inv
  simp only [Fin.sum_univ_two, val_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases i' <;> fin_cases j' <;>
    fin_cases l' <;> simp
  · linear_combination
      -((A : k) - (A⁻¹ : kˣ) ^ 3) * ((A⁻¹ : kˣ) : k) ^ 2 * h
  · linear_combination
      ((A : k) - (A⁻¹ : kˣ) ^ 3) * ((A⁻¹ : kˣ) : k) ^ 2 * h

/-- It is the matrix of Jimbo's R-matrix for `N = 2` at `q = A²`, multiplied by `A⁻¹`. -/
theorem eq_jimboRMatrix :
    (bracketRMatrix A).1 =
      LinearMap.toMatrix ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2)))
        ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2)))
        (((A⁻¹ : kˣ) : k) • QuantumGroup.jimboRMatrix (A ^ 2) 2) := by
  have h := A.mul_inv
  ext ⟨c, d⟩ ⟨a, b⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, Pi.basisFun_apply,
    Pi.basisFun_apply, LinearMap.smul_apply, val_apply]
  rcases lt_trichotomy a b with hab | rfl | hab
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
    rw [QuantumGroup.JimboRMatrixSanity.apply_lt _ hab]
    fin_cases c <;> fin_cases d <;> simp
  · rw [QuantumGroup.JimboRMatrixSanity.apply_same]
    fin_cases a <;> fin_cases c <;> fin_cases d <;> simp
    all_goals linear_combination -(A : k) * h
  · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
    rw [QuantumGroup.JimboRMatrixSanity.apply_gt _ hab]
    fin_cases c <;> fin_cases d <;> simp
    linear_combination -(A : k) * h

end CommRing

/-- It is the braiding of the fundamental module of quantum `sl₂` at `q = A²`. -/
theorem eq_braidingMatrix {k : Type*} [Field k] (A : kˣ) :
    (bracketRMatrix A).1 = QuantumSl2.WeightModuleB.braidingMatrix
      (QuantumSl2.stdModule (A ^ 2)) (QuantumSl2.stdModule (A ^ 2)) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  refine Eq.trans ?_ (QuantumSl2.WeightModuleB.braidingMatrix_stdModule_apply A c d a b).symm
  rw [val_apply]
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [QuantumSl2.WeightModuleB.lam]
  field_simp

end Published3.BracketRMatrixSanity
