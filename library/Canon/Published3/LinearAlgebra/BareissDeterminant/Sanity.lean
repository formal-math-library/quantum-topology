/-
Tests of the determinant by fraction-free elimination.
-/
import Mathlib.Tactic
import Canon.Lemmas.Links3.LinearAlgebra.BareissDeterminant
import Canon.Published3.LinearAlgebra.BareissDeterminant

/-!
# The determinant by fraction-free elimination, tested

The elimination gives the determinant of every square matrix, and it is carried out on matrices of
integers with and without exchanges of rows.
-/

namespace Published3.BareissDeterminantSanity

/-- Property. The elimination gives the determinant. -/
theorem bareissDet_eq {R : Type*} [EuclideanDomain R] [DecidableEq R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : bareissDet A = A.det :=
  bareissDet_eq_det A

/-- Property. When the corner entry is not zero, the first round needs no exchange. -/
theorem bareissPivot_succ {R : Type*} [EuclideanDomain R] [DecidableEq R] {n : ℕ} (p : R)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hA : A 0 0 ≠ 0) :
    bareissPivot (n + 1) p A = bareissPivot n (A 0 0) (bareissRound p A) := by
  have h : (List.finRange (n + 1)).find? (fun i => A i 0 ≠ 0) = some 0 := by
    simp [List.finRange_succ, hA]
  rw [bareissPivot, h]
  simp

/-- Value. A matrix of integers of size three. The rounds have the pivots `2`, `2` and `4`. -/
theorem bareissDet_three : bareissDet (!![2, 1, 1; 4, 3, 3; 8, 7, 9] : Matrix _ _ ℤ) = 4 := by
  decide +kernel

/-- Value. An exchange of rows changes the sign. -/
theorem bareissDet_exchange : bareissDet (!![0, 1; 1, 0] : Matrix _ _ ℤ) = -1 := by
  decide +kernel

/-- Value. A matrix with dependent rows. -/
theorem bareissDet_singular : bareissDet (!![1, 2, 3; 2, 4, 6; 5, 1, 1] : Matrix _ _ ℤ) = 0 := by
  decide +kernel

/-- Value. The empty matrix has the determinant `1`. -/
theorem bareissDet_empty : bareissDet (!![] : Matrix _ _ ℤ) = 1 :=
  rfl

end Published3.BareissDeterminantSanity
