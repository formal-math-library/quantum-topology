import Canon.AlgebraicTopology.TQFT.Invertible.FreeFermion.Index
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

open ContinuousLinearMap

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Invertible.FreeFermion.Index

/-- `ℝ^{1|1}` as a graded real Hilbert `Cliff_{-1}`-module (freed-hopkins §9.2.3, p. 84):
grading `γ = diag(1, -1)` on `ℝ²` and one odd skew-adjoint generator `e = [[0, -1], [1, 0]]`
with `e² = -1`. This is the irreducible graded `Cliff_{-1}`-module. -/
def cliffMinusOneSuperLine : CliffordGrading (EuclideanSpace ℝ (Fin 2)) 1 where
  γ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![1, -1])
  e _ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![0, -1; 1, 0]
  γ_mul_self := by
    rw [← map_mul, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  star_γ := by
    rw [← map_star]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  e_mul_self _ := by
    rw [← map_mul, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)), ← map_neg]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  star_e _ := by
    rw [← map_star, ← map_neg]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  e_anticomm i j h := absurd (Subsingleton.elim i j) h
  e_odd _ := by
    rw [← map_mul, ← map_mul, ← map_neg]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end QT.Witnesses.AlgebraicTopology.TQFT.Invertible.FreeFermion.Index
