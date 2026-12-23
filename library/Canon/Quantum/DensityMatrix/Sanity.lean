import Canon.Quantum.DensityMatrix
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Tests for density matrices and energies

A probability distribution gives a diagonal density matrix and a unit vector a pure one; trace two,
or a negative weight, or a matrix that is not Hermitian, fails. The energy of a distribution for a
diagonal Hamiltonian is the mean, that of a pure state is `⟪ψ, H ψ⟫`, and the order of the factors
and the transpose are pinned down by an off-diagonal example. For a Hermitian operator and a state
the whole trace is real and is the energy, and a positive operator has non-negative energy.
-/

namespace Quantum.DensityMatrixTest

open scoped ComplexOrder
open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A probability distribution is a density matrix. -/
theorem isDensityMatrix_diagonal (p : κ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    IsDensityMatrix (Matrix.diagonal fun i => (p i : ℂ)) := by
  refine ⟨Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.2 (h0 i), ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, h1, Complex.ofReal_one]

/-- A unit vector gives a pure state. -/
theorem isDensityMatrix_pure (ψ : EuclideanSpace ℂ κ) (h : ‖ψ‖ = 1) :
    IsDensityMatrix (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = 1 := by simp [h]
  simp only [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
    ← Complex.mul_conj] at this
  simpa [Matrix.trace, Matrix.vecMulVec_apply] using this

/-- The identity on two levels has trace two and is no state. -/
theorem not_isDensityMatrix_one : ¬ IsDensityMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  fun h => by simpa using h.trace_eq_one

/-- A weight may not be negative. -/
theorem not_isDensityMatrix_negative :
    ¬ IsDensityMatrix (Matrix.diagonal ![(2 : ℂ), -1]) := fun h => by
  have := h.posSemidef.diag_nonneg (i := 1)
  simp [Complex.le_def] at this
  linarith

/-- A state is Hermitian. -/
theorem not_isDensityMatrix_upper : ¬ IsDensityMatrix !![(1 : ℂ), 1; 0, 0] := fun h => by
  have := congrFun (congrFun h.posSemidef.isHermitian 0) 1
  simp [Matrix.conjTranspose_apply] at this

/-- The energy of a distribution for a diagonal Hamiltonian is the mean of its values. -/
theorem energy_diagonal (p e : κ → ℝ) :
    energy (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (e i : ℂ)))
      (Matrix.diagonal fun i => (p i : ℂ)) = ∑ i, e i * p i := by
  simp [energy, Matrix.trace_diagonal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]

/-- The energy of a pure state is `⟪ψ, H ψ⟫`. -/
theorem energy_pure (H : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ κ) :
    energy H (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)) = (inner ℂ ψ (H ψ) : ℂ).re := by
  obtain ⟨A, rfl⟩ : ∃ A, H = Matrix.toEuclideanCLM (𝕜 := ℂ) A :=
    ⟨_, ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply H).symm⟩
  simp [energy, Matrix.mul_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- An off-diagonal example: the trace pairs the entry `(0, 1)` of one factor with the entry
`(1, 0)` of the other. -/
theorem energy_offDiagonal :
    energy (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; -Complex.I, 0])
      !![(1 / 2 : ℂ), -Complex.I / 4; Complex.I / 4, 1 / 2] = -1 / 2 := by
  simp [energy, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  norm_num

/-- For a Hermitian Hamiltonian and a state `Tr (H ρ)` is real, and it is the energy. -/
theorem trace_eq_energy {H : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hH : IsSelfAdjoint H) {ρ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm H * ρ).trace = (energy H ρ : ℂ) := by
  obtain ⟨A, rfl⟩ : ∃ A, H = Matrix.toEuclideanCLM (𝕜 := ℂ) A :=
    ⟨_, ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply H).symm⟩
  have hA : A.conjTranspose = A := by
    refine EquivLike.injective (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)) ?_
    rw [← Matrix.star_eq_conjTranspose, map_star]
    exact hH
  have h : star (A * ρ).trace = (A * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hρ.posSemidef.isHermitian.eq,
      Matrix.trace_mul_comm]
  simpa [energy] using (Complex.conj_eq_iff_re.1 h).symm

/-- A positive operator has non-negative energy in every positive semidefinite matrix. -/
theorem energy_nonneg {H : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} (hH : H.IsPositive)
    {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) : 0 ≤ energy H ρ := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ
  have h : energy H (∑ i, Matrix.vecMulVec (v i) (star (v i))) =
      ∑ i, energy H (Matrix.vecMulVec (v i) (star (v i))) := by
    simp [energy, Matrix.mul_sum, Matrix.trace_sum]
  rw [h]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [show v i = (WithLp.toLp 2 (v i)).ofLp from rfl, energy_pure]
  exact hH.re_inner_nonneg_right _

end Quantum.DensityMatrixTest
