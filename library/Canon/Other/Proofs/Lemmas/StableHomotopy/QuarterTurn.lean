import Canon.Other.Proofs.Lemmas.StableHomotopy.AuxiliaryCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneTurn

/-!
# A quarter turn as a permutation after a matrix that fixes the first coordinate

Moving the first coordinate to the last place is, up to an orthogonal matrix that fixes the first
coordinate, the quarter turn of the plane of these two coordinates.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix

variable {n q : ℕ}

/-- If a bijection of the coordinates takes the last one to the first, its matrix times that of an
orthogonal matrix fixing the first coordinate is the quarter turn of the plane of both. -/
theorem exists_succMatrix_quarterTurn (hne : (0 : Fin (q + 1)) ≠ Fin.last q)
    (e : Fin (q + 1) ≃ Fin (n + 1)) (he : e.symm 0 = Fin.last q) :
    ∃ A : Matrix (Fin n) (Fin q) ℝ, Aᵀ * A = 1 ∧ (succMatrix A)ᵀ * succMatrix A = 1 ∧
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix e id * succMatrix A =
        planeTurn 0 (Fin.last q) (Real.pi / 2) := by
  set T : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := planeTurn 0 (Fin.last q) (Real.pi / 2) with hT
  let B : Matrix (Fin (n + 1)) (Fin (q + 1)) ℝ := T.submatrix e.symm id
  let A : Matrix (Fin n) (Fin q) ℝ := B.submatrix Fin.succ Fin.succ
  have horth : Tᵀ * T = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin _) ℝ).1 (planeTurn_mem hne _)
  have hBB : Bᵀ * B = 1 := by
    simp only [B]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm _, horth,
      Matrix.submatrix_id_id]
  have hlast : ∀ j, T (Fin.last q) j = if (0 : Fin (q + 1)) = j then 1 else 0 := fun j => by
    simp only [hT, planeTurn, planeGenerator, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    by_cases h0 : (0 : Fin (q + 1)) = j
    · subst h0; simp [hne, hne.symm]
    · by_cases hl : Fin.last q = j
      · subst hl; simp [hne, hne.symm]
      · simp [h0, hl, Ne.symm h0, Ne.symm hl, hne.symm]
  have hfirst : ∀ i, i ≠ Fin.last q → T i 0 = 0 := fun i hi => by
    have e' := congrFun (planeTurn_mulVec_left hne (Real.pi / 2)) i
    simp [Matrix.mulVec_single, hi] at e'
    simpa [hT] using e'
  have hB : B = succMatrix A := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      simp only [B, Matrix.submatrix_apply, id_eq, he, hlast]
      cases j using Fin.cases <;> simp [succMatrix, (Fin.succ_ne_zero _).symm]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [B, Matrix.submatrix_apply, id_eq]
        rw [hfirst _ fun e' => Fin.succ_ne_zero i (e.symm.injective (e'.trans he.symm))]
        simp [succMatrix]
      | succ j => simp [succMatrix, A]
  refine ⟨A, ?_, hB ▸ hBB, ?_⟩
  · rw [← succMatrix_submatrix (Aᵀ * A), ← transpose_succMatrix_mul, ← hB, hBB]
    exact Matrix.submatrix_one _ (Fin.succ_injective _)
  · rw [← hB]
    ext i j
    simp [B, Matrix.mul_apply, Matrix.one_apply]

end StableHomotopy

end Canon

end
