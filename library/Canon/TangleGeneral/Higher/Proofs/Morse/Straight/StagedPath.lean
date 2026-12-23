import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataModel
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Staged

/-!
# The matrices of a saddle at its centre

At the centre of a saddle graph the plane, its coordinates, the tilt, the Hessian and the rows are
matrices, smooth in the parameter, and the Hessian is matched with the rows.

## Main definitions

* `TangleGeneral.Higher.matrixForm A`: the form of a matrix.
* `TangleGeneral.Higher.SaddleGraph.planeMatrix`, `coordMatrix`, `hessianMatrix`, `rowsMatrix`:
  the data at the centre.

## Main results

* `TangleGeneral.Higher.SaddleGraph.isMatchedForm_hessianMatrix`: the data are matched.
* `TangleGeneral.Higher.SaddleGraph.contDiff_planeMatrix`, `contDiff_hessian_zero`: smoothness.
-/

open Matrix Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l m : ℕ}

/-- The bilinear form of a matrix. -/
def matrixForm (M : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ a, ∑ b, M a b • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) a).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) b)

/-- Its values. -/
theorem matrixForm_apply (M : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    matrixForm M u v = u ⬝ᵥ M *ᵥ v := by
  simp [matrixForm, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]

/-- A bilinear map is the form of the matrix of its values on the axes. -/
theorem matrixForm_of_apply_single (B : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ) :
    matrixForm (Matrix.of fun a b ↦ B (Pi.single a 1) (Pi.single b 1)) = B := by
  ext u v
  conv_rhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
  simp only [matrixForm_apply, dotProduct, mulVec, Matrix.of_apply, map_sum, map_smul,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l) (hj : j ≤ n) (s : ExtSimplex l)

/-- The frame of the plane, as a matrix. -/
def planeMatrix : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ :=
  (Γ.frame s).toLinearMap.toMatrix'

/-- The coordinates of the plane, as a matrix. -/
def coordMatrix : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ :=
  (leftInverse (Γ.frame s)).toLinearMap.toMatrix'

/-- The tilt at the centre, as a matrix. -/
def tiltMatrix : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ :=
  (Γ.restSlope 0 s).toLinearMap.toMatrix'

/-- The Hessian at the centre, as a matrix. -/
def hessianMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦ Γ.hessian s 0 (Pi.single a 1) (Pi.single b 1)

/-- The rows of the plane. -/
def rowsMatrix : Matrix (Fin j) (Fin (n + 1)) ℝ :=
  lastRows ((Γ.planeMatrix s).submatrix Fin.castSucc id) hj

/-- The coordinates read the frame. -/
theorem coordMatrix_mul_planeMatrix : Γ.coordMatrix s * Γ.planeMatrix s = 1 := by
  rw [coordMatrix, planeMatrix, ← LinearMap.toMatrix'_comp,
    show (leftInverse (Γ.frame s)).toLinearMap.comp (Γ.frame s).toLinearMap = LinearMap.id from
      LinearMap.ext (leftInverse_apply (Γ.injective_frame s)), LinearMap.toMatrix'_id]

/-- They do not see the tilt. -/
theorem coordMatrix_mul_tiltMatrix : Γ.coordMatrix s * Γ.tiltMatrix s = 0 := by
  rw [coordMatrix, tiltMatrix, ← LinearMap.toMatrix'_comp,
    show (leftInverse (Γ.frame s)).toLinearMap.comp (Γ.restSlope 0 s).toLinearMap = 0 from
      LinearMap.ext fun w ↦ Γ.leftInverse_restSlope 0 w s, map_zero]

/-- The plane is horizontal. -/
theorem planeMatrix_last (a : Fin (n + 1)) : Γ.planeMatrix s (Fin.last (k + n)) a = 0 := by
  simp [planeMatrix, LinearMap.toMatrix'_apply, Γ.frame_last]

include hj in
/-- It holds the axes of the rows. -/
theorem exists_planeMatrix_mulVec_eq (r : Fin (k + n)) (hr : k + n ≤ (r : ℕ) + j) :
    ∃ v, Γ.planeMatrix s *ᵥ v = Pi.single r.castSucc 1 := by
  obtain ⟨v, hv⟩ := Γ.exists_row_axis s hj r hr
  exact ⟨v, by rw [planeMatrix, LinearMap.toMatrix'_mulVec]; exact hv⟩

/-- The rows vanish exactly on the others. -/
theorem rowsMatrix_mulVec_eq_zero_iff (u : Fin (n + 1) → ℝ) :
    Γ.rowsMatrix hj s *ᵥ u = 0 ↔ u ∈ Γ.others s := by
  have hval : ∀ r : Fin (k + n), ((Γ.planeMatrix s).submatrix Fin.castSucc id *ᵥ u) r =
      Γ.frame s u r.castSucc := fun r ↦ by
    rw [show ((Γ.planeMatrix s).submatrix Fin.castSucc id *ᵥ u) r =
      (Γ.planeMatrix s *ᵥ u) r.castSucc from rfl, planeMatrix, LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨fun h r hr ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · by_cases hrow : k + n ≤ (r : ℕ) + j
    · rw [← hval]
      exact apply_eq_zero_of_lastRows hj _ h r hrow
    · rw [morseWeight_other hj hrow] at hr
      have : (0 : ℝ) < 40 * ((n : ℝ) + 1) := by positivity
      linarith
  · rw [rowsMatrix, lastRows_mulVec hj, hval]
    refine h _ ?_
    rw [morseWeight_row hj (by simp; omega)]
    norm_num

/-- It is the form of its matrix. -/
theorem matrixForm_hessianMatrix : matrixForm (Γ.hessianMatrix s) = Γ.hessian s 0 :=
  matrixForm_of_apply_single _

/-- **The data at the centre are matched.** -/
theorem isMatchedForm_hessianMatrix :
    IsMatchedForm (Γ.rowsMatrix hj s) (Γ.rowsMatrix hj s) (Γ.hessianMatrix s) := by
  have hval : ∀ u v, u ⬝ᵥ Γ.hessianMatrix s *ᵥ v = Γ.hessian s 0 u v := fun u v ↦ by
    rw [← matrixForm_apply, matrixForm_hessianMatrix]
  have hsymm : (Γ.hessianMatrix s)ᵀ = Γ.hessianMatrix s :=
    Matrix.ext fun a b ↦ Γ.hessian_symm s 0 _ _
  have hneg : ∀ z, z ≠ 0 → z ∈ Γ.negatives s → Γ.hessian s 0 z z < 0 := fun z hz hz' ↦
    Γ.hessian_neg s 0 z hz hz'
  have hdet : IsUnit (Γ.hessianMatrix s).det := by
    refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun x y he ↦ ?_)
    by_contra hne
    have h0 : Γ.hessianMatrix s *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
    have hz : ∀ w, Γ.hessian s 0 (x - y) w = 0 := fun w ↦ by
      rw [Γ.hessian_symm s 0, ← hval, h0, dotProduct_zero]
    exact (hneg _ (sub_ne_zero.2 hne) fun w _ ↦ hz w).ne (hz _)
  have hRW := (isAxisModel_modelHessian hj (Γ.coordMatrix_mul_planeMatrix s) (Γ.planeMatrix_last s)
    (Γ.exists_planeMatrix_mulVec_eq hj s)).mul_eq_one
  refine isMatchedForm_of_signs hsymm (fun u hu hne ↦ ?_)
    (V := (Γ.hessianMatrix s)⁻¹ * (Γ.rowsMatrix hj s)ᵀ) fun c hc ↦ ?_
  · rw [hval]
    exact Γ.hessian_pos s 0 u hne ((Γ.rowsMatrix_mulVec_eq_zero_iff hj s u).1 hu)
  set z := ((Γ.hessianMatrix s)⁻¹ * (Γ.rowsMatrix hj s)ᵀ) *ᵥ c
  have hHz : Γ.hessianMatrix s *ᵥ z = (Γ.rowsMatrix hj s)ᵀ *ᵥ c := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [hval]
  refine hneg z (fun h0 ↦ hc ?_) fun y hy ↦ ?_
  · rw [h0, mulVec_zero] at hHz
    have := congrArg ((axisVectors hj (Γ.coordMatrix s))ᵀ *ᵥ ·) hHz
    simp only [mulVec_zero, mulVec_mulVec, ← transpose_mul] at this
    rw [show Γ.rowsMatrix hj s * axisVectors hj (Γ.coordMatrix s) = 1 from hRW, transpose_one,
      one_mulVec] at this
    exact this.symm
  · rw [Γ.hessian_symm s 0, ← hval, hHz, dotProduct_mulVec, vecMul_transpose,
      (Γ.rowsMatrix_mulVec_eq_zero_iff hj s y).2 hy, zero_dotProduct]

section Smooth

/-- The frames are smooth in every entry. -/
theorem contDiff_planeMatrix (a : Fin (k + (n + 1))) (b : Fin (n + 1)) :
    ContDiff ℝ ∞ fun y ↦ Γ.planeMatrix (toSimplex y) a b := by
  simp only [planeMatrix, LinearMap.toMatrix'_apply]
  exact (contDiff_pi.1 (Γ.contDiff_frame.clm_apply contDiff_const) a :)

/-- So are the coordinates. -/
theorem contDiff_coordMatrix (a : Fin (n + 1)) (b : Fin (k + (n + 1))) :
    ContDiff ℝ ∞ fun y ↦ Γ.coordMatrix (toSimplex y) a b := by
  simp only [coordMatrix, LinearMap.toMatrix'_apply]
  exact (contDiff_pi.1 (Γ.contDiff_leftInverse_frame.clm_apply contDiff_const) a :)

/-- The tilts at the centres are smooth. -/
theorem contDiff_restSlope_zero : ContDiff ℝ ∞ fun y ↦ Γ.restSlope 0 (toSimplex y) :=
  ContDiff.fderiv (f := fun y v ↦ Γ.rest v (toSimplex y)) (n := ∞)
    (Γ.contDiff_rest.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const le_rfl

/-- So are the Hessians there. -/
theorem contDiff_hessian_zero : ContDiff ℝ ∞ fun y ↦ Γ.hessian (toSimplex y) 0 := by
  have hh : ContDiff ℝ ∞ fun p : (Fin (l + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      Γ.height (toSimplex p.1) p.2 :=
    (contDiff_apply ℝ ℝ (Fin.last (k + n))).comp
      (Γ.contDiff_rest.comp (contDiff_snd.prodMk contDiff_fst))
  have h1 : ContDiff ℝ ∞ fun p : (Fin (l + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      fderiv ℝ (Γ.height (toSimplex p.1)) p.2 :=
    ContDiff.fderiv (f := fun (p : (Fin (l + 1) → ℝ) × (Fin (n + 1) → ℝ)) v ↦
      Γ.height (toSimplex p.1) v) (n := ∞) (hh.comp (contDiff_fst.fst.prodMk contDiff_snd))
      contDiff_snd le_rfl
  exact ContDiff.fderiv (f := fun y v ↦ fderiv ℝ (Γ.height (toSimplex y)) v) (n := ∞) h1
    contDiff_const le_rfl

end Smooth

end SaddleGraph

end TangleGeneral.Higher
