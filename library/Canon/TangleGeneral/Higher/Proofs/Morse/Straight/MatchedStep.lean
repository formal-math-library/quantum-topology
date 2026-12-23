import Canon.TangleGeneral.Higher.Proofs.Classes.Slope
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedData

/-!
# Matched forms lie in the aligned class of the step

For the identity matrix of the horizontal coordinates the slope of a recorded frame reads the
last rows.  So where a form in coordinates of a plane is matched with rows for the last `j`
horizontal coordinates of the plane, with a compatible product and agreeing covectors, the data
in every frame orthonormal for the product lie in the aligned class of the step of index `j`.

## Main definitions

* `TangleGeneral.Higher.lastRows Lh hj`: the last rows of a plane.

## Main results

* `TangleGeneral.Higher.lastRows_mulVec_eq_slope`: the slope reads the rows.
* `TangleGeneral.Higher.isSlopeStep_of_isMatchedForm`: the data are in the class.
-/

open Matrix CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- The last `j` horizontal coordinates of a plane. -/
def lastRows (Lh : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ) (hj : j ≤ n) :
    Matrix (Fin j) (Fin (n + 1)) ℝ :=
  Lh.submatrix (fun i ↦ ⟨k + n - j + i, by omega⟩) id

/-- **The slope of a recorded frame reads the last rows** of the plane. -/
theorem lastRows_mulVec_eq_slope {J : CriticalData (n + 1) (FramedLabel (k + n) n)} (hj : j ≤ n)
    {Lh : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ} {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hframe : ∀ i r, J.label.2 i r = (Lh * E) r i) (u : Fin (n + 1) → ℝ) (i : Fin j) :
    (lastRows Lh hj *ᵥ (E *ᵥ u)) i =
      (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) J).slope u (rowDir i) := by
  have hd : (rowDir i : Fin (n + 1)) = Fin.castSucc ⟨n + i - j, by omega⟩ :=
    Fin.ext (by simp [Generation.val_rowDir])
  have hidx : Fin.natAdd k (⟨n + i - j, by omega⟩ : Fin n) =
      (⟨k + n - j + i, by omega⟩ : Fin (k + n)) := Fin.ext (by simp; omega)
  show _ = frameMap (rowVectors 1 J.label.2) u (rowDir i)
  rw [frameMap_apply, hd]
  simp only [Finset.sum_apply, Pi.smul_apply, rowVectors, Fin.snoc_castSucc, one_mulVec,
    smul_eq_mul, hframe, hidx]
  rw [mulVec_mulVec]
  simp only [mulVec, dotProduct, lastRows, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- **The data are in the aligned class of the step.** -/
theorem isSlopeStep_of_isMatchedForm {J : CriticalData (n + 1) (FramedLabel (k + n) n)}
    (hJ : (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) J).IsRegular) (hj : j ≤ n)
    {Lh : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ} {α : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {β : Matrix (Fin j) (Fin (n + 1)) ℝ} {H g E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsMatchedForm (lastRows Lh hj) β H) (hg : IsCompatible β H g) (hE : Eᵀ * g * E = 1)
    (hα : ∀ (i : Fin j) (w : Fin (n + 1) → ℝ), (∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ w = 0) →
      (α *ᵥ w) (i.castLE (hj.trans n.le_succ)) = (β *ᵥ w) i)
    (hH : (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) J).hessianMatrix = Eᵀ * H * E)
    (hlabel : ∀ a, J.label.1 a = (α * E) a)
    (hframe : ∀ i r, J.label.2 i r = (Lh * E) r i) :
    IsSlopeStep (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) j J := by
  set J' := slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) J
  have hR := lastRows_mulVec_eq_slope (J := J) hj hframe
  obtain ⟨hm, hs⟩ := isMorse_and_isMorseSlope_of_isMatchedForm hJ hj h hg hE hH hR fun i w hw ↦ by
    rw [← hα i (E *ᵥ w) hw, mulVec_mulVec]
    exact congrArg (· ⬝ᵥ w) (hlabel (i.castLE (hj.trans n.le_succ)))
  refine Or.inr ⟨Or.inl ⟨j, le_rfl, hm⟩, hs, fun i hi hin _ P hP ↦
    ⟨fun u hu hneg _ ↦ ?_, fun v hPv hv hker ↦ ?_⟩⟩
  · subst hi
    exact hs hj P hP u hu hneg
  exfalso
  obtain ⟨_, M, hM, hneg, hpos, -⟩ := (CriticalData.isMorse_iff hJ).1 hm
  have hinj : J'.hessianMatrix *ᵥ v = 0 := funext fun a ↦ by
    have := hker (Pi.single a 1)
    rw [hJ.hessian_eq, dotProduct_mulVec, ← mulVec_transpose, hJ.transpose_eq] at this
    simpa using this
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hv
  have hQ : J'.hessianMatrix *ᵥ (M *ᵥ v) = 0 := by
    rw [mulVec_mulVec, hM.commute, ← mulVec_mulVec, hinj, mulVec_zero]
  rcases eq_or_ne (M *ᵥ v) 0 with h0 | h0
  · have := hpos v h0 hv0
    simp [hinj] at this
  · have := hneg (M *ᵥ v) (by rw [mulVec_mulVec, hM.mul_self]) h0
    simp [hQ] at this

end TangleGeneral.Higher
