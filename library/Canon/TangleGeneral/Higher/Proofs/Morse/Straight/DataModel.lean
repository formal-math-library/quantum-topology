import Canon.TangleGeneral.Higher.Proofs.Morse.Member
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataPath
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedStep

/-!
# The model end of the path of matched data

Over a horizontal plane which holds the axes of the rows the Hessian of the height of a Morse
member, twice the weighted products of the horizontal coordinates, is a model for the second
stretch of the path: positive where the rows vanish and negative on the axes.

## Main definitions

* `TangleGeneral.Higher.axisVectors hj P`: the coordinates of the axes of the rows.
* `TangleGeneral.Higher.modelHessian j Dh`: the Hessian of the model.

## Main results

* `TangleGeneral.Higher.dotProduct_modelHessian`: the weighted products.
* `TangleGeneral.Higher.isAxisModel_modelHessian`: it is a model.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- The coordinates of the axes of the rows, read by coordinates of the plane. -/
def axisVectors (hj : j ≤ n) (P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ) :
    Matrix (Fin (n + 1)) (Fin j) ℝ :=
  P.submatrix id fun i ↦ (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc

/-- The Hessian of the height of a Morse member along a plane. -/
def modelHessian (j : ℕ) (Dh : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (2 : ℝ) • (Dhᵀ * diagonal (morseWeight k n j) * Dh)

/-- It gives the weighted products. -/
theorem dotProduct_modelHessian (Dh : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ)
    (u v : Fin (n + 1) → ℝ) : u ⬝ᵥ modelHessian j Dh *ᵥ v =
      2 * ∑ r, morseWeight k n j r * ((Dh *ᵥ u) r * (Dh *ᵥ v) r) := by
  rw [modelHessian, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
  simp only [dotProduct, mulVec_diagonal]
  exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by ring)

variable (hj : j ≤ n) {L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
  {P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} (hPL : P * L = 1)
  (hlast : ∀ a, L (Fin.last (k + n)) a = 0)
  (haxis : ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → ∃ v, L *ᵥ v = Pi.single r.castSucc 1)

include hj hPL haxis in
/-- The axes in the plane: only their rows are not zero. -/
theorem mulVec_axisVectors (c : Fin j → ℝ) (r : Fin (k + n)) :
    (L.submatrix Fin.castSucc id *ᵥ (axisVectors hj P *ᵥ c)) r =
      if h : k + n ≤ (r : ℕ) + j then c ⟨(r : ℕ) + j - (k + n), by omega⟩ else 0 := by
  have e : ∀ i : Fin j, (L * axisVectors hj P).col i =
      Pi.single (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc 1 := fun i ↦ by
    obtain ⟨v, hv⟩ := haxis ⟨k + n - j + i, by omega⟩ (by simp; omega)
    have hc : (axisVectors hj P).col i =
        P *ᵥ Pi.single (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc 1 := by
      simp [axisVectors]
      rfl
    have hL : L *ᵥ (axisVectors hj P).col i = (L * axisVectors hj P).col i := rfl
    rw [← hL, hc, ← hv, mulVec_mulVec (v) P L, hPL, one_mulVec]
  have hval : (L.submatrix Fin.castSucc id *ᵥ (axisVectors hj P *ᵥ c)) r =
      ∑ i : Fin j, c i * (Pi.single (M := fun _ ↦ ℝ)
        (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc 1) r.castSucc := by
    rw [show (L.submatrix Fin.castSucc id *ᵥ (axisVectors hj P *ᵥ c)) r =
      (L *ᵥ (axisVectors hj P *ᵥ c)) r.castSucc from rfl, mulVec_mulVec]
    simp only [← e, mulVec, dotProduct, Matrix.col_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hval]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(r : ℕ) + j - (k + n), by omega⟩ (fun b _ hb ↦ ?_) (by simp)]
    · rw [Pi.single_apply, if_pos (Fin.ext (by simp; omega)), mul_one]
    · rw [Pi.single_apply, if_neg fun e' ↦ hb (Fin.ext ?_), mul_zero]
      simp [Fin.ext_iff] at e'
      simp
      omega
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Pi.single_apply, if_neg fun e' ↦ h ?_, mul_zero]
    simp [Fin.ext_iff] at e'
    omega

/-- The values of the rows. -/
theorem lastRows_mulVec (hj : j ≤ n) (Dh : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ)
    (u : Fin (n + 1) → ℝ) (i : Fin j) :
    (lastRows Dh hj *ᵥ u) i = (Dh *ᵥ u) ⟨k + n - j + i, by omega⟩ := rfl

/-- Where the rows vanish so do the coordinates of negative weight. -/
theorem apply_eq_zero_of_lastRows (hj : j ≤ n) (Dh : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ)
    {u : Fin (n + 1) → ℝ} (hu : lastRows Dh hj *ᵥ u = 0) (r : Fin (k + n))
    (hr : k + n ≤ (r : ℕ) + j) : (Dh *ᵥ u) r = 0 := by
  have := congrFun hu ⟨(r : ℕ) + j - (k + n), by omega⟩
  rw [lastRows_mulVec hj] at this
  rwa [show (⟨k + n - j + ((r : ℕ) + j - (k + n)), by omega⟩ : Fin (k + n)) = r from
    Fin.ext (by simp; omega)] at this

include hPL hlast in
/-- The horizontal coordinates vanish only at zero. -/
theorem submatrix_mulVec_ne_zero {u : Fin (n + 1) → ℝ} (hu : u ≠ 0) :
    L.submatrix Fin.castSucc id *ᵥ u ≠ 0 := fun h ↦ hu <| by
  have hz : L *ᵥ u = 0 := funext fun r ↦ by
    induction r using Fin.lastCases with
    | last => simp [mulVec, dotProduct, hlast]
    | cast r => exact congrFun h r
  rw [← one_mulVec u, ← hPL, ← mulVec_mulVec, hz, mulVec_zero]

include hPL hlast haxis in
/-- **The Hessian of the model is one for the path.** -/
theorem isAxisModel_modelHessian :
    IsAxisModel (lastRows (L.submatrix Fin.castSucc id) hj) (axisVectors hj P)
      (modelHessian j (L.submatrix Fin.castSucc id)) := by
  have hone : lastRows (L.submatrix Fin.castSucc id) hj * axisVectors hj P = 1 := by
    refine ext_of_mulVec_single fun i ↦ funext fun a ↦ ?_
    rw [← mulVec_mulVec, lastRows_mulVec hj, mulVec_axisVectors hj hPL haxis,
      dif_pos (by simp; omega),
      one_mulVec]
    exact congrArg _ (Fin.ext (by simp; omega))
  refine ⟨hone, ?_, fun u hu hne ↦ ?_, fun c hc ↦ ?_⟩
  · simp [modelHessian, transpose_mul, Matrix.mul_assoc]
  · rw [dotProduct_modelHessian]
    refine mul_pos two_pos (Member.sum_morseWeight_pos (fun r hr ↦ ?_)
      (submatrix_mulVec_ne_zero hPL hlast hne))
    by_cases h : k + n ≤ (r : ℕ) + j
    · exact apply_eq_zero_of_lastRows hj _ hu r h
    · rw [morseWeight_other hj h] at hr
      have : (0 : ℝ) < 40 * ((n : ℝ) + 1) := by positivity
      linarith
  · rw [dotProduct_modelHessian]
    refine mul_neg_of_pos_of_neg two_pos (Member.sum_morseWeight_neg (fun _ r hr ↦ ?_)
      (submatrix_mulVec_ne_zero hPL hlast fun h0 ↦ hc ?_))
    · rw [mulVec_axisVectors hj hPL haxis, dif_neg hr]
    · rw [← one_mulVec c, ← hone, ← mulVec_mulVec, h0, mulVec_zero]

end TangleGeneral.Higher
