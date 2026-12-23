import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope.Condition
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataPath
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedStep

/-!
# Matched marks in a frame chart

Where the vectors of an orthonormal frame have given coordinates in a frame of the plane and the
Hessian in a chart of them is a form read there, a mark has its data in the slope class of the
identity at the step of index `j`, with that index, exactly when it is matched with some rows for
this form and the rows of the plane scaled as its weights do.

## Main results

* `TangleGeneral.Higher.IsMatchedMark.isSlopeStep`: matched marks give the data.
-/

open Matrix Set Canon.Bordism CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {hj : j ≤ n} {S : Set (Canon.Bordism.Ambient (n + 1))}
  {x : Canon.Bordism.Ambient (n + 1)} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} {w : Mark k n}
  {L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
  {E H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
  (hL : ∀ i r, (L * E) r i = coordVector (k := k) (f i) r)
  (hH : ∀ u v, (criticalData c (readLabels w f)).hessian u v = (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ v))

include hf hL in
/-- The product of the mark on the plane in the frame. -/
theorem transpose_mul_product_mul : Eᵀ * (Lᵀ * w.2.1.1 * L) * E = 1 := by
  ext a b
  rw [show Eᵀ * (Lᵀ * w.2.1.1 * L) * E = (L * E)ᵀ * (w.2.1.1 * (L * E)) by
    simp only [transpose_mul, Matrix.mul_assoc]]
  refine Eq.trans ?_ (hf.weightedDot_eq a b)
  simp only [weightedDot, Matrix.mul_apply, transpose_apply, hL, dotProduct, mulVec]

include hL in
/-- The recorded coordinates of the frame are the scaled ones of the plane. -/
theorem normalFrame_eq_mul (i : Fin (n + 1)) (r : Fin (k + n)) : normalFrame w.2.2 f i r =
    (diagonal (fun r : Fin (k + n) ↦ Real.exp (w.2.2 r.castSucc / 2)) *
      L.submatrix Fin.castSucc id * E) r i := by
  show Real.exp (w.2.2 r.castSucc / 2) * coordVector (k := k) (f i) r.castSucc = _
  rw [Matrix.mul_assoc, diagonal_mul, ← hL i r.castSucc]
  rfl

/-- The scaled last rows. -/
theorem lastRows_diagonal_submatrix (hj : j ≤ n) (t : Fin (k + (n + 1)) → ℝ) :
    lastRows (diagonal (fun r : Fin (k + n) ↦ Real.exp (t r.castSucc / 2)) *
      L.submatrix Fin.castSucc id) hj =
      scaledRows hj t (lastRows (L.submatrix Fin.castSucc id) hj) := by
  ext i a
  simp [lastRows, scaledRows, diagonal_mul]

include hc in
/-- The data of the labels with recorded coordinates are regular. -/
theorem isRegular_slopeData_criticalData (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    (slopeData g (criticalData c (slopeLabels w f))).IsRegular :=
  have h := Generation.isRegular_criticalData hc.contDiffAt_snd (readLabels w f)
  ⟨h.hessian_eq, h.transpose_eq, h.cubic_smul⟩

include hH in
/-- Their Hessian is the form in the frame. -/
theorem hessianMatrix_slopeData_criticalData :
    (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
      (criticalData c (slopeLabels w f))).hessianMatrix = Eᵀ * H * E :=
  Matrix.ext fun a b ↦ by
    show (criticalData c (readLabels w f)).hessian (Pi.single a 1) (Pi.single b 1) = _
    rw [hH, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]
    rfl

include hf hc hL hH in
/-- **Matched marks give the data.** -/
theorem IsMatchedMark.isSlopeStep {β : Matrix (Fin j) (Fin (n + 1)) ℝ}
    (h : IsMatchedMark hj (scaledRows hj w.2.2 (lastRows (L.submatrix Fin.castSucc id) hj)) β H L
      w) :
    IsSlopeStep (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) j
      (criticalData c (slopeLabels w f)) := by
  refine isSlopeStep_of_isMatchedForm (α := Matrix.of w.1 * L) (E := E)
    (isRegular_slopeData_criticalData hc 1) hj
    (by rw [lastRows_diagonal_submatrix]; exact h.isMatchedForm) h.isCompatible
    (transpose_mul_product_mul hf hL) (fun i u hu ↦ ?_) (hessianMatrix_slopeData_criticalData hH)
    (fun a ↦ ?_) (normalFrame_eq_mul hL)
  · rw [← h.agree i u hu, ← mulVec_mulVec]
    rfl
  · funext i
    show w.1 a ⬝ᵥ coordVector (k := k) (f i) = _
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, dotProduct, Matrix.of_apply, ← hL]

end TangleGeneral.Higher
