import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Maps
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.SlopeData

/-!
# Slope classes at shifted points

The differential of a shift of a horizontal coordinate is the shear by the differential of the
shift function.  So at the shifted point the mark carried by it lies in a meet of slope classes
exactly when that covector brings the point into each.

## Main definitions

* `TangleGeneral.Higher.shiftCovector W s y`: the differential of the shift function as a covector.

## Main results

* `TangleGeneral.Higher.IsShift.timesMatrix_shiftMaps_zero`: the matrix which carries the marks.
* `TangleGeneral.Higher.IsShift.good_joinMeet_shiftPoint_iff`: the meets of classes there.
-/

open Set Matrix HigherBord
open TangleGeneral.Continuous (MarkCondition)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n j l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l} {c : Fin (k + n)}
  {W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ}

/-- The differential of a shift function at a position, as a covector. -/
def shiftCovector (W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ) (s : ExtSimplex l)
    (y : Fin (k + (n + 1)) → ℝ) : Fin (k + (n + 1)) → ℝ :=
  fun i ↦ fderiv ℝ (fun y ↦ W (y, s)) y (Pi.single i 1)

/-- Its value on a vector is the differential's. -/
theorem shiftCovector_dotProduct (W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ)
    (s : ExtSimplex l) (y u : Fin (k + (n + 1)) → ℝ) :
    shiftCovector W s y ⬝ᵥ u = fderiv ℝ (fun y ↦ W (y, s)) y u := by
  conv_rhs => rw [pi_eq_sum_univ' u, map_sum]
  simp [shiftCovector, dotProduct, mul_comm]

namespace IsShift

variable (hW : IsShift I c.castSucc W)
include hW

/-- It is increasing along the axis. -/
theorem neg_one_lt_shiftCovector (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    -1 < shiftCovector W s y c.castSucc :=
  hW.slope y s

/-- The differential of the shift is the shear by the covector. -/
theorem fderiv_shiftPoint_apply (s : ExtSimplex l) (y u : Fin (k + (n + 1)) → ℝ) :
    fderiv ℝ (shiftPoint c.castSucc W s) y u = coordShearMatrix c (shiftCovector W s y) *ᵥ u := by
  rw [(hW.hasFDerivAt_shiftPoint s y).fderiv, coordShearMatrix_mulVec, shiftCovector_dotProduct]
  simp [← Pi.single_smul']
  rfl

omit hW in
/-- The maps at the stage one have the matrix of the shear. -/
theorem timesMatrix_shiftMaps_zero (W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ)
    (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    timesMatrix (shiftMaps c.castSucc W s y 0) = coordShearMatrix c (shiftCovector W s y) := by
  refine Matrix.ext fun (i b : Fin (k + (n + 1))) ↦ ?_
  have h : (fun x ↦ (EuclideanSpace.single (Sum.inr b) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) (Sum.inr x)) = Pi.single b 1 :=
    funext fun x ↦ by simp [Pi.single_apply]
  have hb := congrFun (coordShearMatrix_mulVec c (shiftCovector W s y) (Pi.single b 1)) i
  rw [Matrix.mulVec_single_one] at hb
  refine Eq.trans ?_ hb.symm
  rw [shiftMaps_zero, shiftCovector_dotProduct, timesMatrix, Matrix.of_apply, timesEuclid_apply_inr]
  refine (congrArg (fun z ↦ shearTimes c.castSucc (fderiv ℝ (fun y ↦ W (y, s)) y) z i) h).trans ?_
  simp [shearTimes_apply, ← Pi.single_smul']
  rfl

/-- The shift is smooth in the position. -/
theorem contDiff_shiftPoint (s : ExtSimplex l) : ContDiff ℝ ∞ (shiftPoint c.castSucc W s) := by
  obtain ⟨G, hG, hGW⟩ := hW.smooth
  unfold shiftPoint
  simp only [← hGW]
  exact contDiff_id.add ((hG.comp (contDiff_id.prodMk contDiff_const)).smul contDiff_const)

omit hW in
/-- It keeps the last time. -/
theorem shiftPoint_last (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    shiftPoint c.castSucc W s y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)) :=
  shiftPoint_apply_of_ne (Fin.castSucc_lt_last c).ne' s y

variable {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
  {w : Mark k n} (s : ExtSimplex l)

/-- **The meets of slope classes at a shifted point.** -/
theorem good_joinMeet_shiftPoint_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} :
    (MarkCondition.joinMeet (filtrationCondition k n j) (fun i ↦ slopeCondition k n (g i) j)
      (fun _ ↦ rfl) {v}).Good (changeTimes (shiftPoint c.castSucc W s) '' U)
        (changeTimes (shiftPoint c.castSucc W s) e)
        (w.pushMatrix (coordShearMatrix c (shiftCovector W s e.2))) ↔
      ∀ i ∈ v, IsShearGood (g i) j c (shiftCovector W s e.2) U e w :=
  good_joinMeet_changeTimes_iff (hW.contDiff_shiftPoint s)
    (hW.isShift_shiftBack.contDiff_shiftPoint s) (hW.shiftPoint_shiftBack s)
    (hW.shiftPoint_shiftPoint_shiftBack s) (shiftPoint_last s)
    (hW.neg_one_lt_shiftCovector s e.2) (hW.fderiv_shiftPoint_apply s e.2)

end IsShift

end TangleGeneral.Higher
