import Canon.CobordismGeneral.Generation.Proofs.Slopes.Rows
import Canon.TangleGeneral.Higher.Proofs.Meets.EndForm

/-!
# The rows up to the axis as slopes

Below the top axis the rows up to the axis of the identity read the coordinates up to the axis, and
those of any matrix are its rows of the directions of the slopes, all of which are timed.  So these
matrices meet the hypotheses on the slopes of moves of framings.

## Main results

* `TangleGeneral.Higher.slopeMatrix_one_mulVec`: the rows of the identity read coordinates.
* `TangleGeneral.Higher.slopeMatrix_mulVec_rowDir`: the rows of a matrix are timed slopes.
* `TangleGeneral.Higher.sub_meetEndFraming_mulVec_last`: the rests vanish along the axis.
-/

open Matrix
open CobordismGeneral.Generation (rowDir val_rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-- The coordinate which a row up to the axis reads. -/
theorem val_slopeRow_rowAt (hp : (p : ℕ) ≤ n) (a : Fin ((p : ℕ) + 1)) :
    (slopeRow (k := k) p (rowAt p a) : ℕ) = k + (n + 1 + a - ((p : ℕ) + 1)) := by
  simp [slopeRow, rowAt, rowCount_of_le hp]

/-- **The rows of the identity read the coordinates up to the axis.** -/
theorem slopeMatrix_one_mulVec (hp : (p : ℕ) ≤ n) (a : Fin ((p : ℕ) + 1))
    {r : Fin (k + (n + 1))} (hr : (r : ℕ) = k + (n + 1) + a - ((p : ℕ) + 1))
    (y : Fin (k + (n + 1)) → ℝ) : (slopeMatrix p 1 *ᵥ y) a = y r := by
  rw [slopeMatrix_mulVec, one_mulVec]
  refine congrArg y (Fin.ext ?_)
  rw [val_slopeRow_rowAt hp, hr]
  omega

/-- **The rows of a matrix are its timed slopes.** -/
theorem slopeMatrix_mulVec_rowDir (hp : (p : ℕ) ≤ n)
    (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (a : Fin ((p : ℕ) + 1))
    (y : Fin (k + (n + 1)) → ℝ) :
    (slopeMatrix p g *ᵥ y) a =
      (Fin.snoc (fun c : Fin (n + 1) ↦ (g *ᵥ y) (Fin.natAdd k c)) 0 : Fin (n + 2) → ℝ)
        (rowDir a) := by
  have hd : (rowDir a : Fin (n + 2)) =
      Fin.castSucc (⟨n + 1 + a - ((p : ℕ) + 1), by omega⟩ : Fin (n + 1)) :=
    Fin.ext (by simp [val_rowDir])
  rw [hd, Fin.snoc_castSucc, slopeMatrix_mulVec]
  exact congrArg (g *ᵥ y) (Fin.ext (val_slopeRow_rowAt hp a))

/-- **The rest after the framing of a map vanishes along the axis.** -/
theorem sub_meetEndFraming_mulVec_last (hp : (p : ℕ) ≤ n)
    {F : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 F L z) (x : Fin (k + (n + 1)) → ℝ) :
    (x - (meetEndFraming F L * dualRows (slopeMatrix p 1) (meetEndFraming F L)) *ᵥ x)
      (Fin.last (k + n)) = 0 := by
  have hu : IsUnit (slopeMatrix p 1 * meetEndFraming F L).det :=
    isUnit_det_mul_framing (pairing_meetEndFraming F L hp h1)
  refine (slopeMatrix_one_mulVec hp (Fin.last (p : ℕ)) (r := Fin.last (k + n))
    (by simp; omega) _).symm.trans ?_
  rw [mulVec_sub, mulVec_mulVec, dualRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  rfl

end TangleGeneral.Higher
