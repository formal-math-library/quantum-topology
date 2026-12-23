import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Slope
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Smooth

/-!
# The scales of the models can be chosen smoothly

Where the pairings of finitely many slopes with the rows of a framing are positive, the scale below
which the models are in all classes varies smoothly with the slopes and the rows.  So the scales
below it form an open convex set which is never empty, and they may be chosen smoothly.

## Main results

* `TangleGeneral.Higher.contDiffAt_slopeScale`: the scale is smooth.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ} {R B : Matrix (Fin j) (Fin d) ℝ}

/-- **The scale is smooth** in the slopes and the rows where the pairings are positive. -/
theorem contDiffAt_slopeScale {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : WithTop ℕ∞} {x : P} {ι : Type*} [Fintype ι] {R : P → ι → Matrix (Fin j) (Fin d) ℝ}
    {B : P → Matrix (Fin j) (Fin d) ℝ} (hR : ∀ l a b, ContDiffAt ℝ r (fun y ↦ R y l a b) x)
    (hB : ∀ a b, ContDiffAt ℝ r (fun y ↦ B y a b) x) (h : ∀ l, PairsPositively (R x l) (B x)) :
    ContDiffAt ℝ r (fun y ↦ slopeScale (R y) (B y)) x := by
  have hS : ∀ l a b, ContDiffAt ℝ r (fun y ↦ symmPairing (R y l) (B y) a b) x := fun l a b ↦ by
    have hq : ∀ a b, ContDiffAt ℝ r (fun y ↦ (R y l * (B y)ᵀ * (B y * (B y)ᵀ)⁻¹) a b) x :=
      contDiffAt_mul_apply (contDiffAt_mul_apply (hR l) fun a b ↦ hB b a)
        (contDiffAt_inv_apply (contDiffAt_mul_apply hB fun a b ↦ hB b a)
          (isUnit_det_mul_transpose (h l).isUnit_det))
    simp only [symmPairing, Matrix.add_apply, Matrix.transpose_apply]
    exact (hq a b).add (hq b a)
  simp only [slopeScale]
  refine (contDiffAt_const.add (ContDiffAt.sum fun l _ ↦ ?_)).inv
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ slopeBound_nonneg)).ne'
  simp only [slopeBound, Matrix.trace, Matrix.diag_apply]
  exact (contDiffAt_const.mul ((ContDiffAt.sum fun a _ ↦ contDiffAt_inv_apply (hS l)
    (h l).isUnit_det_symmPairing a a).pow 2)).mul
      (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ (hR l a b).pow 2)

end TangleGeneral.Higher
