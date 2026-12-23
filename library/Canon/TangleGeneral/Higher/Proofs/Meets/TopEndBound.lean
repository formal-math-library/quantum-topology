import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNewPart
import Canon.TangleGeneral.Higher.Proofs.Meets.TopBoundSet

/-!
# Second derivatives allowed at the end of a straight move at the top axis

At the end of a straight move the axis is along the dual vector of the last row, so it makes no
angle with this vector and every second derivative is allowed, with no bound.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.mem_boundSet_endFrame_top`: **all second derivatives are
  allowed at the end.**
-/

open Matrix Set HigherBord CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n n l} (h : IsStraightFrame R F)
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {ax : Fin (k + n)}
  {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ} {t : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
include h

/-- **All second derivatives are allowed at the end**, with the rows factors times the covectors
on the plane and the slopes with a time those of the matrices. -/
theorem mem_boundSet_endFrame_top {s : ExtSimplex l} (a₀ : ι)
    (hax : ∀ x, F.lift s.1 x ax = (R s.1 a₀ *ᵥ x) (Fin.last n))
    {e : Fin (n + 1) → ℝ} (he : ∀ a, 0 < e a)
    (hrows : ∀ a : Fin (n + 1), rowProjection (F.rows s.1) *ᵥ ℓ s a = (e a)⁻¹ • F.rows s.1 a)
    (hslope : ∀ a x (b : Fin (n + 1)), n + 1 ≤ n + (b : ℕ) →
      F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      e b * (R s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ fun r ↦
        Real.exp (t s r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir b)) (c : ℝ) :
    (s, c) ∈ F.endFrame.boundSet ax g ℓ t := by
  refine h.endFrame.mem_boundSet_top a₀ hax he hrows hslope fun _ y _ hy ↦ ?_
  have hl : 0 < F.lift s.1 (dualRow (F.rows s.1) (Fin.last n)) ax := by
    rw [hax]
    exact h.endFrame.axis_rise s.1 a₀
  have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [e])
  simp only [StraightFrame.endFrame, sub_self, zero_dotProduct, zero_mul]
  exact mul_pos (pow_pos (mul_pos hl hl) 2) (dotProduct_self_pos hy₀)

end TangleGeneral.Higher.IsStraightFrame
