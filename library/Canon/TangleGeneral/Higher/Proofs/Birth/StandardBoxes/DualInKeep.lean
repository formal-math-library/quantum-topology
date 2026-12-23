import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualIn
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNewPart

/-!
# The path after the move at the time one

At the time one the member of the path of a move of framings is that of the frame of its end.

## Main results

* `TangleGeneral.Higher.IsDualEnds.saddlePath_member_one`: the path at the time one.
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {ι : Type} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {a₀ : ι} {ax : Fin (k + n)}

namespace IsDualEnds

variable {l : ℕ} {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) (hax : (ax : ℕ) + 1 = k + n)
  (hn : 0 < n)
  (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
include h hax hn hR₀

/-- At the time one the member of the path is that of the frame. -/
theorem saddlePath_member_one (s : ExtSimplex l) {K : Fin (k + (n + 1)) → ℕ}
    (lo hi : ∀ a, Fin (K a + 1) → ℝ) :
    (h.saddlePath hax hn hR₀).member (s, 1) lo hi =
      ((h.isDualFields_fieldsAt (StraightFrame.moveTime fun _ ↦ 1)
          (DualEnds.contDiff_moveTime _)).isStraightFrame_frame.saddlePath hax hn
        (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1)
        (continuous_readSlopes (h.isDualFields_fieldsAt _ (DualEnds.contDiff_moveTime _)))).member
          (s, 0) lo hi :=
  h.saddlePath_member hax hn hR₀ (DualEnds.contDiff_moveTime _) s
    (by simp [StraightFrame.moveTime, acrossScale_one]) lo hi

end IsDualEnds

end TangleGeneral.Higher
