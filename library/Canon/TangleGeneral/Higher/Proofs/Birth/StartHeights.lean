import Canon.TangleGeneral.Higher.Proofs.Birth.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Birth.RestartChoice
import Canon.TangleGeneral.Higher.Proofs.Birth.StartFields

/-!
# The heights of the models over the start fields

Where a move of framings starts at the fields of a zoomed straight end, the model with factors on
the rows of these fields, at the scale of the old frame and with its weight divided by the last
size, has at all times the height of the zoomed end.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.timedHeight_weightedFrame_eq_zoomed`: **the height.**
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {F : StraightFrame k n i l}
  (h : IsStraightFrame R F) {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  (hpos : ∀ w r, 0 < a w r) {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ} (he : ∀ u c, 0 < e u c)
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {E : DualEnds k n i l}
  (hE : IsDualEnds R₀ a₀ E) {ax : Fin (k + n)} {s : ExtSimplex l}
  (hrows : E.startRows s.1 = F.startRows a e s.1)
  (hproduct : E.startProduct s.1 = F.startProduct a s.1)
  (hcentre : E.centre s.1 = zoomedCentre b a F.centre s.1)
  (hprof : ∀ X, E.startProfile (X, s.1) =
    (F.model (b s.1 ax.castSucc + a s.1 ax.castSucc * X, s.1) - b s.1 (Fin.last (k + n))) /
      a s.1 (Fin.last (k + n)))

include h hpos he hE hrows hproduct hcentre hprof in
/-- **At every time the model over the start has the height of the zoomed end.** -/
theorem IsStraightFrame.timedHeight_weightedFrame_eq_zoomed (w : Fin (l + 1) → ℝ)
    (y : Fin (k + n) → ℝ) :
    ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame F.scale e
        fun u ↦ F.weight u / a u (Fin.last (k + n))).timedHeight ax w (y, s.1) =
      zoomedHeight b a (F.timedHeight ax fun _ ↦ 1) (y, s.1) := by
  set G := E.fieldsAt (fun _ ↦ 0) R₀ a₀ with hG
  obtain ⟨hGrows, hGsplit⟩ := DualEnds.fieldsAt_zero_eq hE s.1
  have hread : G.readRows s.1 = F.startRows a e s.1 * orthoBasis (F.startProduct a s.1) := by
    rw [DualFields.readRows, hGrows, hGsplit, hrows, hproduct]
  have hsplit : G.splitForm s.1 = F.startProduct a s.1 := hGsplit.trans hproduct
  have hpd := h.posDef_startProduct hpos s.1
  refine ((G.timedHeight_weightedFrame w y s.1).trans
    (G.timedHeight_weightedFrame (fun _ ↦ 0) y s.1).symm).trans ?_
  refine StraightFrame.timedHeight_zero_eq_zoomed hpos (B := G.readRows s.1) (he s.1)
    (h.isUnit_det s.1) ((hE.isDualFields_fieldsAt _ contDiff_const).isUnit_det s.1)
    (fun x ↦ ⟨F.lift s.1 x, h.read_lift s.1 x⟩)
    (fun x ↦ ⟨orthoLift (G.splitForm s.1) x,
      orthoRead_orthoLift (hsplit ▸ hpd : (G.splitForm s.1).PosDef) x⟩)
    hcentre (fun X ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) ?_ y
  · refine Eq.trans ?_ (hprof X)
    simp [DualFields.weightedFrame, DualFields.frame, hG, DualEnds.fieldsAt, DualEnds.baseFields,
      DualEnds.formClock, pieceClock_zero]
  · show orthoRead (G.splitForm s.1) z ⬝ᵥ orthoRead (G.splitForm s.1) z = _
    rw [hsplit, h.orthoRead_startProduct_dotProduct hpos]
  · show (diagonal (e s.1) * G.readRows s.1) *ᵥ orthoRead (G.splitForm s.1) z = _
    rw [hsplit, hread, h.factors_startRows_orthoRead hpos he]
  · show _ • birthModelForm _ _ (dualRow (diagonal (e s.1) * G.readRows s.1) (Fin.last i)) = _
    rw [dualRow_diagonal_mul (he s.1),
      birthModelForm_smul_axis _ _ _ (inv_ne_zero (he _ _).ne')]

end TangleGeneral.Higher

end
