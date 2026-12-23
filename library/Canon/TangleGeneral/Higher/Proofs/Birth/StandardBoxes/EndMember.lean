import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualWalls

/-!
# The end of a move of framings as a member over its plane

At the time one the member of a move of framings has the axis along the last vector of the end
framing, its profile is that of the end and, on the vectors of the plane without axis coordinate,
its form is the model at the end scale.

## Main results

* `TangleGeneral.Higher.IsDualEnds.saddlePath_end`: **the member at the time one.**
-/

open Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsDualEnds

variable {k n i l : ℕ} {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {a₀ : ι} {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) {ax : Fin (k + n)}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  (s : ExtSimplex l) {K : Fin (k + (n + 1)) → ℕ} (lo hi : ∀ a, Fin (K a + 1) → ℝ)

/-- **The member at the time one.** -/
theorem saddlePath_end :
    let M := (h.saddlePath hax hn hR₀).member (s, 1) lo hi
    let e := D.endFraming s.1 *ᵥ Pi.single (Fin.last i) 1
    let P := dualRows (R₀ a₀) (D.endFraming s.1)
    M.speed = (e ax)⁻¹ • e ∧ M.centre = D.centre s.1 - D.centre s.1 ax • M.speed ∧
      (∀ z, z ∈ M.across ↔ D.plane s.1 z = z ∧ z ax = 0) ∧
      (∀ X, M.profile X = D.endProfile (X, s.1)) ∧
      ∀ z, M.form z z = D.endFactor s.1 / 2 * ((z - (D.endFraming s.1 * P) *ᵥ z) ⬝ᵥ
        D.endProduct s.1 *ᵥ (z - (D.endFraming s.1 * P) *ᵥ z) - D.endScale s.1 *
          (P *ᵥ z ⬝ᵥ P *ᵥ z - (P *ᵥ z) (Fin.last i) * (P *ᵥ z) (Fin.last i))) := by
  intro M e P
  have hτ : ContDiff ℝ ∞ fun _ : Fin (l + 1) → ℝ ↦ (1 : ℝ) := contDiff_const
  have hG := h.isDualFields_fieldsAt _ hτ
  set G := D.fieldsAt (fun _ ↦ (1 : ℝ)) R₀ a₀ with hG'
  have hM : M = (hG.isStraightFrame_frame.saddlePath hax hn
      (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1)
      (continuous_readSlopes hG)).member (s, 0) lo hi :=
    h.saddlePath_member hax hn hR₀ hτ s (t := 1) rfl lo hi
  have hz0 : StraightFrame.moveTime (fun _ : Fin (l + 1) ↦ (0 : ℝ)) s.1 = 0 := by
    simp [StraightFrame.moveTime, acrossScale_zero]
  -- the axis
  have hu : IsUnit (G.readRows s.1 * (G.readRows s.1)ᵀ).det := hG.isUnit_det s.1
  have hlift : G.frame.lift s.1 (straightPathAxis (G.frame.rows s.1) (G.frame.axis s.1)
      (pieceClock 1 ((0 : I) : ℝ))) = e := by
    show orthoLift (G.splitForm s.1) (straightPathAxis (G.readRows s.1)
      (dualRow (G.readRows s.1) (Fin.last i)) (pieceClock 1 0)) = _
    rw [pieceClock_zero, straightPathAxis, sub_zero, one_smul, zero_smul, add_zero]
    set v := dualRow (G.readRows s.1) (Fin.last i) with hv'
    obtain ⟨c, hc⟩ : ∃ c, v = (G.readRows s.1)ᵀ *ᵥ c := ⟨_, rfl⟩
    obtain ⟨z, hz₀⟩ := (orthoBasis_span (hG.posDef s.1) (hG.rows_framing s.1)).2.1 c
    have hz : orthoBasis (G.splitForm s.1) *ᵥ ((G.readRows s.1)ᵀ *ᵥ c) = G.framing s.1 *ᵥ z :=
      hz₀
    have hv : G.rows s.1 *ᵥ (G.framing s.1 *ᵥ z) = Pi.single (Fin.last i) 1 := by
      rw [← hz, ← hc]
      show G.rows s.1 *ᵥ (orthoBasis (G.splitForm s.1) *ᵥ v) = _
      rw [mulVec_mulVec]
      exact mulVec_dualRow hu _
    rw [mulVec_mulVec, hG.rows_framing, one_mulVec] at hv
    show orthoBasis (G.splitForm s.1) *ᵥ v = _
    rw [hc, hz, hv]
    simp [G, e, DualEnds.fieldsAt, DualEnds.baseFields, DualEnds.rowClock,
      pieceClock_one (show 0 ≤ 2 by norm_num), dualFramingPath_one]
  have hspeed : M.speed = (e ax)⁻¹ • e := by
    rw [hM, ← hlift]
    rfl
  refine ⟨hspeed, by rw [hM]; rfl, fun z ↦ ?_, fun X ↦ ?_, fun z ↦ ?_⟩
  · rw [hM]
    exact hG.isStraightFrame_frame.acrossMap_eq_self_iff hax hn
      (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1) 0 s z
  · rw [hM]
    show G.frame.profileAt _ X s.1 = _
    simp [StraightFrame.profileAt, pieceClock_zero, G, DualFields.frame, DualEnds.fieldsAt,
      DualEnds.baseFields, DualEnds.formClock, pieceClock_one (show 1 ≤ 2 by norm_num)]
  · rw [hM]
    show G.frame.rawForm _ s.1 z z = _
    have h₁ := h.timedHeight_one (fun _ ↦ (1 : ℝ)) hτ (s := s) rfl ax (D.centre s.1 + z)
    simp only [add_sub_cancel_left] at h₁
    have h₀ : G.frame.timedHeight ax (fun _ ↦ 0) (D.centre s.1 + z, s.1) =
        G.frame.profileAt 0 ((D.centre s.1 + z) ax) s.1 + G.frame.rawForm 0 s.1 z z := by
      simp only [StraightFrame.timedHeight, hz0, StraightFrame.rawForm_apply]
      rw [show G.frame.centre s.1 = D.centre s.1 from rfl, add_sub_cancel_left]
    have h₂ : G.frame.profileAt 0 ((D.centre s.1 + z) ax) s.1 =
        D.endProfile ((D.centre s.1 + z) ax, s.1) := by
      simp [StraightFrame.profileAt, pieceClock_zero, G, DualFields.frame, DualEnds.fieldsAt,
        DualEnds.baseFields, DualEnds.formClock, pieceClock_one (show 1 ≤ 2 by norm_num)]
    rw [h₀, h₂] at h₁
    show G.frame.rawForm 0 s.1 z z = _
    linarith [h₁]

end TangleGeneral.Higher.IsDualEnds
