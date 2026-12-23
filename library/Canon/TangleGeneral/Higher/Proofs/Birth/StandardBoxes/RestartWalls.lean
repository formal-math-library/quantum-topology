import Canon.TangleGeneral.Higher.Proofs.Birth.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Birth.RestartChoice
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.PathNatural

/-!
# Walls of the stages before a move of framings

Where the reference slope restricted by the projections reads the horizontal coordinates with a
time, the frame restarted at the start of a move of framings has the saddles of a straight move, so
between walls it is placed.  The raise before it has at each time the members of the restart at
the time zero with the form times the weight over the one at the end of the zoom.  A form scaled up
keeps walls, so the raise is placed between walls of that restart with the weight of the zoomed end.

## Main definitions

* `TangleGeneral.Higher.DualEnds.withStartFactor`: another factor at the start.
* `TangleGeneral.Higher.IsDualEnds.restartPath`: **the saddles of the restarted frame.**

## Main results

* `TangleGeneral.Higher.IsWalled.smul_form`: forms scaled up keep walls.
* `TangleGeneral.Higher.IsDualEnds.isPlanePlaced_restart_of_walled`: **the restart is placed.**
* `TangleGeneral.Higher.IsDualEnds.isPlanePlaced_raised_of_walled`: **so is the raise.**
-/

open Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {p : Fin (n + 1)}

/-- **A form times a number at least one keeps walls.** -/
theorem IsWalled.smul_form {K : Fin (k + (n + 1)) → ℕ} {side : ∀ a, Fin (K a + 1) → Bool}
    {B : WallBudget} {M : BoxMember k n K} (h : IsWalled p side B M) {t : ℝ} (ht : 1 ≤ t) :
    IsWalled p side B { M with form := t • M.form } :=
  have h0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
  { h with
    symm := fun z z' ↦ by simp [h.symm z z']
    neg := fun z hz hst r hr ↦ by
      have e := h.neg z hz (fun w hw hw' ↦ by simpa [h0] using hst w hw hw') r hr
      have e₀ : M.form z z ≤ 0 :=
        e.trans (neg_nonpos.2 (mul_nonneg h.steep_pos.le (sq_nonneg _)))
      show t * M.form z z ≤ _
      nlinarith [mul_nonneg (sub_nonneg.2 ht) (neg_nonneg.2 e₀)]
    confined := fun z hz hw hH ↦ h.confined z hz hw <| by
      refine le_trans ?_ hH
      show _ ≤ |t * M.form z z|
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans ht)]
      exact le_mul_of_one_le_left (abs_nonneg _) ht }

/-- Ends with another factor at the start. -/
def DualEnds.withStartFactor (E : DualEnds k n i l) (μ : (Fin (l + 1) → ℝ) → ℝ) :
    DualEnds k n i l :=
  { E with startFactor := μ }

namespace IsDualEnds

variable {ι : Type} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {E : DualEnds k n i l} (h : IsDualEnds R₀ a₀ E)

include h in
/-- They keep the hypotheses. -/
theorem withStartFactor {μ : (Fin (l + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ₀ : ∀ u, 0 < μ u) :
    IsDualEnds R₀ a₀ (E.withStartFactor μ) :=
  { h with
    contDiff_startFactor := hμ
    startFactor_pos := hμ₀ }

variable {sc : (Fin (l + 1) → ℝ) → ℝ} {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}
  {P : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hsc : ContDiff ℝ ∞ sc) (hsc₀ : ∀ u, 0 < sc u) (he : ContDiff ℝ ∞ e) (he₀ : ∀ u b, 0 < e u b)
  (hP : ∀ u, P u * P u = P u ∧ (P u)ᵀ * E.startProduct u = E.startProduct u * P u ∧
    E.startRows u * P u = E.startRows u)
  (hsmall : ∀ u, sc u ≤ slopeScale
    (fun a ↦ diagonal (e u)⁻¹ * (R₀ a * P u * orthoBasis (E.startProduct u)))
    (diagonal (e u) * (E.startRows u * orthoBasis (E.startProduct u))))
  {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hPc : ∀ a b, Continuous fun s : ExtSimplex l ↦ P s.1 a b)
  (hPreads : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ y, ((R₀ a₀ * P s.1) *ᵥ y) a = y r)

include hPreads in
omit [Fintype ι] in
/-- The restricted slope reads the coordinates in the coordinates of the fields. -/
theorem restrictedSlopes_reads (G : DualFields k n i l) (s : ExtSimplex l) (a : Fin (i + 1))
    (r : Fin (k + n)) (ha : i + 1 ≤ n + a) (hr : (r : ℕ) = k + n + a - (i + 1))
    (x : Fin (k + n) → ℝ) :
    (G.restrictedSlopes R₀ P s.1 a₀ *ᵥ x) a = G.frame.lift s.1 x r := by
  show ((R₀ a₀ * P s.1 * orthoBasis _) *ᵥ x) a = _
  rw [← mulVec_mulVec]
  exact hPreads s a r ha hr _

include hPc in
/-- It varies continuously. -/
theorem continuous_restrictedSlopes {G : DualFields k n i l}
    (hG : IsDualFields R₀ G) (a : Fin (i + 1)) (b : Fin (k + n)) :
    Continuous fun s : ExtSimplex l ↦ G.restrictedSlopes R₀ P s.1 a₀ a b := by
  simp only [DualFields.restrictedSlopes, Matrix.mul_apply]
  exact continuous_finsetSum _ fun c _ ↦
    (continuous_finsetSum _ fun d _ ↦ continuous_const.mul (hPc d c)).mul
      ((contDiff_orthoBasis hG.contDiff_splitForm hG.posDef_splitForm c b).continuous.comp
        continuous_subtype_val)

/-- **The saddles of the restarted frame.** -/
def restartPath : SaddlePath k n (ExtSimplex l) I :=
  (h.isStraightFrame_restart hsc hsc₀ he he₀ hP hsmall).saddlePath (a₀ := a₀) hax hn
    (restrictedSlopes_reads hPreads _)
    (continuous_restrictedSlopes hPc (h.isDualFields_fieldsAt _ contDiff_const))

/-- **They are saddles.** -/
theorem isSaddle_restartPath (hp : (p : ℕ) = i) :
    (h.restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads).IsSaddle p
      (straightRestSign n i) :=
  (h.isStraightFrame_restart hsc hsc₀ he he₀ hP hsmall).isSaddle_saddlePath hax hn _ hp _

/-- Their profiles are that of the start. -/
theorem restartPath_profile (s : ExtSimplex l) (τ : I) (X : ℝ) :
    (h.restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads).profile (X, (s, τ)) =
      E.startProfile (X, s.1) := by
  simp [restartPath, IsStraightFrame.saddlePath, StraightFrame.profileAt, DualFields.restartFrame,
    DualFields.frame, DualEnds.fieldsAt, DualEnds.baseFields, DualEnds.formClock, pieceClock_zero]
  ring

/-- **They pull back with the data.** -/
theorem restartPath_comap {m : ℕ} {E' : DualEnds k n i m} (h' : IsDualEnds R₀ a₀ E')
    {sc' : (Fin (m + 1) → ℝ) → ℝ} {e' : (Fin (m + 1) → ℝ) → Fin (i + 1) → ℝ}
    {P' : (Fin (m + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hsc' : ContDiff ℝ ∞ sc') (hsc₀' : ∀ u, 0 < sc' u) (he' : ContDiff ℝ ∞ e')
    (he₀' : ∀ u b, 0 < e' u b)
    (hP' : ∀ u, P' u * P' u = P' u ∧ (P' u)ᵀ * E'.startProduct u = E'.startProduct u * P' u ∧
      E'.startRows u * P' u = E'.startRows u)
    (hsmall' : ∀ u, sc' u ≤ slopeScale
      (fun a ↦ diagonal (e' u)⁻¹ * (R₀ a * P' u * orthoBasis (E'.startProduct u)))
      (diagonal (e' u) * (E'.startRows u * orthoBasis (E'.startProduct u))))
    (hPc' : ∀ a b, Continuous fun s : ExtSimplex m ↦ P' s.1 a b)
    (hPreads' : ∀ (s : ExtSimplex m) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ y, ((R₀ a₀ * P' s.1) *ᵥ y) a = y r)
    (φ : C(ExtSimplex m, ExtSimplex l))
    (hfields : ∀ s, E'.fixed s.1 = E.fixed (φ s).1 ∧ sc' s.1 = sc (φ s).1 ∧
      e' s.1 = e (φ s).1 ∧ P' s.1 = P (φ s).1) :
    h'.restartPath hsc' hsc₀' he' he₀' hP' hsmall' hax hn hPc' hPreads' =
      (h.restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads).comap φ := by
  have hfix : ∀ {o : ℕ} (D : DualEnds k n i o) ρ t v,
      ((D.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame ρ t).fixed v =
        (((D.fixed v).fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame (fun _ ↦ ρ v)
          fun _ ↦ t v).fixed 0 := fun _ _ _ _ ↦ rfl
  have hF : ∀ s, ((E'.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame sc' e').fixed s.1 =
      ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame sc e).fixed (φ s).1 := fun s ↦ by
    obtain ⟨h₁, h₂, h₃, -⟩ := hfields s
    rw [hfix, hfix E, h₁, h₂, h₃]
  refine IsStraightFrame.saddlePath_comap _ _ hax hn _ _ _ _ φ hF fun s ↦ ?_
  refine ext_iff_mulVec.2 fun x ↦ ?_
  have el := congrArg (fun G : StraightFrame k n i 0 ↦ G.lift 0 x) (hF s)
  simp only [DualFields.restrictedSlopes, (hfields s).2.2.2]
  show (R₀ a₀ * _ * orthoBasis _) *ᵥ x = (R₀ a₀ * _ * orthoBasis _) *ᵥ x
  simp only [← mulVec_mulVec]
  exact congrArg (R₀ a₀ *ᵥ P (φ s).1 *ᵥ ·) el

/-- **Between walls at its times the restarted move is placed.** -/
theorem isPlanePlaced_restart_of_walled (w : Fin (l + 1) → ℝ) {K : Fin (k + (n + 1)) → ℕ}
    (J : ∀ a, IntSimplex (K a) l)
    (hwalls : ∀ (s : ExtSimplex l) (τ : I),
      ∃ (side : ∀ a, Fin (K a + 1) → Bool) (B : WallBudget),
      IsWalled p side B
          ((h.restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads).member (s, τ)
            (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s) ∧
        IsWalledFold side
          ((h.restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads).member (s, τ)
            (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s)) :
    let F := (E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame sc e
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J :=
  (h.isStraightFrame_restart hsc hsc₀ he he₀ hP hsmall).isPlanePlaced_of_walled (a₀ := a₀) hax hn
    _ _ w J fun s τ _ ↦ hwalls s τ

/-- **Between walls of the restart with the weight at the end of a zoom the raise to a larger one
is placed** at all times. -/
theorem isPlanePlaced_raised_of_walled {μ₀ μ₁ : (Fin (l + 1) → ℝ) → ℝ} (hμ₀ : ContDiff ℝ ∞ μ₀)
    (hμ₀' : ∀ u, 0 < μ₀ u) (hμ₁ : ContDiff ℝ ∞ μ₁) (hμ₁' : ∀ u, 0 < μ₁ u)
    (hle : ∀ s : ExtSimplex l, μ₀ s.1 ≤ μ₁ s.1) (w : Fin (l + 1) → ℝ)
    {K : Fin (k + (n + 1)) → ℕ} (J : ∀ a, IntSimplex (K a) l)
    (hwalls : ∀ s : ExtSimplex l, ∃ (side : ∀ a, Fin (K a + 1) → Bool) (B : WallBudget),
      let M := ((h.withStartFactor hμ₀ hμ₀').restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc
        hPreads).member (s, 0) (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s
      IsWalled p side B M ∧ IsWalledFold side M) :
    let F := (E.fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame sc e μ₀
    IsPlanePlaced F.centre F.plane ((F.raised μ₁).timedHeight ax w) J := by
  intro F
  let c : (Fin (l + 1) → ℝ) → ℝ := fun u ↦ pieceClock 0 (StraightFrame.moveTime w u)
  let μ : (Fin (l + 1) → ℝ) → ℝ := fun u ↦ (1 - c u) * μ₀ u + c u * μ₁ u
  have hc : ContDiff ℝ ∞ c :=
    (contDiff_pieceClock 0).comp (contDiff_const.sub (contDiff_acrossScale w))
  have hμ : ContDiff ℝ ∞ μ := ((contDiff_const.sub hc).mul hμ₀).add (hc.mul hμ₁)
  have hμ' : ∀ u, 0 < μ u := fun u ↦ (convex_Ioi (0 : ℝ)) (hμ₀' u) (hμ₁' u)
    (sub_nonneg.2 (pieceClock_mem 0 _).2) (pieceClock_mem 0 _).1 (sub_add_cancel 1 _)
  -- the frame of the restart with the weights on the way, at the time zero
  let E' := E.withStartFactor μ
  have h' : IsDualEnds R₀ a₀ E' := h.withStartFactor hμ hμ'
  have hG := h'.isStraightFrame_restart hsc hsc₀ he he₀ hP hsmall
  have hF : ContDiff ℝ ∞ ((F.raised μ₁).timedHeight ax w) :=
    (((h.isDualFields_fieldsAt _ contDiff_const).isStraightFrame_weightedFrame
      (fun u ↦ (hP u).1) (fun u ↦ by rw [(DualEnds.fieldsAt_zero_eq h u).2]; exact (hP u).2.1)
      (fun u ↦ by rw [(DualEnds.fieldsAt_zero_eq h u).1]; exact (hP u).2.2) hsc hsc₀ he he₀ hμ₀
      hμ₀' fun u ↦ by
        simpa only [DualFields.restrictedSlopes, DualFields.readRows,
          (DualEnds.fieldsAt_zero_eq h u).1, (DualEnds.fieldsAt_zero_eq h u).2] using
          hsmall u).raised hμ₁ hμ₁').contDiff_timedHeight ax w
  have hplaced : IsPlanePlaced ((E'.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame sc e).centre
      ((E'.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame sc e).plane
      (((E'.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame sc e).timedHeight ax fun _ ↦ 0) J := by
    refine hG.isPlanePlaced_of_walled (p := p) (a₀ := a₀) hax hn
      (restrictedSlopes_reads hPreads _)
      (continuous_restrictedSlopes hPc (h'.isDualFields_fieldsAt _ contDiff_const)) _ J
      fun s τ hτ ↦ ?_
    obtain rfl : τ = 0 :=
      Subtype.ext (hτ.trans (by simp [StraightFrame.moveTime, acrossScale_zero]))
    obtain ⟨side, B, hB, hfold⟩ := hwalls s
    have ht : 1 ≤ μ s.1 / μ₀ s.1 := by
      rw [le_div_iff₀ (hμ₀' _), one_mul]
      have := mul_le_mul_of_nonneg_left (hle s) (pieceClock_mem 0 (StraightFrame.moveTime w s.1)).1
      simp only [μ, c]
      linarith
    have e : ((h'.restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads).member (s, 0)
        (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s) =
        let M := ((h.withStartFactor hμ₀ hμ₀').restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc
          hPreads).member (s, 0) (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s
        { M with form := (μ s.1 / μ₀ s.1) • M.form } := by
      simp only [SaddlePath.member, restartPath, IsStraightFrame.saddlePath, BoxMember.mk.injEq,
        ContinuousMap.coe_mk]
      refine ⟨trivial, trivial, rfl, rfl, rfl, ?_, rfl⟩
      refine ContinuousLinearMap.ext fun z ↦ ContinuousLinearMap.ext fun z' ↦ ?_
      -- at the time zero both forms are the weight times one model form
      simp [StraightFrame.rawForm_apply, StraightFrame.formAt, straightPathForm, straightPathAxis,
        DualFields.restartFrame, DualFields.frame, DualFields.readRows, DualFields.splitForm,
        DualEnds.fieldsAt, DualEnds.baseFields, DualEnds.withStartFactor, E', pieceClock_zero,
        smul_mulVec, dotProduct_smul]
      field_simp [(hμ₀' s.1).ne']
    refine ⟨side, B, ?_, ?_⟩
    · exact e ▸ hB.smul_form ht
    · exact e ▸ ⟨hfold.first, hfold.last⟩
  refine hplaced.congr (hG.contDiff_timedHeight ax _) hF (fun _ ↦ rfl) (fun _ ↦ rfl) fun y s ↦ ?_
  rw [StraightFrame.timedHeight_zero]
  simp only [StraightFrame.timedHeight, StraightFrame.profileAt]
  have haxis : ∀ (B : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (b : ℝ),
      straightPathAxis B (dualRow B (Fin.last i)) b = dualRow B (Fin.last i) := fun B b ↦ by
    rw [straightPathAxis]
    module
  -- both forms are multiples of the model with factors on the rows
  have hform : (F.raised μ₁).formAt (StraightFrame.moveTime w s.1) s.1 =
      μ s.1 • birthModelForm (F.scale s.1) (F.rows s.1) (dualRow (F.rows s.1) (Fin.last i)) := by
    simp only [StraightFrame.formAt, StraightFrame.raised, straightPathForm, haxis, smul_smul,
      ← add_smul]
    rfl
  rw [hform]
  simp [F, E', μ, c, StraightFrame.raised, DualFields.weightedFrame, DualFields.restartFrame,
    DualFields.frame, DualFields.readRows, DualFields.splitForm, DualEnds.fieldsAt,
    DualEnds.baseFields, DualEnds.withStartFactor, dualRow_diagonal_mul (he₀ s.1),
    birthModelForm_smul_axis _ _ _ (inv_ne_zero (he₀ s.1 _).ne')]
  ring

end IsDualEnds

end TangleGeneral.Higher
