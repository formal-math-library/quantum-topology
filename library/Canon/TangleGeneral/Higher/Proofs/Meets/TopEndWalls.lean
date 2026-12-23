import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FramePath
import Canon.TangleGeneral.Higher.Proofs.Meets.EndForm
import Canon.TangleGeneral.Higher.Proofs.Meets.EndWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFraming
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightFrame

/-!
# Walls of the ends of the straight moves to the models of meets at the top axis

At the top axis the plane of a straight move is the span of its rows.  So at the time one the
member has its axis along the vector of the plane on which the rows take the value of the last
basis vector.  Where this is the image of the axis under the map of a meet and the height on the
plane is the flat height, the member is an image of a flat one.  So it is between walls over the
standard intervals divided by the factors of the squeeze.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.saddlePath_one`: the member at the time one.
* `TangleGeneral.Higher.IsStraightFrame.isWalled_topEnd`: **the end between walls.**
* `TangleGeneral.Higher.IsTopFields.isWalled_topEndFraming`: walls of frames which end at the
  framing of a meet at the top axis.
-/

open Matrix Set Function HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

section Member

variable {k n i l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b) (s : ExtSimplex l)
  {K : Fin (k + (n + 1)) → ℕ} (lo hi : ∀ a, Fin (K a + 1) → ℝ)

/-- **The member at the time one.** -/
theorem saddlePath_one :
    let M := (h.saddlePath hax hn hR hRc).member (s, 1) lo hi
    let e := F.lift s.1 (dualRow (F.rows s.1) (Fin.last i))
    M.speed = (e ax)⁻¹ • e ∧ M.centre = F.centre s.1 - F.centre s.1 ax • M.speed ∧
      (∀ z, z ∈ M.across ↔ F.plane s.1 z = z ∧ z ax = 0) ∧
      (∀ X, M.profile X = F.model (X, s.1)) ∧
      ∀ z, F.timedHeight ax (fun _ ↦ 1) (F.centre s.1 + z, s.1) =
        F.model (F.centre s.1 ax + z ax, s.1) + M.form z z := by
  intro M e
  have h₀ : pieceClock 0 (1 : ℝ) = 1 := pieceClock_one (by norm_num)
  have h₁ : pieceClock 1 (1 : ℝ) = 1 := pieceClock_one (by norm_num)
  have h₂ : pieceClock 2 (1 : ℝ) = 1 := pieceClock_one le_rfl
  refine ⟨?_, rfl, fun z ↦ h.acrossMap_eq_self_iff hax hn hR 1 s z, fun X ↦ ?_, fun z ↦ ?_⟩
  · show F.unitSpeed ax ((1 : I) : ℝ) s.1 = _
    simp [StraightFrame.unitSpeed, e, h₁, straightPathAxis]
  · show F.profileAt ((1 : I) : ℝ) X s.1 = _
    simp [StraightFrame.profileAt, h₂]
  · show _ = _ + F.rawForm ((1 : I) : ℝ) s.1 z z
    rw [StraightFrame.timedHeight_one, StraightFrame.rawForm_apply]
    simp [StraightFrame.formAt, h₀, h₁, (straightPath_one _ _ _ _ _).2]

end Member

variable {k n l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {F : StraightFrame k (n + 1) (n + 1) l} (h : IsStraightFrame R F) {a₀ : ι}
  (hax : ((Fin.last (k + n) : Fin (k + (n + 1))) : ℕ) + 1 = k + (n + 1)) (hn : 0 < n + 1)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (n + 1 + 1)) (r : Fin (k + (n + 1))),
    n + 1 + 1 ≤ n + 1 + a → (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) →
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)

include h in
/-- A vector of the plane on which the rows take the value of a basis vector at the last row is
the lifted dual vector. -/
theorem lift_dualRow_eq_of_plane {s : ExtSimplex l} {x : Fin (k + (n + 1)) → ℝ}
    (hx : F.plane s.1 x = x)
    (hrows : F.rows s.1 *ᵥ F.read s.1 x = Pi.single (Fin.last (n + 1)) 1) :
    F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) = x := by
  have e := h.rowProjection_read (p := Fin.last (n + 1)) (by simp) (lt_irrefl _) s hx
  rw [rowProjection, ← mulVec_mulVec, ← mulVec_mulVec, hrows] at e
  rw [dualRow, e, h.lift_read]

/-- **The end between walls.** -/
theorem isWalled_topEnd {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ}
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (hδ : 0 < δ)
    {s : ExtSimplex l} (hcentre : F.centre s.1 = 0) (hplane : ∀ v, F.plane s.1 (D v) = D v)
    (hrows : F.rows s.1 *ᵥ F.read s.1
        (meetLinear (Fin.last (n + 1)) D L δ (Pi.single (Fin.last (k + n)) 1)) =
      Pi.single (Fin.last (n + 1)) 1)
    (hheight : ∀ y : Fin (k + (n + 1)) → ℝ, y (Fin.last (k + n)) = 0 →
      F.plane s.1 (shearedMap D L δ y) = shearedMap D L δ y →
      StraightFrame.timedHeight (k := k) (n := n + 1) (Fin.last (k + n)) F (fun _ ↦ 1)
          (shearedMap D L δ y, s.1) =
        flatHeight (Fin.last (n + 1)) F.model (y, s.1))
    (hprofile : ∀ X ∈ Icc (-(4 * axisEntry (meetLinear (Fin.last (n + 1)) D L δ)))
      (4 * axisEntry (meetLinear (Fin.last (n + 1)) D L δ)), |F.model (X, s.1)| ≤ 61)
    {K : Fin (k + (n + 1 + 1)) → ℕ} {side : ∀ i, Fin (K i + 1) → Bool}
    {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (haxis : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 = k + (n + 1) →
      -4 ≤ squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          lo r.castSucc 0 ∧
        squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          hi r.castSucc (Fin.last _) ≤ 4)
    (hlast : -3 ≤ lo (Fin.last (k + (n + 1))) 0 ∧
      hi (Fin.last (k + (n + 1))) (Fin.last _) ≤ 3)
    (hother : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 < k + (n + 1) →
      -9 ≤ squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          lo r.castSucc 0 ∧
        squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          hi r.castSucc (Fin.last _) ≤ 9 ∧ ∀ j,
          (side r.castSucc j = true → 8 ≤ squeezeScale (Fin.last (n + 1))
              (meetLinear (Fin.last (n + 1)) D L δ) r * lo r.castSucc j) ∧
            (side r.castSucc j = false → squeezeScale (Fin.last (n + 1))
              (meetLinear (Fin.last (n + 1)) D L δ) r * hi r.castSucc j ≤ -8)) :
    IsWalled (Fin.last (n + 1)) side
      (imageBudget (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ))
      ((h.saddlePath hax hn hR hRc).member (s, 1) lo hi) := by
  let p : Fin (n + 2) := Fin.last (n + 1)
  let A := meetLinear p D L δ
  have hA' : IsRowPositive p A δ := isRowPositive_meetLinear h1 hδ
  have hc := hA'.axisEntry_pos.ne'
  obtain ⟨hspeed, hc₀, hacross, hprof, hform⟩ := h.saddlePath_one hax hn hR hRc s lo hi
  -- the rows of the coordinates go into the plane
  have hrowA : ∀ v, offRowPart p v = 0 → A v = D (L (slopeCoords p v)) := fun v hv ↦ by
    simp [A, p, meetLinear, hv] at hv ⊢
  have hsingle : offRowPart p (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) = 0 :=
    funext fun r ↦ by
      rw [offRowPart_apply]
      split_ifs with hr
      · rfl
      · simp [show r ≠ Fin.last (k + n) from fun e ↦ hr (e ▸ isRow_last p)]
  have he : F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) =
      A (Pi.single (Fin.last (k + n)) 1) :=
    h.lift_dualRow_eq_of_plane (by rw [hrowA _ hsingle]; exact hplane _) hrows
  refine (h.isSaddle_saddlePath hax hn hR (p := p) rfl hRc).isWalled_image hA' (s, 1) ?_ ?_
    (fun y hy ↦ ?_) le_rfl (fun y hy ↦ ?_) (fun X hX ↦ ?_) haxis hlast hother
  · simpa [hcentre, SaddlePath.member] using hc₀
  · refine hspeed.trans ?_
    rw [he]
    rfl
  · obtain ⟨-, hlast⟩ := (hacross _).1 hy
    rw [apply_axisShift_last hc] at hlast
    refine (hacross _).2 ⟨?_, ?_⟩
    · rw [hrowA _ (by rw [offRowPart_axisShift, offRowPart_rowPart])]
      exact hplane _
    · rw [apply_axisShift_last hc, rowPart_apply, if_pos (isRow_last p)]
      exact hlast
  · obtain ⟨hP, h0⟩ := (hacross _).1 hy
    have hlast : y (Fin.last (k + n)) = 0 := by
      rw [apply_axisShift_last hc] at h0
      exact (mul_eq_zero.1 h0).resolve_left hc
    have e := hform (A (axisShift A y))
    rw [hcentre, zero_add, Pi.zero_apply, zero_add, h0] at e
    have e' := (hheight y hlast hP).symm.trans e
    simp only [flatHeight, hlast] at e'
    exact (add_left_cancel e').symm.trans (one_mul _).symm
  · exact (congrArg abs (hprof X)).trans_le (hprofile X hX)

end TangleGeneral.Higher.IsStraightFrame

namespace TangleGeneral.Higher.IsTopFields

variable {k n l : ℕ} {ι : Type*} [Fintype ι]
  {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ} {F : TopFields k (n + 1) n l}
  (h : IsTopFields R₀ F) {a₀ : ι}
  (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
    (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
include h

include hR₀ in
/-- The rows with time of the slopes read the coordinates of the lifts. -/
theorem readSlopes_lift (s : ExtSimplex l) (a : Fin (n + 1 + 1)) (r : Fin (k + (n + 1)))
    (ha : n + 1 + 1 ≤ n + 1 + (a : ℕ)) (hr : (r : ℕ) = k + (n + 1) + a - (n + 1 + 1))
    (x : Fin (k + (n + 1)) → ℝ) :
    (F.readSlopes R₀ s.1 a₀ *ᵥ x) a = (F.frame R₀).lift s.1 x r := by
  conv_lhs => rw [← orthoRead_orthoLift (h.posDef s.1) x]
  rw [h.readSlopes_apply s.1 a₀ _ (b := a) fun e ↦ by simp [e] at ha]
  exact hR₀ a r ha hr _

/-- Vectors of the plane are combinations of the framing. -/
theorem exists_framing_eq (s : ExtSimplex l) {x : Fin (k + (n + 1)) → ℝ}
    (hx : F.plane s.1 x = x) : ∃ z, F.framing s.1 *ᵥ z = x := by
  have heq : LinearMap.range (F.framing s.1).mulVecLin =
      LinearMap.range (F.plane s.1).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, h.plane_framing s z⟩
    · rw [h.isPlaneField.finrank_range, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
      exact fun z z' e ↦ sub_eq_zero.1
        (h.injective s.1 _ (by rw [mulVec_sub]; exact sub_eq_zero.2 e))
  exact heq.ge ⟨x, hx⟩

/-- **Walls of a frame which ends at the framing of a meet** at the top axis. -/
theorem isWalled_topEndFraming {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ} (b : Bool)
    (hD : Function.Injective D)
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (hδ : 0 < δ)
    (hn : 0 < n + 1) (hax : ((Fin.last (k + n) : Fin (k + (n + 1))) : ℕ) + 1 = k + (n + 1))
    (hRc : ∀ a c, Continuous fun s : ExtSimplex l ↦ F.readSlopes R₀ s.1 a₀ a c)
    {s : ExtSimplex l} (hcentre : F.centre s.1 = 0)
    (hframing : F.framing s.1 = topEndFraming b D L δ)
    (hprofile : ∀ X ∈ Icc (-(4 * axisEntry (meetLinear (Fin.last (n + 1)) D L δ)))
      (4 * axisEntry (meetLinear (Fin.last (n + 1)) D L δ)), |F.model (X, s.1)| ≤ 61)
    {K : Fin (k + (n + 1 + 1)) → ℕ} {side : ∀ i, Fin (K i + 1) → Bool}
    {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (haxis : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 = k + (n + 1) →
      -4 ≤ squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          lo r.castSucc 0 ∧
        squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          hi r.castSucc (Fin.last _) ≤ 4)
    (hlast : -3 ≤ lo (Fin.last (k + (n + 1))) 0 ∧
      hi (Fin.last (k + (n + 1))) (Fin.last _) ≤ 3)
    (hother : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 < k + (n + 1) →
      -9 ≤ squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          lo r.castSucc 0 ∧
        squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r *
          hi r.castSucc (Fin.last _) ≤ 9 ∧ ∀ j,
          (side r.castSucc j = true → 8 ≤ squeezeScale (Fin.last (n + 1))
              (meetLinear (Fin.last (n + 1)) D L δ) r * lo r.castSucc j) ∧
            (side r.castSucc j = false → squeezeScale (Fin.last (n + 1))
              (meetLinear (Fin.last (n + 1)) D L δ) r * hi r.castSucc j ≤ -8)) :
    IsWalled (Fin.last (n + 1)) side
      (imageBudget (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ))
      ((h.isStraightFrame_frame.saddlePath hax hn (h.readSlopes_lift hR₀) hRc).member (s, 1)
        lo hi) := by
  have hrange := range_topEndFraming b hD h1 hδ
  have hspan : ∀ v, ∃ z, F.framing s.1 *ᵥ z = D v := fun v ↦ by
    rw [hframing]
    exact hrange.ge ⟨v, rfl⟩
  refine h.isStraightFrame_frame.isWalled_topEnd hax hn (h.readSlopes_lift hR₀) hRc h1 hδ hcentre
    (fun v ↦ ?_) ?_ (fun y hlast' hy ↦ ?_) hprofile haxis hlast hother
  · obtain ⟨z, hz⟩ := hspan v
    rw [← hz]
    exact h.plane_framing s z
  · have hP : F.framing s.1 *ᵥ Pi.single (Fin.last (n + 1)) 1 =
        meetLinear (Fin.last (n + 1)) D L δ (Pi.single (Fin.last (k + n)) 1) := by
      have hoff : offRowPart (Fin.last (n + 1))
          (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) = 0 := funext fun r ↦ by
        rw [offRowPart_apply]
        split_ifs with hr
        · rfl
        · simp [show r ≠ Fin.last (k + n) from
            fun e ↦ hr (e ▸ isRow_last (Fin.last (n + 1)))]
      have hw : (Pi.single (Fin.last (n + 1)) 1 : Fin (n + 2) → ℝ) ∘
          rowIndex (Fin.last (n + 1)) = slopeCoords (Fin.last (n + 1))
            (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) := funext fun a ↦ by
        show (Pi.single (Fin.last (n + 1)) (1 : ℝ) : Fin (n + 2) → ℝ) _ =
          (Pi.single (Fin.last (k + n)) (1 : ℝ) : Fin (k + (n + 1)) → ℝ) _
        simp only [Pi.single_apply]
        refine if_congr ?_ rfl rfl
        have := a.isLt
        have hc : rowCount (Fin.last (n + 1)) = n + 1 := min_eq_right (Nat.le_succ _)
        simp only [Fin.ext_iff, rowIndex, slopeRow, Fin.val_natAdd, hc, Fin.val_last]
        omega
      rw [hframing, topEndFraming_mulVec, Pi.single_eq_of_ne Fin.last_pos.ne, zero_mul,
        zero_smul, zero_add, hw]
      simp [meetLinear, hoff]
    show F.readRows s.1 *ᵥ orthoRead (F.product s.1) _ = _
    rw [h.readRows_mulVec_orthoRead, ← hP, mulVec_mulVec, h.rows_framing, one_mulVec]
  · obtain ⟨z, hz⟩ := h.exists_framing_eq s hy
    have hx : shearedMap D L δ y ∈ range D := by
      rw [← hz, hframing]
      exact hrange.le ⟨z, rfl⟩
    have hB : dualRows (topEndRead b D) (topEndFraming b D L δ) *ᵥ shearedMap D L δ y = z := by
      rw [← hz, hframing, mulVec_mulVec,
        dualRows_mul (isUnit_det_topEndRead_mul b hD h1 hδ), one_mulVec]
    have hflat := topEndForm_eq_flatHeight b hD h1 hδ F.model hx s.1
    simp only [hB, rest_topEndFraming b hD h1 hδ hx, mulVec_zero, dotProduct_zero] at hflat
    rw [show (F.frame R₀).model = F.model from rfl, hflat,
      h.timedHeight_frame_one (Fin.last (k + n)) s
        (show shearedMap D L δ y - F.centre s.1 = F.framing s.1 *ᵥ z by rw [hcentre, sub_zero, hz]),
      shearedMap, ContinuousLinearMap.comp_apply,
      apply_axisShift_last (isRowPositive_meetLinear h1 hδ).axisEntry_pos.ne', hlast', mul_zero]
    have : (3 : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring

end TangleGeneral.Higher.IsTopFields

end
