import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.MovedPicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitPieces

/-!
# The arc of the ball in the drawing

The move of the nesting with the shell on the left shifts the arc of the ball in the right hole
along the axis. Seen in the box, the arc runs in the plane of the drawing, framed to the left, over
its two halves: each is a function of the height.

## Main definitions

* `Canon.RoundPants.holeArcSpeed`: the velocity of the arc.
* `Canon.RoundPants.holeX`: the abscissa of a half of the arc over a height.

## Main results

* `Canon.RoundPants.viewedMove_holeArc`, `Canon.RoundPants.holeArc_left`;
* `Canon.RoundPants.holeX_of_param`, `Canon.RoundPants.continuousOn_holeX`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The velocity of the arc of the ball. -/
def holeArcSpeed (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planePoint (4 / 5 * (1 + deriv step t)) (-(1 / 3) * speedZ 1 t)

theorem contDiff_holeArc : ContDiff ℝ ∞ holeArc := by
  have := contDiff_step
  have := contDiff_bend
  exact contDiff_planePoint (by fun_prop) (by fun_prop)

theorem hasDerivAt_holeArc (t : ℝ) : HasDerivAt holeArc (holeArcSpeed t) t := by
  have hs := hasDerivAt_step t
  have hb : HasDerivAt bend (1 - 2 * step t + (1 - 2 * t) * deriv step t) t :=
    ((hasDerivAt_id t).add ((((hasDerivAt_id t).const_mul 2).const_sub 1).mul hs)).congr_deriv
      (by simp; ring)
  refine hasDerivAt_planePoint ?_ ?_
  · exact ((((hasDerivAt_id t).add hs).sub_const 1).const_mul (4 / 5 : ℝ)).const_add 2
  · exact ((hb.const_sub 1).const_mul (3 / 5 : ℝ)).congr_deriv (by simp [speedZ]; ring)

theorem holeArcField_eq (t : ℝ) :
    holeArcField t = (8 / 5 * (1 - bend t)) • planeFraming (holeArcSpeed t) := by
  rw [holeArcField, (hasDerivAt_holeArc t).deriv]

theorem contDiff_holeArcField : ContDiff ℝ ∞ holeArcField := by
  have := contDiff_step
  have := contDiff_bend
  have := contDiff_deriv_step
  rw [show holeArcField = fun t ↦ (8 / 5 * (1 - bend t)) • planeFraming (holeArcSpeed t) from
    funext holeArcField_eq]
  refine ContDiff.smul (contDiff_const.mul (contDiff_const.sub contDiff_bend)) ?_
  simp only [holeArcSpeed, planeFraming_planePoint]
  refine contDiff_planePoint ?_ ?_ <;> (try simp [speedZ]) <;> fun_prop

/-- The arc lies over the middle of the right hole, between the heights `3/10` and `3/5`. -/
theorem holeArc_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    holeArc t 0 ∈ Icc (6 / 5 : ℝ) (14 / 5) ∧ holeArc t 2 ∈ Icc (3 / 10 : ℝ) (3 / 5) := by
  obtain ⟨a, b⟩ := step_mem t
  obtain ⟨c, d⟩ := bend_mem ht
  obtain ⟨e, f⟩ := ht
  simp [holeArc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The arc lies in the middle plane. -/
theorem holeArc_plane (t : ℝ) :
    holeArc t 1 = 0 ∧ holeArcField t 1 = 0 ∧ holeArcSpeed t 1 = 0 := by
  simp [holeArc, holeArcField_eq, holeArcSpeed, planeFraming_planePoint]

/-- The ends of the arc are the marked points of the hole, with their vectors as fields. -/
theorem holeArc_ends :
    holeArc 0 = planePoint 2 0 + markDir 0 ∧ holeArcField 0 = markVector 0 ∧
      holeArc 1 = planePoint 2 0 + markDir 2 ∧ holeArcField 1 = markVector 2 := by
  have h0 : bend 0 = 0 ∧ bend 1 = 0 := by
    constructor <;> simp [bend]
    norm_num
  simp [holeArc, holeArcField_eq, holeArcSpeed, markDir, markVector, planePoint_add,
    planeFraming_planePoint, smul_planePoint, planePoint_inj, speedZ, h0]
  norm_num

/-- The arc touches the sphere of its hole at its ends only. -/
theorem eq_end_of_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : 1 ≤ ‖holeArc t - planePoint 2 0‖) : t = 0 ∨ t = 1 := by
  by_contra hne
  push Not at hne
  have h0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
  have h1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
  have hb := bend_pos h0 h1
  obtain ⟨a, b⟩ := step_mem t
  have hc := (bend_mem ht).2
  have h2 := pow_le_pow_left₀ zero_le_one h 2
  rw [holeArc, sub_eq_add_neg, neg_planePoint, planePoint_add, norm_sq_planePoint] at h2
  nlinarith [mul_nonneg (show 0 ≤ t + step t by linarith)
    (show (0 : ℝ) ≤ 2 - (t + step t) by linarith)]

/-- Along the arc the field is to the left of the velocity. -/
theorem holeArc_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < holeArcSpeed t 0 * holeArcField t 2 - holeArcSpeed t 2 * holeArcField t 0 := by
  have hd := deriv_step_nonneg t
  have hc := (bend_mem ht).2
  simp [holeArcField_eq, holeArcSpeed, planeFraming_planePoint]
  have hp : 0 < 8 / 5 * (1 - bend t) := by linarith
  nlinarith [mul_pos hp (show 0 < (4 / 5 * (1 + deriv step t)) ^ 2 by positivity),
    mul_nonneg hp.le (sq_nonneg (speedZ 1 t))]

/-- Before the middle the arc falls, after it it rises, and it runs from left to right. -/
theorem holeArcSpeed_sign {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < holeArcSpeed t 0 ∧ (t < 1 / 2 → holeArcSpeed t 2 < 0) ∧
      (1 / 2 < t → 0 < holeArcSpeed t 2) := by
  have hd := deriv_step_nonneg t
  refine ⟨by simp [holeArcSpeed]; linarith, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := speedZ_sign 2 (t := t) (by simp [span]; constructor <;> linarith [ht.1]) fun _ ↦ h.ne
    simp [holeArcSpeed, rises, arcAt] at this ⊢
    linarith
  · have := speedZ_sign 4 (t := t) (by simp [span]; constructor <;> linarith [ht.2]) fun _ ↦ h.ne'
    simp [holeArcSpeed, rises, arcAt] at this ⊢
    linarith

/-- The arc is only moved by the shift. -/
theorem nestMove_holeArc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nestMove false (holeArc t) = nestSlide false (holeArc t) := by
  obtain ⟨⟨hx0, hx1⟩, hz0, hz1⟩ := holeArc_bounds ht
  refine nestMove_of_between false ?_ fun i ↦ ?_
  · rw [holeArc] at hx0 hx1 hz0 hz1 ⊢
    simp at hx0 hx1 hz0 hz1
    exact norm_planePoint_le (by norm_num) (by nlinarith)
  · have := PiLp.norm_apply_le (holeArc t - planePoint (holeAbscissas false i) 0) (2 : Fin 3)
    simp [Real.norm_eq_abs] at this
    linarith [le_abs_self (holeArc t 2)]

/-- The arc in the drawing. -/
theorem viewedMove_holeArc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    viewedMove false (holeArc t) =
      !₂[viewX false (holeArc t 0) (holeArc t 2), viewY (holeArc t 2), 0] := by
  rw [viewedMove, comp_apply, nestMove_holeArc ht]
  show nestView false (holeArc t) = _
  rw [← nestView_planePoint]
  simp [holeArc]

/-! ### The halves as functions of the height -/

/-- The abscissa over a height of the half of the arc below the half `i` of the arch, `2` for the
left and `4` for the right one. -/
def holeX (i : Fin 7) (z : ℝ) : ℝ := holeArc (invFunOn (coreZ 1) (span i) (12 / 5 - 3 * z)) 0

theorem coreZ_one_eq (t : ℝ) : coreZ 1 t = 12 / 5 - 3 * holeArc t 2 := by
  simp [coreZ, holeArc]
  ring

theorem arcAt_of_half {i : Fin 7} (hi : i = 2 ∨ i = 4) : arcAt i = 1 := by
  rcases hi with rfl | rfl <;> rfl

/-- A parameter of a half gives the abscissa over its height. -/
theorem holeX_of_param {i : Fin 7} (hi : i = 2 ∨ i = 4) {t : ℝ} (ht : t ∈ span i) :
    holeX i (holeArc t 2) = holeArc t 0 := by
  have h := (injOn_coreZ i).leftInvOn_invFunOn ht
  rw [arcAt_of_half hi, coreZ_one_eq] at h
  rw [holeX, h]

/-- Each height of the arc is passed by each half. -/
theorem exists_half_param {i : Fin 7} (hi : i = 2 ∨ i = 4) {z : ℝ}
    (hz : z ∈ Icc (3 / 10 : ℝ) (3 / 5)) :
    ∃ t ∈ span i, t ∈ Icc (0 : ℝ) 1 ∧ (i = 2 → t ≤ 1 / 2) ∧ (i = 4 → 1 / 2 ≤ t) ∧
      holeArc t 2 = z ∧ holeX i z = holeArc t 0 := by
  have hd : 12 / 5 - 3 * z ∈ branchDom i := by
    obtain ⟨h0, h1⟩ := hz
    rcases hi with rfl | rfl <;> simp [branchDom] <;> constructor <;> linarith
  obtain ⟨t, ht, e⟩ := branchDom_subset i hd
  rw [arcAt_of_half hi, coreZ_one_eq] at e
  have e' : holeArc t 2 = z := by linarith
  refine ⟨t, ht, ?_, ?_, ?_, e', e' ▸ holeX_of_param hi ht⟩
  · have hz' : bend t ≥ 0 := by
      simp [holeArc] at e'
      linarith [hz.2]
    rcases hi with rfl | rfl <;> simp [span] at ht <;> refine ⟨?_, ?_⟩ <;> try linarith [ht.1, ht.2]
    · by_contra h
      push Not at h
      rw [bend_of_le (by linarith)] at hz'
      linarith
    · by_contra h
      push Not at h
      rw [bend_of_ge (by linarith)] at hz'
      linarith
  · rintro rfl; simp [span] at ht; linarith [ht.2]
  · rintro rfl; simp [span] at ht; linarith [ht.1]

theorem continuousOn_holeX {i : Fin 7} (hi : i = 2 ∨ i = 4) :
    ContinuousOn (holeX i) (Icc (3 / 10) (3 / 5)) := by
  have hc : Continuous (coreZ 1) := continuous_coreZ 1
  have hx : Continuous fun t ↦ holeArc t 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp contDiff_holeArc.continuous
  refine hx.comp_continuousOn ((continuousOn_invFunOn (isCompact_span i) hc.continuousOn
    (arcAt_of_half hi ▸ injOn_coreZ i)).comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn fun z hz ↦ ?_)
  obtain ⟨t, ht, -, -, -, e, -⟩ := exists_half_param hi hz
  exact ⟨t, ht, by rw [coreZ_one_eq, e]⟩

/-- The left half is left of the middle of the hole and the right half right of it, save at the
top. -/
theorem holeX_sides {z : ℝ} (hz : z ∈ Icc (3 / 10 : ℝ) (3 / 5)) :
    6 / 5 ≤ holeX 2 z ∧ (3 / 10 < z → holeX 2 z < holeX 4 z) ∧ holeX 2 z ≤ 14 / 5 ∧
      holeX 4 z ∈ Icc (6 / 5 : ℝ) (14 / 5) := by
  obtain ⟨t, -, ht, h2, -, e, ex⟩ := exists_half_param (.inl rfl) hz
  obtain ⟨u, -, hu, -, h4, e', ey⟩ := exists_half_param (.inr rfl) hz
  rw [ex, ey]
  refine ⟨(holeArc_bounds ht).1.1, fun h ↦ ?_, (holeArc_bounds ht).1.2, (holeArc_bounds hu).1⟩
  have htu : t < u := by
    refine lt_of_le_of_ne ((h2 rfl).trans (h4 rfl)) fun e2 ↦ ?_
    have : t = 1 / 2 := le_antisymm (h2 rfl) (e2 ▸ h4 rfl)
    rw [this] at e
    simp [holeArc, bend] at e
    linarith
  have := monotone_step htu.le
  simp [holeArc]
  linarith

end Canon.RoundPants

end
