import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetLanes
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetRays
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.StraightDrawing

/-!
# The seven strands across the snake

Turning over the large sphere doubles the lanes of each height below it to seven strands, from
left to right in the cube: the outer one, the strand through both legs to the middle, the rising
and the falling leg below, the two above and the middle one. Every point of the net, of the net
turned over and of the straight lanes lies on one of them, with its colour and direction.

## Main definitions

* `Canon.PantsShell.snakeSpan`, `Canon.PantsShell.snakeLane`, `Canon.PantsShell.snakeTip`;
* `Canon.PantsShell.IsOnSnake`.

## Main results

* `Canon.PantsShell.IsLowerLanes.snakeLane_lt`, `Canon.PantsShell.IsOnSnake.turn`
* `Canon.PantsShell.IsLowerLanes.isOnSnake_net`, `Canon.PantsShell.IsLowerLanes.isOnSnake_lane`
* `Canon.PantsShell.IsLowerLanes.strand_covered`, `Canon.PantsShell.IsLowerLanes.strand_notMem`
-/

noncomputable section

open Set Function Complex
open scoped ComplexConjugate

namespace Canon.PantsShell

open RoundPants (slot slots colour leftCentre)
open DecoratedSurface (gradingSphere gradingSlots gradingPoint)

/-- The height reflected in the large sphere into the heights below it. -/
def snakeFold (w : ℝ) : ℝ := min w (2 * sphereHeight - w)

theorem snakeFold_of_le {w : ℝ} (h : w ≤ sphereHeight) : snakeFold w = w :=
  min_eq_left (by linarith)

theorem snakeFold_sub (w : ℝ) : snakeFold (2 * sphereHeight - w) = snakeFold w := by
  rw [snakeFold, snakeFold, min_comm, sub_sub_cancel]

/-- The heights of the seven strands. -/
def snakeSpan : Fin 7 → ℝ × ℝ :=
  ![(snakeLow, snakeHigh), (-1 / 10, 2 * sphereHeight + 1 / 10), (-1 / 10, peakHeight),
    (snakeLow, peakHeight), (2 * sphereHeight - peakHeight, 2 * sphereHeight + 1 / 10),
    (2 * sphereHeight - peakHeight, snakeHigh), (snakeLow, snakeHigh)]

/-- The lane of a strand at a height, from the lanes below the large sphere. -/
def snakeLane (o d r f : ℝ → ℝ) (k : Fin 7) (w : ℝ) : ℝ :=
  ![o, f, r, d, r, d, fun _ ↦ middleLane] k (snakeFold w)

/-- The colour and direction of a strand. -/
def snakeTip (l : ℤ) (r : ℕ) [r.AtLeastTwo] : Fin 7 → TangleEnd (UnrolledWeightModule r) :=
  ![(colour l (-l) r 0, false), (colour l (-l) r 5, true), (colour l (-l) r 4, true),
    (colour l (-l) r 4, false), (colour l (-l) r 4, true), (colour l (-l) r 4, false),
    (colour l (-l) r 0, true)]

/-- The strand to which turning over takes a strand. -/
def snakeMirror : Fin 7 → Fin 7 := ![0, 1, 4, 5, 2, 3, 6]

theorem snakeSpan_mirror (k : Fin 7) :
    snakeSpan (snakeMirror k) =
      (2 * sphereHeight - (snakeSpan k).2, 2 * sphereHeight - (snakeSpan k).1) := by
  fin_cases k <;> simp [snakeSpan, snakeMirror, snakeLow, snakeHigh] <;> norm_num <;>
    (try constructor) <;> ring

theorem snakeLane_mirror (o d r f : ℝ → ℝ) (k : Fin 7) (w : ℝ) :
    snakeLane o d r f (snakeMirror k) (2 * sphereHeight - w) = snakeLane o d r f k w := by
  fin_cases k <;> simp [snakeLane, snakeMirror, snakeFold_sub]

theorem snakeTip_mirror (l : ℤ) (r : ℕ) [r.AtLeastTwo] (k : Fin 7) :
    snakeTip l r (snakeMirror k) = snakeTip l r k := by
  fin_cases k <;> rfl

variable {o d r f : ℝ → ℝ}

/-- The reflected height is one at which the lane is given. -/
theorem snakeFold_mem {k : Fin 7} {w : ℝ} (hw : w ∈ Icc (snakeSpan k).1 (snakeSpan k).2) :
    (k = 0 ∨ k = 6 → snakeFold w ∈ Icc snakeLow sphereHeight) ∧
    (k = 1 → snakeFold w ∈ Icc (-1 / 10) sphereHeight) ∧
    (k = 2 ∨ k = 4 → snakeFold w ∈ Icc (-1 / 10) peakHeight) ∧
    (k = 3 ∨ k = 5 → snakeFold w ∈ Icc snakeLow peakHeight) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow : snakeLow + 8 * (2 * sphereHeight + 1) = sphereHeight := sub_add_cancel _ _
  have hhigh : snakeHigh = sphereHeight + 8 * (2 * sphereHeight + 1) := rfl
  have hle : snakeFold w ≤ sphereHeight := by
    rcases le_total w sphereHeight with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl) <;> simp [snakeSpan] at hw <;>
      exact ⟨le_min hw.1 (by linarith [hw.2]), hle⟩
  · rintro rfl
    simp [snakeSpan] at hw
    exact ⟨le_min hw.1 (by linarith [hw.2]), hle⟩
  · rintro (rfl | rfl) <;> simp [snakeSpan] at hw
    · rw [snakeFold_of_le (by linarith [hw.2])]
      exact hw
    · rw [snakeFold, min_eq_right (by linarith [hw.1])]
      constructor <;> linarith [hw.1, hw.2]
  · rintro (rfl | rfl) <;> simp [snakeSpan] at hw
    · rw [snakeFold_of_le (by linarith [hw.2])]
      exact hw
    · rw [snakeFold, min_eq_right (by linarith [hw.1])]
      constructor <;> linarith [hw.1, hw.2]

/-- The point lies on a strand, with its colour, and the rate of its height along `ζ` has the
direction of the strand; at rate nought it is one of the two turning points, and beyond the
heights of the net it moves along the ray. -/
def IsOnSnake {n : ℕ} [n.AtLeastTwo] (o d r f : ℝ → ℝ) (l : ℤ) (η ζ : ℂ)
    (c : UnrolledWeightModule n) : Prop :=
  (∃ k, Real.log ‖η‖ ∈ Icc (snakeSpan k).1 (snakeSpan k).2 ∧
    snakeLane o d r f k (Real.log ‖η‖) = laneOf η ∧ c = (snakeTip l n k).1 ∧
    (Real.log ‖η‖ ∈ Ioo (snakeSpan k).1 (snakeSpan k).2 →
      bif (snakeTip l n k).2 then 0 < (ζ / η).re else (ζ / η).re < 0)) ∧
  ((ζ / η).re = 0 →
    Real.log ‖η‖ = peakHeight ∨ Real.log ‖η‖ = 2 * sphereHeight - peakHeight) ∧
  (Real.log ‖η‖ < -sphereHeight ∨ 3 * sphereHeight < Real.log ‖η‖ → (ζ / η).im = 0)

/-- The place of a lane in the cube. -/
theorem one_sub_lane_eq_snakePlace (j : Fin 3) :
    1 - ![outerLane, legLane, middleLane] j / 4 = snakePlace j := by
  fin_cases j
  · simp [snakePlace, outerLane]
  · simp [snakePlace, legLane]
  · simp [snakePlace, middleLane]
    ring

/-- The lanes of the three points of a sphere. -/
theorem leftShell_gradingPoint (m : Fin 3) (w : ℝ) :
    leftShell w (Subtype.val (gradingPoint m).proj) =
      slicePoint (planePos (![outerLane, legLane, middleLane] m) w) := by
  have hu : 4 - 4 * snakePlace m = ![outerLane, legLane, middleLane] m := by
    rw [← one_sub_lane_eq_snakePlace]
    ring
  have h0 := leftShell_snakePlace m 0
  rw [snakeChart_line, hu] at h0
  calc leftShell w (Subtype.val (gradingPoint m).proj)
      = Real.exp (w - snakeHeight 0) • leftShell (snakeHeight 0) (gradingPoint m).proj.1 := by
        rw [leftShell, leftShell, smul_smul, ← Real.exp_add]
        ring_nf
    _ = _ := by
        rw [h0, ← map_smul, ← planePos_eq_smul]

variable {n : ℕ} [n.AtLeastTwo] {l : ℤ}

/-- Turning over and running backwards takes strands to strands. -/
theorem IsOnSnake.turn {η ζ : ℂ} {c : UnrolledWeightModule n}
    (h : IsOnSnake o d r f l η ζ c) (hη : η.im ≠ 0) :
    IsOnSnake o d r f l (turnSlice η) (conj (ζ / η) * turnSlice η) c := by
  have hw := log_norm_turnSlice hη
  have hu := laneOf_turnSlice hη
  have hne : turnSlice η ≠ 0 := by
    rw [← planePos_laneOf hη, turnSlice_planePos]
    exact planePos_ne_zero _ _
  obtain ⟨⟨k, hk, hl, hc, hs⟩, h0, hout⟩ := h
  have him : (conj (ζ / η) * turnSlice η / turnSlice η).im = -(ζ / η).im := by
    rw [mul_div_assoc, div_self hne, mul_one, conj_im]
  have hrate : (conj (ζ / η) * turnSlice η / turnSlice η).re = (ζ / η).re := by
    rw [mul_div_assoc, div_self hne, mul_one, conj_re]
  refine ⟨⟨snakeMirror k, ?_, ?_, ?_, fun hI ↦ ?_⟩, fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [snakeSpan_mirror, hw]
    constructor <;> linarith [hk.1, hk.2]
  · rw [hw, snakeLane_mirror, hl, hu]
  · rw [snakeTip_mirror, hc]
  · rw [snakeSpan_mirror, hw] at hI
    rw [snakeTip_mirror, hrate]
    exact hs ⟨by linarith [hI.2], by linarith [hI.1]⟩
  · rw [hrate] at e
    rw [hw]
    rcases h0 e with e' | e' <;> rw [e'] <;> [right; left] <;> ring
  · rw [hw] at e
    rw [him, hout (e.elim (fun e ↦ .inr (by linarith)) fun e ↦ .inl (by linarith)), neg_zero]

namespace IsLowerLanes

variable (h : IsLowerLanes o d r f)
include h

/-- Lane bounds of a strand. -/
theorem snakeLane_bounds {k : Fin 7} {w : ℝ} (hw : w ∈ Icc (snakeSpan k).1 (snakeSpan k).2) :
    snakeLane o d r f k w ∈ Ioo (0 : ℝ) 8 := by
  obtain ⟨h06, h1, h24, h35⟩ := snakeFold_mem hw
  obtain ⟨hs1, hs2⟩ := sqrt_three_mem
  have h3 : legLane = √3 := rfl
  fin_cases k <;> simp [snakeLane]
  · exact ⟨by linarith [(h.outer_mem _ (h06 (.inl rfl))).1], (h.outer_mem _ (h06 (.inl rfl))).2⟩
  · exact ⟨by linarith [(h.right_mem _ (h1 rfl)).1], by linarith [(h.right_mem _ (h1 rfl)).2]⟩
  · exact ⟨by linarith [(h.rising_mem _ (h24 (.inl rfl))).1],
      by linarith [(h.rising_mem _ (h24 (.inl rfl))).2]⟩
  · exact ⟨by linarith [(h.falling_mem _ (h35 (.inl rfl))).1.1],
      by linarith [(h.falling_mem _ (h35 (.inl rfl))).1.2]⟩
  · exact ⟨by linarith [(h.rising_mem _ (h24 (.inr rfl))).1],
      by linarith [(h.rising_mem _ (h24 (.inr rfl))).2]⟩
  · exact ⟨by linarith [(h.falling_mem _ (h35 (.inr rfl))).1.1],
      by linarith [(h.falling_mem _ (h35 (.inr rfl))).1.2]⟩
  · exact ⟨middleLane_mem.1, by linarith [middleLane_mem.2]⟩

theorem continuousOn_snakeLane (k : Fin 7) :
    ContinuousOn (snakeLane o d r f k) (Icc (snakeSpan k).1 (snakeSpan k).2) := by
  have hc : Continuous snakeFold := continuous_id.min (continuous_const.sub continuous_id)
  fin_cases k
  · exact h.continuousOn_outer.comp hc.continuousOn fun w hw ↦
      (snakeFold_mem (k := 0) hw).1 (.inl rfl)
  · exact h.continuousOn_right.comp hc.continuousOn fun w hw ↦ (snakeFold_mem (k := 1) hw).2.1 rfl
  · exact h.continuousOn_rising.comp hc.continuousOn fun w hw ↦
      (snakeFold_mem (k := 2) hw).2.2.1 (.inl rfl)
  · exact h.continuousOn_falling.comp hc.continuousOn fun w hw ↦
      (snakeFold_mem (k := 3) hw).2.2.2 (.inl rfl)
  · exact h.continuousOn_rising.comp hc.continuousOn fun w hw ↦
      (snakeFold_mem (k := 4) hw).2.2.1 (.inr rfl)
  · exact h.continuousOn_falling.comp hc.continuousOn fun w hw ↦
      (snakeFold_mem (k := 5) hw).2.2.2 (.inr rfl)
  · exact continuousOn_const

/-- At every height the lanes fall along the strands, except where two of them turn into each
other. -/
theorem snakeLane_lt {i j : Fin 7} (hij : i < j) {w : ℝ}
    (hi : w ∈ Icc (snakeSpan i).1 (snakeSpan i).2) (hj : w ∈ Icc (snakeSpan j).1 (snakeSpan j).2)
    (hne : ¬(i = 2 ∧ j = 3 ∧ w = peakHeight ∨
      i = 4 ∧ j = 5 ∧ w = 2 * sphereHeight - peakHeight)) :
    snakeLane o d r f j w < snakeLane o d r f i w := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  obtain ⟨i06, i1, i24, i35⟩ := snakeFold_mem hi
  obtain ⟨j06, j1, j24, j35⟩ := snakeFold_mem hj
  have h3 : legLane = √3 := rfl
  obtain ⟨hs1, hs2⟩ := sqrt_three_mem
  have hm : middleLane < 29 / 20 := by linarith [middleLane_mem.2]
  fin_cases i <;> fin_cases j <;> simp at hij hne <;> simp [snakeLane, snakeSpan] at hi hj ⊢
  all_goals first
    | (exfalso; linarith [hi.1, hi.2, hj.1, hj.2])
    | skip
  · exact (by linarith [(h.outer_mem _ (i06 (.inl rfl))).1, (h.right_mem _ (j1 rfl)).2])
  · exact (by linarith [(h.outer_mem _ (i06 (.inl rfl))).1,
      (h.rising_mem _ (j24 (.inl rfl))).2])
  · exact (by linarith [(h.outer_mem _ (i06 (.inl rfl))).1,
      (h.falling_mem _ (j35 (.inl rfl))).1.2])
  · exact (by linarith [(h.outer_mem _ (i06 (.inl rfl))).1,
      (h.rising_mem _ (j24 (.inr rfl))).2])
  · exact (by linarith [(h.outer_mem _ (i06 (.inl rfl))).1,
      (h.falling_mem _ (j35 (.inr rfl))).1.2])
  · exact (by linarith [(h.outer_mem _ (i06 (.inl rfl))).1])
  · exact (by linarith [(h.right_mem _ (i1 rfl)).1, (h.rising_mem _ (j24 (.inl rfl))).2])
  · exact (by linarith [(h.right_mem _ (i1 rfl)).1,
      (h.falling_mem _ (j35 (.inl rfl))).2.1 (by linarith [(i1 rfl).1])])
  · exact (by linarith [(h.right_mem _ (i1 rfl)).1, (h.rising_mem _ (j24 (.inr rfl))).2])
  · exact (by linarith [(h.right_mem _ (i1 rfl)).1,
      (h.falling_mem _ (j35 (.inr rfl))).2.1 (by linarith [(i1 rfl).1])])
  · exact (by linarith [(h.right_mem _ (i1 rfl)).1])
  · rw [snakeFold_of_le (by linarith [hi.2])]
    exact h.falling_lt_rising w ⟨hi.1, hi.2.lt_of_ne hne⟩
  · exact (by linarith [(h.rising_mem _ (i24 (.inl rfl))).1])
  · exact (by linarith [(h.falling_mem _ (i35 (.inl rfl))).1.1])
  · rw [snakeFold, min_eq_right (by linarith [hi.1])]
    refine h.falling_lt_rising _ ⟨by linarith [hi.2],
      lt_of_le_of_ne (by linarith [hi.1]) fun e ↦ hne (by linarith)⟩
  · exact (by linarith [(h.rising_mem _ (i24 (.inr rfl))).1])
  · exact (by linarith [(h.falling_mem _ (i35 (.inr rfl))).1.1])

/-- The legs meet in lane at the height of the maximum. -/
theorem snakeLane_meet :
    snakeLane o d r f 2 peakHeight = snakeLane o d r f 3 peakHeight ∧
      snakeLane o d r f 4 (2 * sphereHeight - peakHeight) =
        snakeLane o d r f 5 (2 * sphereHeight - peakHeight) := by
  have : snakeFold peakHeight = peakHeight :=
    snakeFold_of_le (by linarith [peakHeight_mem.2, sphereHeight_mem.1])
  simp [snakeLane, snakeFold_sub, this, h.meet]

/-- The net stays below the large sphere, above the left one. -/
theorem log_norm_net_mem {i : Fin 6} (hi : i ≠ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.log ‖shellArc i t‖ ∈ Icc (-sphereHeight) sphereHeight := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
  · exact (h.outer_arc _ (.inl rfl) t ht).1
  · rw [show Real.log ‖shellArc 1 t‖ = _ from log_norm_planePos _ _]
    constructor <;> nlinarith [ht.1, ht.2]
  · exact (h.outer_arc _ (.inr (.inl rfl)) t ht).1
  · exact absurd rfl hi
  · rw [show Real.log ‖shellArc 4 t‖ = leftHeight t from log_norm_planePos _ _]
    rcases le_total t peakTime with htp | htp
    · obtain ⟨⟨a, b⟩, -⟩ := h.rising_arc t ⟨ht.1, htp⟩
      constructor <;> linarith
    · obtain ⟨⟨a, b⟩, -⟩ := h.falling_arc t ⟨htp, ht.2⟩
      constructor <;> linarith
  · rw [show Real.log ‖shellArc 5 t‖ = _ from log_norm_planePos _ _]
    obtain ⟨a, b⟩ := (h.right_arc t ht).1
    constructor <;> linarith

/-- The arcs of the net lie on the strands, rising and falling with them. -/
theorem isOnSnake_net {i : Fin 6} (hi : i ≠ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsOnSnake o d r f l (shellArc i t) (deriv (shellArc i) t) (colour l (-l) n i) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have houter : ∀ γ ∈ ({shellArc 0, shellArc 2, shellCap} : Set (ℝ → ℂ)),
      (deriv γ t / γ t).re < 0 → IsOnSnake o d r f l (γ t) (deriv γ t) (colour l (-l) n 0) :=
    fun γ hγ hneg ↦ by
      obtain ⟨⟨a, b⟩, e⟩ := h.outer_arc γ hγ t ht
      refine ⟨⟨0, ⟨?_, ?_⟩, ?_, rfl, fun _ ↦ hneg⟩, fun e ↦ absurd e hneg.ne,
        fun e' ↦ by rcases e' with e' | e' <;> linarith⟩
      · show snakeLow ≤ _; linarith
      · show _ ≤ snakeHigh; linarith
      · show o (snakeFold _) = _
        rw [snakeFold_of_le b, e]
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
  · exact houter _ (.inl rfl) (rate_shellArc_zero ht)
  · have hr := rate_shellArc_one t
    have hw : Real.log ‖shellArc 1 t‖ = -sphereHeight + 2 * sphereHeight * t :=
      log_norm_planePos _ _
    refine ⟨⟨6, ⟨?_, ?_⟩, (laneOf_planePos _ _).symm, rfl, fun _ ↦ ?_⟩, fun e ↦ ?_, fun e ↦ ?_⟩
    · show snakeLow ≤ _; rw [hw]; nlinarith [ht.1]
    · show _ ≤ snakeHigh; rw [hw]; nlinarith [ht.2]
    · show 0 < _; rw [hr]; linarith
    · rw [hr] at e; linarith
    · rcases e with e | e <;> linarith [(h.log_norm_net_mem (i := 1) hi ht).1,
        (h.log_norm_net_mem (i := 1) hi ht).2]
  · exact houter _ (.inr (.inl rfl)) (rate_rightOuter ht)
  · exact absurd rfl hi
  · have hw : Real.log ‖shellArc 4 t‖ = leftHeight t := log_norm_planePos _ _
    have hu : laneOf (shellArc 4 t) = leftLane t := laneOf_planePos _ _
    have hr := rate_shellArc_four t
    have hpk : 2 * (9 / 10 + sphereHeight) * peakTime = 1 := by
      have : 0 < 9 / 10 + sphereHeight := by linarith
      rw [peakTime]; field_simp
    have hk : 0 < 2 * (9 / 10 + sphereHeight) := by linarith
    have hr' : (deriv (shellArc 4) t / shellArc 4 t).re =
        2 * (9 / 10 + sphereHeight) * (peakTime - t) := by
      rw [hr, mul_sub, hpk]
    refine ⟨?_, fun e ↦ .inl ?_, fun e ↦ ?_⟩
    · rcases le_total t peakTime with htp | htp
      · obtain ⟨hm, hl⟩ := h.rising_arc t ⟨ht.1, htp⟩
        refine ⟨2, by rw [hw]; exact hm, ?_, rfl, fun hI ↦ ?_⟩
        · show r (snakeFold _) = _
          rw [hw, snakeFold_of_le (by linarith [hm.2]), hl, hu]
        · show 0 < _
          rw [hr']
          refine mul_pos hk (sub_pos.2 (htp.lt_of_ne fun e ↦ hI.2.ne ?_))
          rw [hw, e]; rfl
      · obtain ⟨hm, hl⟩ := h.falling_arc t ⟨htp, ht.2⟩
        refine ⟨3, by rw [hw]; exact ⟨by show snakeLow ≤ _; linarith [hm.1], hm.2⟩, ?_, rfl,
          fun hI ↦ ?_⟩
        · show d (snakeFold _) = _
          rw [hw, snakeFold_of_le (by linarith [hm.2]), hl, hu]
        · show _ < (0 : ℝ)
          rw [hr']
          refine mul_neg_of_pos_of_neg hk (sub_neg.2 (htp.lt_of_ne fun e ↦ hI.2.ne ?_))
          rw [hw, ← e]; rfl
    · rw [hr', mul_eq_zero] at e
      rw [hw, ← sub_eq_zero.1 (e.resolve_left hk.ne')]
      rfl
    · rcases e with e | e <;> linarith [(h.log_norm_net_mem (i := 4) hi ht).1,
        (h.log_norm_net_mem (i := 4) hi ht).2]
  · have hw : Real.log ‖shellArc 5 t‖ = -1 / 10 + (sphereHeight + 1 / 10) * t :=
      log_norm_planePos _ _
    have hu : laneOf (shellArc 5 t) = 9 / 5 + (legLane - 9 / 5) * bend t := laneOf_planePos _ _
    have hr := rate_shellArc_five t
    obtain ⟨hm, hl⟩ := h.right_arc t ht
    refine ⟨⟨1, by rw [hw]; exact ⟨hm.1, by show _ ≤ (2 * sphereHeight + 1 / 10); linarith [hm.2]⟩,
      ?_, rfl, fun _ ↦ ?_⟩, fun e ↦ ?_, fun e ↦ ?_⟩
    · show f (snakeFold _) = _
      rw [hw, snakeFold_of_le hm.2, hl, hu]
    · show 0 < _; rw [hr]; linarith
    · rw [hr] at e; linarith
    · rw [hw] at e; rcases e with e | e <;> linarith [hm.1, hm.2]

/-- So does the arc outside. -/
theorem isOnSnake_cap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsOnSnake o d r f l (shellCap t) (deriv shellCap t) (colour l (-l) n 0) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨⟨a, b⟩, e⟩ := h.outer_arc shellCap (.inr (.inr rfl)) t ht
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hneg := rate_shellCap ht
  refine ⟨⟨0, ⟨?_, ?_⟩, ?_, rfl, fun _ ↦ hneg⟩, fun e ↦ absurd e hneg.ne,
    fun e' ↦ by rcases e' with e' | e' <;> linarith⟩
  · show snakeLow ≤ _; linarith
  · show _ ≤ snakeHigh; linarith
  · show o (snakeFold _) = _
    rw [snakeFold_of_le b, e]

/-- A straight lane lies on a strand, running as the point of the sphere has it. -/
theorem isOnSnake_lane (i : Fin (gradingSphere n l).numPoints) {w : ℝ} (hw : w ∈ laneHeights) :
    ∃ u, leftShell w (Subtype.val ((gradingSphere n l).point i).proj) =
        slicePoint (planePos u w) ∧
      IsOnSnake o d r f l (planePos u w)
        ((if (gradingSphere n l).sign i then -1 else 1 : ℝ) * planePos u w)
        ((gradingSphere n l).colour i) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hhigh' : snakeHigh = 2 * sphereHeight - snakeLow := by rw [snakeLow, snakeHigh]; ring
  have hlh : w ∈ Icc snakeLow snakeHigh := by
    rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  refine ⟨_, leftShell_gradingPoint ((gradingSlots l).get i) w, ?_⟩
  have hfold : snakeFold w ∈ Icc snakeLow (-sphereHeight) := by
    rcases hw with ⟨a, b⟩ | ⟨a, b⟩
    · rw [snakeFold_of_le (by linarith)]; exact ⟨a, b⟩
    · rw [snakeFold, min_eq_right (by linarith)]; constructor <;> linarith
  have hrate : ∀ (u : ℝ) (s : ℝ), ((s : ℂ) * planePos u w / planePos u w).re = s := fun u s ↦ by
    rw [mul_div_assoc, div_self (planePos_ne_zero _ _), mul_one, ofReal_re]
  show IsOnSnake o d r f l _
    (((if ![true, true, false] ((gradingSlots l).get i) then -1 else 1 : ℝ))
    * _) (DecoratedSurface.gradingColour n l ((gradingSlots l).get i))
  generalize (gradingSlots l).get i = m
  refine ⟨?_, fun e ↦ ?_, fun _ ↦ ?_⟩
  rotate_left
  · rw [hrate] at e
    fin_cases m <;> simp at e
  · rw [mul_div_assoc, div_self (planePos_ne_zero _ _), mul_one, ofReal_im]
  rw [log_norm_planePos, laneOf_planePos, hrate]
  fin_cases m
  · exact ⟨0, hlh, h.outer_low _ hfold, rfl, fun _ ↦ by simp [snakeTip]⟩
  · rcases hw with hw | hw
    · exact ⟨3, ⟨hw.1, by show w ≤ peakHeight; linarith [hw.2]⟩, h.falling_low _ hfold, rfl,
        fun _ ↦ by simp [snakeTip]⟩
    · exact ⟨5, ⟨by show 2 * sphereHeight - peakHeight ≤ w; linarith [hw.1], hw.2⟩,
        h.falling_low _ hfold, rfl, fun _ ↦ by simp [snakeTip]⟩
  · exact ⟨6, hlh, rfl, rfl, fun _ ↦ by simp [snakeTip]⟩

/-- Every point of a strand is on a straight lane, on the net or on the net turned over. -/
theorem strand_covered (hl : l ≠ 0) {k : Fin 7} {w : ℝ}
    (hw : w ∈ Icc (snakeSpan k).1 (snakeSpan k).2) :
    (w ∈ laneHeights ∧ ∃ i : Fin (gradingSphere n l).numPoints,
      leftShell w (Subtype.val ((gradingSphere n l).point i).proj) =
        slicePoint (planePos (snakeLane o d r f k w) w)) ∨
    planePos (snakeLane o d r f k w) w ∈ shellNet l ∪ turnSlice '' shellNet l := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hslot : ∀ j : Fin 6, j ≠ 3 → ∀ t ∈ Icc (0 : ℝ) 1, shellArc j t ∈ shellNet l := by
    intro j hj t ht
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((RoundPants.mem_slots l (-l) (i := j)).2 (by
      fin_cases j <;> simp [RoundPants.legDegree, hl] at hj ⊢))
    exact .inl (.inr (mem_iUnion.2 ⟨i, t, ht, by rw [show slot l (-l) i = j from hi]⟩))
  have hm : ∀ m : Fin 3, ∃ i : Fin (gradingSphere n l).numPoints,
      (gradingSlots l).get i = m := fun m ↦
    List.mem_iff_get.1 (by rw [gradingSlots, if_neg hl]; fin_cases m <;> simp)
  -- below the large sphere
  have low : ∀ k : Fin 7, ∀ w ∈ Icc (snakeSpan k).1 (snakeSpan k).2, w ≤ sphereHeight →
      (w ∈ Icc snakeLow (-sphereHeight) ∧ ∃ i : Fin (gradingSphere n l).numPoints,
        ∀ x, leftShell x (Subtype.val ((gradingSphere n l).point i).proj) =
          slicePoint (planePos (snakeLane o d r f k w) x)) ∨
      planePos (snakeLane o d r f k w) w ∈ shellNet l := by
    intro k w hw hwH
    have hfold := snakeFold_of_le hwH
    have hlanes : ∀ m : Fin 3, w ∈ Icc snakeLow (-sphereHeight) →
        snakeLane o d r f k w = ![outerLane, legLane, middleLane] m →
        w ∈ Icc snakeLow (-sphereHeight) ∧ ∃ i : Fin (gradingSphere n l).numPoints,
          ∀ x, leftShell x (Subtype.val ((gradingSphere n l).point i).proj) =
            slicePoint (planePos (snakeLane o d r f k w) x) := fun m hw' e ↦ by
      obtain ⟨i, hi⟩ := hm m
      exact ⟨hw', i, fun x ↦
        (leftShell_gradingPoint ((gradingSlots l).get i) x).trans (by rw [hi, e])⟩
    fin_cases k <;> simp [snakeSpan] at hw <;> simp only [snakeLane, hfold] at hlanes ⊢
    · rcases le_total w (-sphereHeight) with hw' | hw'
      · exact .inl (hlanes 0 ⟨hw.1, hw'⟩ (h.outer_low w ⟨hw.1, hw'⟩))
      obtain ⟨γ, hγ, t, ht, e⟩ := h.exists_outer w ⟨hw', hwH⟩
      have hmem : γ t ∈ shellNet l ∧ (γ t).im ≠ 0 := by
        rcases hγ with rfl | rfl | rfl
        · exact ⟨hslot 0 (by decide) t ht, (im_shellArc_pos (i := 0) (by decide) t).ne'⟩
        · exact ⟨hslot 2 (by decide) t ht, (im_shellArc_pos (i := 2) (by decide) t).ne'⟩
        · exact ⟨.inr ⟨t, ht, rfl⟩, (im_shellCap_pos ht).ne'⟩
      refine .inr ?_
      show planePos (o w) w ∈ _
      rw [← e, (h.outer_arc γ hγ t ht).2, planePos_laneOf hmem.2]
      exact hmem.1
    · obtain ⟨t, ht, e⟩ := h.exists_right w ⟨hw.1, hwH⟩
      refine .inr ?_
      show planePos (f w) w ∈ _
      rw [← e, (h.right_arc t ht).2]
      exact hslot 5 (by decide) t ht
    · obtain ⟨t, ht, e⟩ := h.exists_rising w hw
      refine .inr ?_
      show planePos (r w) w ∈ _
      rw [← e, (h.rising_arc t ht).2]
      exact hslot 4 (by decide) t ⟨ht.1, ht.2.trans (by linarith [peakTime_mem.2])⟩
    · rcases le_total w (-sphereHeight) with hw' | hw'
      · exact .inl (hlanes 1 ⟨hw.1, hw'⟩ (h.falling_low w ⟨hw.1, hw'⟩))
      obtain ⟨t, ht, e⟩ := h.exists_falling w ⟨hw', hw.2⟩
      refine .inr ?_
      show planePos (d w) w ∈ _
      rw [← e, (h.falling_arc t ht).2]
      exact hslot 4 (by decide) t ⟨peakTime_mem.1.le.trans ht.1, ht.2⟩
    · linarith [hw.1]
    · linarith [hw.1]
    · rcases le_total w (-sphereHeight) with hw' | hw'
      · exact .inl (hlanes 2 ⟨hw.1, hw'⟩ rfl)
      refine .inr ?_
      convert hslot 1 (by decide) ((w + sphereHeight) / (2 * sphereHeight))
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ using 1
      show planePos middleLane w = planePos middleLane _
      congr 1
      field_simp
      ring
  rcases le_total w sphereHeight with hwH | hwH
  · rcases low k w hw hwH with ⟨hw', i, hi⟩ | hnet
    · exact .inl ⟨.inl hw', i, hi w⟩
    · exact .inr (.inl hnet)
  · set v := 2 * sphereHeight - w with hv
    have hv' : v ∈ Icc (snakeSpan (snakeMirror k)).1 (snakeSpan (snakeMirror k)).2 := by
      rw [snakeSpan_mirror]
      constructor <;> linarith [hw.1, hw.2]
    have he : snakeLane o d r f (snakeMirror k) v = snakeLane o d r f k w :=
      snakeLane_mirror o d r f k w
    rcases low (snakeMirror k) v hv' (by linarith) with ⟨hv'', i, hi⟩ | hnet
    · refine .inl ⟨.inr ⟨by linarith [hv''.2], ?_⟩, i, by rw [hi w, he]⟩
      have : snakeLow + 8 * (2 * sphereHeight + 1) = sphereHeight := sub_add_cancel _ _
      rw [snakeHigh]
      linarith [hv''.1]
    · refine .inr (.inr ⟨_, hnet, ?_⟩)
      rw [he, turnSlice_planePos, hv, sub_sub_cancel]

/-- Off their ends the strands avoid the two squares. -/
theorem strand_notMem {k : Fin 7} {w : ℝ} (hw : w ∈ Ioo (snakeSpan k).1 (snakeSpan k).2) :
    planePos (snakeLane o d r f k w) w ∉
      shellSquare '' Icc 0 1 ∪ turnSlice '' (shellSquare '' Icc 0 1) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hu := h.snakeLane_bounds (Ioo_subset_Icc_self hw)
  obtain ⟨h06, h1, h24, h35⟩ := snakeFold_mem (Ioo_subset_Icc_self hw)
  suffices key : snakeLane o d r f k w ∈ Icc (16 / 10 : ℝ) (19 / 10) →
      ¬(w ∈ Icc (-3 / 10) (-1 / 10) ∨
        w ∈ Icc (2 * sphereHeight + 1 / 10) (2 * sphereHeight + 3 / 10)) by
    rintro (⟨p, hp, e⟩ | ⟨_, ⟨p, hp, rfl⟩, e⟩) <;> rw [shellSquare_of_mem hp] at e <;>
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp <;>
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2
    · obtain ⟨el, ew⟩ := (planePos_inj (by linarith) hu.1).1 e
      exact key ⟨by linarith, by linarith⟩ (.inl ⟨by linarith, by linarith⟩)
    · rw [turnSlice_planePos] at e
      obtain ⟨el, ew⟩ := (planePos_inj (by linarith) hu.1).1 e
      exact key ⟨by linarith, by linarith⟩ (.inr ⟨by linarith, by linarith⟩)
  rintro ⟨ua, ub⟩ hsq
  fin_cases k <;> simp [snakeSpan, snakeLane] at hw ua ub
  · linarith [(h.outer_mem _ (h06 (.inl rfl))).1]
  · rcases hsq with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hw.1, hw.2]
  · rcases hsq with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hw.1, hw.2]
  · rcases hsq with ⟨c1, c2⟩ | ⟨_, _⟩
    · rw [snakeFold_of_le (by linarith)] at ua
      linarith [(h.falling_mem w ⟨hw.1.le, hw.2.le⟩).2.2 ⟨c1, c2⟩]
    · linarith [hw.2]
  · rcases hsq with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hw.1, hw.2]
  · rcases hsq with ⟨_, _⟩ | ⟨c1, c2⟩
    · linarith [hw.1]
    · have e : snakeFold w = 2 * sphereHeight - w := min_eq_right (by linarith)
      have := (h.falling_mem _ (h35 (.inr rfl))).2.2 (by rw [e]; constructor <;> linarith)
      linarith
  · linarith [middleLane_mem.2]

end IsLowerLanes

end Canon.PantsShell

end
