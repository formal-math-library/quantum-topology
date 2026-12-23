import Canon.Other.Proofs.Lemmas.Skein.BandModel.BentChord
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Layout

/-!
# A bent chord between two ports

Given the speeds at which a diagram passes the two ports, the turned curve of a bend is run in the
unit time so that it leaves each port straight outwards at that speed. At every stage the curve is
immersed, does not meet itself and is outside the circle only near its ports; at the last stage it
is the rounded straight chord.
-/

noncomputable section

open Set Real
open scoped RealInnerProductSpace ContDiff Topology

namespace Canon.Skein.BandModel.Bend

variable (B : Bend)

/-- The time needed by the first turn at the stage `s` for the speed `v`. -/
def turnTime (v s : ℝ) : ℝ := v / ‖B.startVel s‖

/-- The bend at the stage `s`, leaving its first end towards `n` at the speed `v` and its last end
towards `m` at the speed `w`, run in the unit time. -/
def curve (n m : Plane) (v w s τ : ℝ) : Plane :=
  B.turnedPath n m (B.turnTime v s) (B.reverse.turnTime w s) s
    (pieceTime (-B.turnTime v s) (1 + B.reverse.turnTime w s) (B.turnTime v s)
      (B.reverse.turnTime w s) τ)

/-- Reversed time gives the curve of the reversed bend. -/
lemma curve_reverse (n m : Plane) (v w s τ : ℝ) :
    B.reverse.curve m n w v s τ = B.curve n m v w s (1 - τ) := by
  have h := pieceTime_reverse (-B.turnTime v s) (1 + B.reverse.turnTime w s) 1 (B.turnTime v s)
    (B.reverse.turnTime w s) τ
  rw [show (1 : ℝ) - (1 + B.reverse.turnTime w s) = -B.reverse.turnTime w s by ring,
    show (1 : ℝ) - -B.turnTime v s = 1 + B.turnTime v s by ring] at h
  have hr : B.reverse.reverse = B := rfl
  simp only [curve, hr]
  rw [h, turnedPath_reverse]

namespace IsValid

variable {B} (h : B.IsValid) {n m : Plane} {v w s : ℝ}

include h in
/-- The turn time is positive and is passed at the given speed. -/
lemma turnTime_spec (hs : s ∈ Icc (0 : ℝ) 1) (hv : 0 < v) :
    0 < B.turnTime v s ∧ B.turnTime v s * ‖B.startVel s‖ = v :=
  have hp : 0 < ‖B.startVel s‖ := norm_pos_iff.2 (h.startVel_ne_zero hs)
  ⟨div_pos hv hp, div_mul_cancel₀ _ hp.ne'⟩

include h in
/-- At the last stage the curve is the rounded straight chord. -/
lemma curve_one (n m : Plane) (v w τ : ℝ) :
    B.curve n m v w 1 τ = chordPath B.start B.finish n m (v / ‖B.finish - B.start‖)
      (w / ‖B.finish - B.start‖)
      (pieceTime (-(v / ‖B.finish - B.start‖)) (1 + w / ‖B.finish - B.start‖)
        (v / ‖B.finish - B.start‖) (w / ‖B.finish - B.start‖) τ) := by
  have h1 : B.startVel 1 = B.finish - B.start := by simp [startVel]
  have h2 : B.reverse.startVel 1 = -(B.finish - B.start) := by
    simp [startVel, start, finish, reverse]
  simp only [curve, turnTime, turnedPath, chordPath, h.path_one, h1, h2, norm_neg]
  module

variable (hn : ‖n‖ = 1) (ha : 0 < ⟪B.start, n⟫) (hm : ‖m‖ = 1) (hb : 0 < ⟪B.finish, m⟫)
  (hs : s ∈ Icc (0 : ℝ) 1) (hv : 0 < v) (hw : 0 < w)
include h hn ha hm hb hs hv hw

omit hm hb in
/-- Near the first end the curve is the outward straight line. -/
lemma curve_start {t : ℝ} (ht : t < 1 / 3) :
    B.curve n m v w s t = B.start + (v * (1 - t)) • n := by
  obtain ⟨hδ, eδ⟩ := h.turnTime_spec hs hv
  obtain ⟨hε, -⟩ := h.symm.turnTime_spec hs hw
  rw [curve, pieceTime_start _ _ _ _ ht.le,
    h.turnedPath_start hn ha hδ hs hε (by nlinarith)]
  congr 2
  linear_combination (1 - t) * eδ

/-- For slow turns the curve stays in the unit disc. -/
lemma norm_curve_lt (hv' : v ≤ 1 / 10) (hw' : w ≤ 1 / 10) {τ : ℝ}
    (hτ : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ)) : ‖B.curve n m v w s τ‖ < 1 := by
  obtain ⟨hδ, eδ⟩ := h.turnTime_spec hs hv
  obtain ⟨hε, eε⟩ := h.symm.turnTime_spec hs hw
  obtain ⟨t₁, t₂⟩ := pieceTime_mem (A := -B.turnTime v s) (B := 1 + B.reverse.turnTime w s) hδ hε
    (by linarith) hτ
  rw [curve]
  set u := pieceTime (-B.turnTime v s) (1 + B.reverse.turnTime w s) (B.turnTime v s)
    (B.reverse.turnTime w s) τ
  rcases lt_or_ge u 0 with hu | hu
  · have h1 := (h.norm_gt_of_neg (m := m) (δ := B.turnTime v s) hn ha hs hε hu).2
    have h2 := norm_le_norm_add_norm_sub'
      (B.turnedPath n m (B.turnTime v s) (B.reverse.turnTime w s) s u) B.start
    rw [h.norm_start] at h2
    nlinarith [norm_nonneg (B.startVel s)]
  rcases lt_or_ge 1 u with hu' | hu'
  · have h1 := (h.norm_gt_of_one_lt (n := n) (ε := B.reverse.turnTime w s) hδ hs hm hb hu').2
    have h2 := norm_le_norm_add_norm_sub'
      (B.turnedPath n m (B.turnTime v s) (B.reverse.turnTime w s) s u) B.finish
    rw [h.norm_finish] at h2
    nlinarith [norm_nonneg (B.reverse.startVel s)]
  · exact (h.norm_turnedPath_le hδ hs hε ⟨hu, hu'⟩).trans_lt (by norm_num)

/-- On its half-open time interval the curve is inside the circle, on the way of the bend, or
nearer to one of its ends than the speed there, or it is the initial point. -/
lemma curve_cases {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) :
    (‖B.curve n m v w s τ‖ < 3 / 4 ∧
      ∃ u ∈ Ioo (0 : ℝ) 1, B.curve n m v w s τ = B.path s u) ∨
    (3 / 4 ≤ ‖B.curve n m v w s τ‖ ∧
      ((‖B.curve n m v w s τ - B.start‖ ≤ v ∧
          (v ≤ ‖B.curve n m v w s τ - B.start‖ → τ = 0)) ∨
        ‖B.curve n m v w s τ - B.finish‖ < w)) := by
  obtain ⟨hδ, eδ⟩ := h.turnTime_spec hs hv
  obtain ⟨hε, eε⟩ := h.symm.turnTime_spec hs hw
  obtain ⟨-, hmono, hmem⟩ := pieceTime_spec (A := -B.turnTime v s)
    (B := 1 + B.reverse.turnTime w s) hδ hε (by linarith)
  obtain ⟨t₁, t₂⟩ := hmem τ hτ
  rw [curve]
  set u := pieceTime (-B.turnTime v s) (1 + B.reverse.turnTime w s) (B.turnTime v s)
    (B.reverse.turnTime w s) τ with hu_def
  rcases lt_or_ge u 0 with hu | hu
  · obtain ⟨g1, g2⟩ := h.norm_gt_of_neg (m := m) (δ := B.turnTime v s) hn ha hs hε hu
    have hle : -u * ‖B.startVel s‖ ≤ v := by nlinarith [norm_nonneg (B.startVel s)]
    refine .inr ⟨g1.le, .inl ⟨g2.trans hle, fun hge => ?_⟩⟩
    have : u = -B.turnTime v s := by
      nlinarith [norm_pos_iff.2 (h.startVel_ne_zero hs)]
    refine hmono.injOn (Ico_subset_Icc_self hτ) (left_mem_Icc.2 zero_le_one) ?_
    rw [← hu_def, this, pieceTime_start _ _ _ _ (by norm_num), mul_zero, add_zero]
  rcases lt_or_ge 1 u with hu' | hu'
  · obtain ⟨g1, g2⟩ := h.norm_gt_of_one_lt (n := n) (ε := B.reverse.turnTime w s) hδ hs hm hb hu'
    refine .inr ⟨g1.le, .inr (g2.trans_lt ?_)⟩
    nlinarith [norm_pos_iff.2 (h.symm.startVel_ne_zero hs)]
  rw [turnedPath_eq_path hδ hε (by linarith) (by linarith)]
  rcases eq_or_lt_of_le hu with e | e
  · rw [← e, h.path_eq_start s (h.size_le_along le_rfl), zero_smul, add_zero, h.norm_start,
      sub_self, norm_zero]
    exact .inr ⟨le_rfl, .inl ⟨hv.le, fun hge => absurd hge hv.not_ge⟩⟩
  rcases eq_or_lt_of_le hu' with e' | e'
  · rw [e', ← path_reverse, sub_self, h.symm.path_eq_start s (h.symm.size_le_along le_rfl),
      zero_smul, add_zero, show B.reverse.start = B.finish from rfl, h.norm_finish, sub_self,
      norm_zero]
    exact .inr ⟨le_rfl, .inr hw⟩
  · exact .inl ⟨h.norm_path_lt hs ⟨e, e'⟩, u, ⟨e, e'⟩, rfl⟩

/-- The curve is immersed. -/
lemma deriv_curve_ne_zero {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    deriv (B.curve n m v w s) τ ≠ 0 := by
  obtain ⟨hδ, -⟩ := h.turnTime_spec hs hv
  obtain ⟨hε, -⟩ := h.symm.turnTime_spec hs hw
  have ht := (pieceTime_spec (A := -B.turnTime v s)
    (B := 1 + B.reverse.turnTime w s) hδ hε (by linarith)).1 τ hτ
  set g := pieceTime (-B.turnTime v s) (1 + B.reverse.turnTime w s) (B.turnTime v s)
    (B.reverse.turnTime w s)
  have hc := h.deriv_turnedPath_ne_zero hn ha hδ hs hm hb hε (g τ)
  show deriv (B.turnedPath n m (B.turnTime v s) (B.reverse.turnTime w s) s ∘ g) τ ≠ 0
  rw [deriv.scomp τ (differentiableAt_of_deriv_ne_zero hc)
    (differentiableAt_of_deriv_ne_zero ht.ne')]
  exact smul_ne_zero ht.ne' hc

/-- The curve does not meet itself when the ends are far apart. -/
lemma injOn_curve (hfar : v + w < ‖B.finish - B.start‖) :
    InjOn (B.curve n m v w s) (Ico 0 1) := by
  obtain ⟨hδ, eδ⟩ := h.turnTime_spec hs hv
  obtain ⟨hε, eε⟩ := h.symm.turnTime_spec hs hw
  obtain ⟨-, hmono, hmem⟩ := pieceTime_spec (A := -B.turnTime v s)
    (B := 1 + B.reverse.turnTime w s) hδ hε (by linarith)
  intro σ hσ τ hτ he
  refine hmono.injOn (Ico_subset_Icc_self hσ) (Ico_subset_Icc_self hτ) ?_
  exact h.injOn_turnedPath hn ha hδ hs hm hb hε (by rw [eδ, eε]; exact hfar)
    ⟨(hmem σ hσ).1, (hmem σ hσ).2.le⟩ ⟨(hmem τ hτ).1, (hmem τ hτ).2.le⟩ he

omit hn ha hm hb hs in
/-- Along a smooth change of the stage the curve depends smoothly on the parameter and the time. -/
lemma contDiff_curve (n m : Plane) {stage : ℝ → ℝ} (hstage : ContDiff ℝ ∞ stage)
    (hst : ∀ r, stage r ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => B.curve n m v w (stage p.1) p.2 := by
  have hT : ∀ {C : Bend}, C.IsValid → ∀ z : ℝ,
      ContDiff ℝ ∞ fun r => C.turnTime z (stage r) := fun {C} hC z => by
    have hv : ContDiff ℝ ∞ fun r => C.startVel (stage r) := by
      simp only [startVel]; fun_prop
    exact contDiff_const.div (hv.norm ℝ fun r => hC.startVel_ne_zero (hst r))
      fun r => norm_ne_zero_iff.2 (hC.startVel_ne_zero (hst r))
  have hδ := hT h v
  have hε := hT h.symm w
  have hc := h.contDiff_turnedPath n m hst hstage hδ hε
    (fun r => (h.turnTime_spec (hst r) hv).1.ne') fun r => (h.symm.turnTime_spec (hst r) hw).1.ne'
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => pieceTime (-B.turnTime v (stage p.1))
      (1 + B.reverse.turnTime w (stage p.1)) (B.turnTime v (stage p.1))
      (B.reverse.turnTime w (stage p.1)) p.2 :=
    contDiff_pieceTime.comp (((hδ.comp contDiff_fst).neg).prodMk
      ((contDiff_const.add (hε.comp contDiff_fst)).prodMk
        ((hδ.comp contDiff_fst).prodMk ((hε.comp contDiff_fst).prodMk contDiff_snd))))
  simp only [curve]
  exact ContDiff.comp (g := fun q : ℝ × ℝ => B.turnedPath n m (B.turnTime v (stage q.1))
    (B.reverse.turnTime w (stage q.1)) (stage q.1) q.2)
    (f := fun p : ℝ × ℝ => (p.1, pieceTime (-B.turnTime v (stage p.1))
      (1 + B.reverse.turnTime w (stage p.1)) (B.turnTime v (stage p.1))
      (B.reverse.turnTime w (stage p.1)) p.2)) hc (contDiff_fst.prodMk ht)

end IsValid

end Canon.Skein.BandModel.Bend
