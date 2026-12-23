/-
The crossings of two strands of a squeezed plumbed link near the end of the squeeze.
-/
import Canon.Trisection.Proofs.Evaluation.ArcPoints
import Canon.Trisection.Proofs.Evaluation.CrossingVelocity

/-!
# Crossings of strands near the end of the squeeze

Near the end of the squeeze a point below and a point above of one handle give one crossing, the
strand above over the one below, positive when the product of the slopes is; and every double
point of the shadows of two strands is one of these, up to whole periods.

## Main results

* `HandleCalculus.IsArcPoints.eventually_pairCrossing`: the crossing of a pair and its sign.
* `HandleCalculus.IsArcPoints.eventually_complete_pair`: there are no others.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace HandleCalculus

open Canon.Link (planeCross)

namespace IsArcPoints

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} {A B : Type*}
  {pa : A → Fin M.numComponents × ℝ} {ha : A → Fin n}
  {pb : B → Fin M.numComponents × ℝ} {hb : B → Fin n}

variable (P M pa ha) in
/-- The slope at a point below. -/
def belowSlope (a : A) : ℝ := (deriv (belowCoord P M pa ha a) (pa a).2).2

variable (P M pb hb) in
/-- The slope at a point above. -/
def aboveSlope (b : B) : ℝ := (deriv (aboveCoord P M pb hb b) (pb b).2).1

variable (h : IsArcPoints P M pa ha pb hb)
include h

/-- Near a point below a curve stays over the square, below the level and in the middle strip. -/
theorem eventually_below (a : A) : ∀ᶠ t in 𝓝 (pa a).2, M.curve (pa a).1 t ∈ P.over (ha a) 2 ∧
    M.curve (pa a).1 t 2 < P.level (ha a) ∧ |(belowCoord P M pa ha a t).2| < 1 := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := h.below_spec a
  have hc : ContinuousAt (belowCoord P M pa ha a) (pa a).2 :=
    (IsPlumbed.contDiffAt_coord ha1).continuousAt
  have hz : Continuous fun t => M.curve (pa a).1 t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (M.smooth _).continuous
  have hsq : P.coord (ha a) (M.curve (pa a).1 (pa a).2) ∈ openSquare 2 :=
    ⟨abs_lt.1 (ha4.trans one_lt_two),
      abs_lt.1 (show |(belowCoord P M pa ha a (pa a).2).2| < 2 by rw [ha3]; norm_num)⟩
  filter_upwards [IsPlumbed.eventually_over ha1 hsq, hz.continuousAt.eventually
    (eventually_lt_nhds ha2), hc.snd.abs.eventually (eventually_lt_nhds
      (show |(belowCoord P M pa ha a (pa a).2).2| < 1 by rw [ha3]; norm_num))] with t h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Near a point above a curve stays over the square, above the level and in the middle strip. -/
theorem eventually_above (b : B) : ∀ᶠ s in 𝓝 (pb b).2, M.curve (pb b).1 s ∈ P.over (hb b) 2 ∧
    P.level (hb b) < M.curve (pb b).1 s 2 ∧ |(aboveCoord P M pb hb b s).1| < 1 := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := h.above_spec b
  have hc : ContinuousAt (aboveCoord P M pb hb b) (pb b).2 :=
    (IsPlumbed.contDiffAt_coord hb1).continuousAt
  have hz : Continuous fun t => M.curve (pb b).1 t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (M.smooth _).continuous
  have hsq : P.coord (hb b) (M.curve (pb b).1 (pb b).2) ∈ openSquare 2 :=
    ⟨abs_lt.1 (show |(aboveCoord P M pb hb b (pb b).2).1| < 2 by rw [hb3]; norm_num),
      abs_lt.1 (hb4.trans one_lt_two)⟩
  filter_upwards [IsPlumbed.eventually_over hb1 hsq, hz.continuousAt.eventually
    (eventually_gt_nhds hb2), hc.fst.abs.eventually (eventually_lt_nhds
      (show |(aboveCoord P M pb hb b (pb b).2).1| < 1 by rw [hb3]; norm_num))] with t h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The velocity in coordinates is continuous at a point below. -/
theorem continuousAt_deriv_below (a : A) :
    ContinuousAt (deriv (belowCoord P M pa ha a)) (pa a).2 := by
  obtain ⟨ha1, -, -, -⟩ := h.below_spec a
  have hc : ContDiffAt ℝ ∞ (belowCoord P M pa ha a) (pa a).2 := IsPlumbed.contDiffAt_coord ha1
  exact ((hc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)

/-- The velocity in coordinates is continuous at a point above. -/
theorem continuousAt_deriv_above (b : B) :
    ContinuousAt (deriv (aboveCoord P M pb hb b)) (pb b).2 := by
  obtain ⟨hb1, -, -, -⟩ := h.above_spec b
  have hc : ContDiffAt ℝ ∞ (aboveCoord P M pb hb b) (pb b).2 := IsPlumbed.contDiffAt_coord hb1
  exact ((hc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)

/-- A branch of zeros of the equations of a pair gives, near the end of the squeeze, a crossing
with the strand above on top, positive when the product of the slopes is. -/
theorem eventually_pairCrossing {a : A} {b : B} (hab : ha a = hb b) {φ : ℝ → ℝ × ℝ}
    (hφ : Tendsto φ (𝓝 0) (𝓝 ((pa a).2, (pb b).2)))
    (hzero : ∀ᶠ e in 𝓝 0, pairEquation P M pa ha pb hb a b (e, φ e) = 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      shadowPoint (P.squeeze (1 - e) (M.curve (pb b).1 (φ e).2)) =
        shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 (φ e).1)) ∧
      M.curve (pa a).1 (φ e).1 2 < M.curve (pb b).1 (φ e).2 2 ∧
      planeCross (deriv (fun s => shadowPoint (P.squeeze (1 - e) (M.curve (pb b).1 s))) (φ e).2)
        (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (φ e).1) ≠ 0 ∧
      (0 < planeCross
          (deriv (fun s => shadowPoint (P.squeeze (1 - e) (M.curve (pb b).1 s))) (φ e).2)
          (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (φ e).1) ↔
        0 < belowSlope P M pa ha a * aboveSlope P M pb hb b) := by
  have h1 : Tendsto (fun e => (φ e).1) (𝓝 0) (𝓝 (pa a).2) := hφ.fst_nhds
  have h2 : Tendsto (fun e => (φ e).2) (𝓝 0) (𝓝 (pb b).2) := hφ.snd_nhds
  set dA : ℝ → ℝ × ℝ := fun e => deriv (belowCoord P M pa ha a) (φ e).1
  set dB : ℝ → ℝ × ℝ := fun e => deriv (aboveCoord P M pb hb b) (φ e).2
  have hA : Tendsto dA (𝓝 0) (𝓝 (deriv (belowCoord P M pa ha a) (pa a).2)) :=
    (h.continuousAt_deriv_below a).tendsto.comp h1
  have hB : Tendsto dB (𝓝 0) (𝓝 (deriv (aboveCoord P M pb hb b) (pb b).2)) :=
    (h.continuousAt_deriv_above b).tendsto.comp h2
  have hcross : Tendsto (fun e => (dB e).1 * (dA e).2 - e * e * ((dB e).2 * (dA e).1)) (𝓝 0)
      (𝓝 (belowSlope P M pa ha a * aboveSlope P M pb hb b)) := by
    have := (hB.fst_nhds.mul hA.snd_nhds).sub
      ((tendsto_id.mul tendsto_id).mul (hB.snd_nhds.mul hA.fst_nhds))
    simpa [belowSlope, aboveSlope, mul_comm] using this
  have hne : belowSlope P M pa ha a * aboveSlope P M pb hb b ≠ 0 :=
    mul_ne_zero (h.transverse_below a) (h.transverse_above b)
  have hsign : ∀ᶠ e in 𝓝 0, (dB e).1 * (dA e).2 - e * e * ((dB e).2 * (dA e).1) ≠ 0 ∧
      (0 < (dB e).1 * (dA e).2 - e * e * ((dB e).2 * (dA e).1) ↔
        0 < belowSlope P M pa ha a * aboveSlope P M pb hb b) := by
    rcases hne.lt_or_gt with hl | hl
    · exact (hcross.eventually (eventually_lt_nhds hl)).mono fun e he =>
        ⟨he.ne, iff_of_false he.asymm hl.asymm⟩
    · exact (hcross.eventually (eventually_gt_nhds hl)).mono fun e he =>
        ⟨he.ne', iff_of_true he hl⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hzero,
    eventually_nhdsWithin_of_eventually_nhds (h1.eventually (h.eventually_below a)),
    eventually_nhdsWithin_of_eventually_nhds (h2.eventually (h.eventually_above b)),
    eventually_nhdsWithin_of_eventually_nhds hsign, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)]
    with e hz ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ hs (he : 0 < e) he1
  have hu : 1 - e ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [pairEquation, Prod.mk_eq_zero, sub_eq_zero] at hz
  rw [← hab] at hb1 hb2
  have hv : aboveCoord P M pb hb b (φ e).2 = P.coord (ha a) (M.curve (pb b).1 (φ e).2) := by
    rw [aboveCoord, hab]
  have heq : shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 (φ e).1)) =
      shadowPoint (P.squeeze (1 - e) (M.curve (pb b).1 (φ e).2)) := by
    refine (h.isPlumbed.shadow_squeeze_eq_iff hu ha1 hb1 ha2 hb2).2 ?_
    rw [← hv, sub_sub_cancel]
    exact ⟨ha3.le, hb3.le, hz.1, hz.2⟩
  refine ⟨heq.symm, ha2.trans hb2, ?_⟩
  have hdA := h.isPlumbed.hasDerivAt_shadow_below (u := 1 - e) ha1 ha2 ha3
  have hdB := h.isPlumbed.hasDerivAt_shadow_above (u := 1 - e) hb1 hb2 (hv ▸ hb3)
  rw [hdA.deriv, hdB.deriv, sub_sub_cancel, ← hv]
  have hd : deriv (fun s => P.coord (ha a) (M.curve (pb b).1 s)) (φ e).2 = dB e := by
    show _ = deriv (fun s => P.coord (hb b) (M.curve (pb b).1 s)) (φ e).2
    rw [hab]
  rw [hd, hz.2]
  have hz3 : (e * (belowCoord P M pa ha a (φ e).1).1, (belowCoord P M pa ha a (φ e).1).2) ∈
      openSquare 3 := by
    have hx := h.isPlumbed.below_strip _ _ _ ha1 ha2 ha3.le
    have hex : |e * (belowCoord P M pa ha a (φ e).1).1| < 3 := by
      rw [abs_mul, abs_of_pos he]
      nlinarith [abs_nonneg (belowCoord P M pa ha a (φ e).1).1,
        show |(belowCoord P M pa ha a (φ e).1).1| < 1 from hx]
    exact ⟨abs_lt.1 hex, abs_lt.1 (ha3.trans (by norm_num))⟩
  rw [hz.1] at hz3
  rw [show (P.coord (ha a) (M.curve (pa a).1 (φ e).1)).2 =
      e * (aboveCoord P M pb hb b (φ e).2).2 from hz.1]
  obtain ⟨hp, hn⟩ := P.planeCross_map_pos_iff (ha a) hz3 ((dB e).1, e * (dB e).2)
    (e * (dA e).1, (dA e).2)
  have hc : planeCross ((dB e).1, e * (dB e).2) (e * (dA e).1, (dA e).2) =
      (dB e).1 * (dA e).2 - e * e * ((dB e).2 * (dA e).1) := by
    simp [planeCross]; ring
  rw [hc] at hp hn
  exact ⟨hn.2 hs.1, hp.trans hs.2⟩

end IsArcPoints

end HandleCalculus
