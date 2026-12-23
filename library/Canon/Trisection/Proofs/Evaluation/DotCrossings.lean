/-
The crossings of a circle of a dot with a squeezed plumbed link near the end of the squeeze.
-/
import Canon.Trisection.Proofs.Evaluation.PairCrossings

/-!
# Crossings with circles of dots near the end of the squeeze

Near the end of the squeeze a point below and a place of a circle at its offset give one
crossing, the circle on top where the cosine is negative, positive when the slope is negative.

## Main results

* `HandleCalculus.IsArcPoints.eventually_dotCrossing`: the crossing and its sign.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace HandleCalculus

open Canon.Link (planeCross)

/-- The velocity of the shadow of a circle of a dot. -/
theorem PlumbingCharts.hasDerivAt_shadow_dot {n : ℕ} (P : PlumbingCharts n) (u : ℝ) (i : Fin n)
    {θ d₁ : ℝ} (h : HasDerivAt (fun s => dotOffset (2 * π * s)) d₁ θ) :
    HasDerivAt (fun s => shadowPoint (P.dot u i s))
      (fderiv ℝ (P.map i) (dotShape u θ)
        ((1 - u) * d₁, (1 - u) * (-(Real.sin (2 * π * θ)) * (2 * π) / 8))) θ := by
  have hθ : HasDerivAt (fun s => 2 * π * s) (2 * π) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * π)
  have hs : HasDerivAt (dotShape u)
      ((1 - u) * d₁, (1 - u) * (-(Real.sin (2 * π * θ)) * (2 * π) / 8)) θ :=
    (h.const_mul (1 - u)).prodMk (((hθ.cos.div_const 8).const_add (3 / 2 * u)).const_mul (1 - u))
  refine (((P.contDiff_map i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hs)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [shadowPoint, PlumbingCharts.dot]

/-- The height of a circle on top. -/
theorem dotHeight_of_cos_lt {c D θ : ℝ} (h : Real.cos θ < -(1 / 2)) : dotHeight c D θ = c := by
  rw [dotHeight, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

/-- The height of a circle underneath. -/
theorem dotHeight_of_lt_cos {c D θ : ℝ} (h : 1 / 2 < Real.cos θ) : dotHeight c D θ = c - D := by
  rw [dotHeight, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

namespace IsArcPoints

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} {A B : Type*}
  {pa : A → Fin M.numComponents × ℝ} {ha : A → Fin n}
  {pb : B → Fin M.numComponents × ℝ} {hb : B → Fin n}
  (h : IsArcPoints P M pa ha pb hb)
include h

/-- A branch of zeros of the equations of a point below and a place of a circle gives, near the
end of the squeeze, a crossing, the circle on top exactly when the cosine is negative, positive
when the slope is negative. -/
theorem eventually_dotCrossing (a : A) {θ₀ : ℝ}
    (hθ : dotOffset (2 * π * θ₀) = (belowCoord P M pa ha a (pa a).2).1) {φ : ℝ → ℝ × ℝ}
    (hφ : Tendsto φ (𝓝 0) (𝓝 ((pa a).2, θ₀)))
    (hzero : ∀ᶠ e in 𝓝 0, dotEquation P M pa ha a (e, φ e) = 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      shadowPoint (P.dot (1 - e) (ha a) (φ e).2) =
        shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 (φ e).1)) ∧
      (if Real.cos (2 * π * θ₀) < 0 then
        M.curve (pa a).1 (φ e).1 2 < P.dot (1 - e) (ha a) (φ e).2 2
      else P.dot (1 - e) (ha a) (φ e).2 2 < M.curve (pa a).1 (φ e).1 2) ∧
      planeCross (deriv (fun s => shadowPoint (P.dot (1 - e) (ha a) s)) (φ e).2)
        (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (φ e).1) ≠ 0 ∧
      (0 < planeCross (deriv (fun s => shadowPoint (P.dot (1 - e) (ha a) s)) (φ e).2)
        (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (φ e).1) ↔
        (Real.cos (2 * π * θ₀) < 0 ↔ belowSlope P M pa ha a < 0)) := by
  obtain ⟨-, -, -, ha4⟩ := h.below_spec a
  have h1 : Tendsto (fun e => (φ e).1) (𝓝 0) (𝓝 (pa a).2) := hφ.fst_nhds
  have h2 : Tendsto (fun e => (φ e).2) (𝓝 0) (𝓝 θ₀) := hφ.snd_nhds
  have hoff : |dotOffset (2 * π * θ₀)| < 1 := hθ ▸ ha4
  obtain ⟨d, hd, hd0⟩ := exists_hasDerivAt_dotOffset hoff
  set c₀ := Real.cos (2 * π * θ₀) with hc₀
  have hcv := lt_abs.1 (half_lt_abs_cos_of_abs_dotOffset_lt hoff)
  rw [← hc₀] at hcv
  set dO : ℝ → ℝ := fun θ => deriv (fun s => dotOffset (2 * π * s)) θ
  have hsm : ContDiff ℝ ∞ fun s => dotOffset (2 * π * s) := by unfold dotOffset; fun_prop
  have hO : Tendsto (fun e => dO (φ e).2) (𝓝 0) (𝓝 (c₀ * d)) := by
    rw [← hd.deriv]
    exact ((hsm.continuous_deriv (by simp)).tendsto θ₀).comp h2
  have hA : Tendsto (fun e => deriv (belowCoord P M pa ha a) (φ e).1) (𝓝 0)
      (𝓝 (deriv (belowCoord P M pa ha a) (pa a).2)) :=
    (h.continuousAt_deriv_below a).tendsto.comp h1
  let S : ℝ → ℝ := fun e => dO (φ e).2 * (deriv (belowCoord P M pa ha a) (φ e).1).2 -
    e * (-(Real.sin (2 * π * (φ e).2)) * (2 * π) / 8 * (deriv (belowCoord P M pa ha a) (φ e).1).1)
  have hS : Tendsto S (𝓝 0) (𝓝 (c₀ * d * belowSlope P M pa ha a)) := by
    have hsin : Tendsto (fun e => -(Real.sin (2 * π * (φ e).2)) * (2 * π) / 8) (𝓝 0)
        (𝓝 (-(Real.sin (2 * π * θ₀)) * (2 * π) / 8)) :=
      ((show Continuous fun θ => -(Real.sin (2 * π * θ)) * (2 * π) / 8 by fun_prop).tendsto θ₀).comp
        h2
    have := (hO.mul hA.snd_nhds).sub (tendsto_id.mul (hsin.mul hA.fst_nhds))
    simpa [S, belowSlope] using this
  have hk : belowSlope P M pa ha a ≠ 0 := h.transverse_below a
  have hne : c₀ * d * belowSlope P M pa ha a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by rcases hcv with hh | hh <;> intro h0 <;> linarith) hd0.ne') hk
  have hiff : 0 < c₀ * d * belowSlope P M pa ha a ↔ (c₀ < 0 ↔ belowSlope P M pa ha a < 0) := by
    rcases hk.lt_or_gt with hb' | hb' <;> rcases hcv with hh | hh
    · exact iff_of_false (mul_neg_of_pos_of_neg (mul_pos (by linarith) hd0) hb').asymm
        fun h' => absurd (h'.2 hb') (by linarith)
    · exact iff_of_true (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) hd0) hb')
        (iff_of_true (by linarith) hb')
    · exact iff_of_true (mul_pos (mul_pos (by linarith) hd0) hb')
        (iff_of_false (by linarith) hb'.asymm)
    · exact iff_of_false (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hd0) hb').asymm
        fun h' => absurd (h'.1 (by linarith)) hb'.asymm
  have hsign : ∀ᶠ e in 𝓝 0, S e ≠ 0 ∧
      (0 < S e ↔ (c₀ < 0 ↔ belowSlope P M pa ha a < 0)) := by
    rcases hne.lt_or_gt with hl | hl
    · exact (hS.eventually (eventually_lt_nhds hl)).mono fun e he =>
        ⟨he.ne, (iff_of_false he.asymm hl.asymm).trans hiff⟩
    · exact (hS.eventually (eventually_gt_nhds hl)).mono fun e he =>
        ⟨he.ne', (iff_of_true he hl).trans hiff⟩
  have hcos : ∀ᶠ e in 𝓝 0, (c₀ < 0 → Real.cos (2 * π * (φ e).2) < -(1 / 2)) ∧
      (¬c₀ < 0 → 1 / 2 < Real.cos (2 * π * (φ e).2)) := by
    have hc : Tendsto (fun e => Real.cos (2 * π * (φ e).2)) (𝓝 0) (𝓝 c₀) :=
      ((show Continuous fun θ => Real.cos (2 * π * θ) by fun_prop).tendsto θ₀).comp h2
    rcases hcv with hh | hh
    · exact (hc.eventually (eventually_gt_nhds hh)).mono fun e he =>
        ⟨fun h' => absurd h' (by linarith), fun _ => he⟩
    · exact (hc.eventually (eventually_lt_nhds (show c₀ < -(1 / 2) by linarith))).mono fun e he =>
        ⟨fun _ => he, fun h' => absurd (show c₀ < 0 by linarith) h'⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hzero,
    eventually_nhdsWithin_of_eventually_nhds (h1.eventually (h.eventually_below a)),
    eventually_nhdsWithin_of_eventually_nhds hsign, eventually_nhdsWithin_of_eventually_nhds hcos,
    self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)]
    with e hz ⟨ha1, ha2, ha3⟩ hs hcs (he : 0 < e) he1
  have hu : 1 - e ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [dotEquation, Prod.mk_eq_zero, sub_eq_zero] at hz
  have heq : shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 (φ e).1)) =
      shadowPoint (P.dot (1 - e) (ha a) (φ e).2) :=
    (h.isPlumbed.shadow_squeeze_eq_dot_iff hu ha1 ha2).2 ⟨ha3.le, hz.1, hz.2⟩
  refine ⟨heq.symm, ?_, ?_⟩
  · have hdot : P.dot (1 - e) (ha a) (φ e).2 2 =
        dotHeight (P.level (ha a)) (P.depth (ha a)) (2 * π * (φ e).2) := by
      simp [PlumbingCharts.dot]
    rw [hdot]
    split_ifs with hneg
    · rw [dotHeight_of_cos_lt (hcs.1 hneg)]; exact ha2
    · rw [dotHeight_of_lt_cos (hcs.2 hneg)]; exact h.isPlumbed.depth_lt _ _ _ ha1 ha2
  have hdA := h.isPlumbed.hasDerivAt_shadow_below (u := 1 - e) ha1 ha2 ha3
  have hdD := P.hasDerivAt_shadow_dot (1 - e) (ha a)
    ((hsm.differentiable (by simp) (φ e).2).hasDerivAt)
  rw [hdA.deriv, hdD.deriv, sub_sub_cancel]
  have hshape : (e * (P.coord (ha a) (M.curve (pa a).1 (φ e).1)).1,
      (P.coord (ha a) (M.curve (pa a).1 (φ e).1)).2) = dotShape (1 - e) (φ e).2 := by
    refine Prod.ext ?_ hz.1
    show e * (P.coord (ha a) (M.curve (pa a).1 (φ e).1)).1 =
      (1 - (1 - e)) * dotOffset (2 * π * (φ e).2)
    rw [sub_sub_cancel, ← hz.2]
    rfl
  rw [hshape]
  have hz3 : dotShape (1 - e) (φ e).2 ∈ openSquare 3 :=
    PlumbingCharts.closedSquare_subset (r := 2) (by norm_num) (PlumbingCharts.mem_closedSquare_iff.2
      ⟨(dotShape_mem hu _).1.trans (by norm_num), (dotShape_mem hu _).2.trans (by norm_num)⟩)
  obtain ⟨hp, hn⟩ := P.planeCross_map_pos_iff (ha a) hz3
    (e * dO (φ e).2, e * (-(Real.sin (2 * π * (φ e).2)) * (2 * π) / 8))
    (e * (deriv (belowCoord P M pa ha a) (φ e).1).1,
      (deriv (belowCoord P M pa ha a) (φ e).1).2)
  have hc : planeCross (e * dO (φ e).2, e * (-(Real.sin (2 * π * (φ e).2)) * (2 * π) / 8))
      (e * (deriv (belowCoord P M pa ha a) (φ e).1).1,
        (deriv (belowCoord P M pa ha a) (φ e).1).2) = e * S e := by
    simp [planeCross, S]; ring
  rw [hc] at hp hn
  exact ⟨hn.2 (mul_ne_zero he.ne' hs.1), hp.trans ((mul_pos_iff_of_pos_left he).trans hs.2)⟩

end IsArcPoints

end HandleCalculus
