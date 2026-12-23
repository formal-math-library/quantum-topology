/-
The legs of the second ball are the ribbons of an upper half.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ColegHeights
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.HalfSquares

/-!
# The upper half of the picture

The framings of the legs of the second ball point to the front: where all is turned by a right
angle they leave the plane of the axes, and on the straight ribbon the motion turns them from the
second axis to the third while the turn of space goes from the right angle to none.  With the
places and heights of the legs this gives the properties of an upper half.

## Main results

* `BordismPresentation.ModularFunctor.slabColegFraming_fst_pos`.
* `BordismPresentation.ModularFunctor.exists_isHalfData_colegs`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The turn of the framing at the height `r` of the shell: acute below `17 / 16`, not zero above
`67 / 64`. -/
theorem shellTurn_mem (r : ℝ) :
    0 ≤ Real.cos (smoothStep (1 / 2) 1 (smoothStep (1 / 32) (1 / 16) (r - 1)) * (π / 2)) ∧
      0 ≤ Real.sin (smoothStep (1 / 2) 1 (smoothStep (1 / 32) (1 / 16) (r - 1)) * (π / 2)) ∧
      (r < 17 / 16 →
        0 < Real.cos (smoothStep (1 / 2) 1 (smoothStep (1 / 32) (1 / 16) (r - 1)) * (π / 2))) ∧
      (67 / 64 < r →
        0 < Real.sin (smoothStep (1 / 2) 1 (smoothStep (1 / 32) (1 / 16) (r - 1)) * (π / 2))) := by
  set s := smoothStep (1 / 32) (1 / 16) (r - 1) with hs
  have h0 := smoothStep_nonneg (1 / 2) 1 s
  have h1 := smoothStep_le_one (1 / 2) 1 s
  have hπ : 0 < π / 2 := by positivity
  have hlo : 0 ≤ smoothStep (1 / 2) 1 s * (π / 2) := by positivity
  have hhi : smoothStep (1 / 2) 1 s * (π / 2) ≤ π / 2 := mul_le_of_le_one_left hπ.le h1
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhi⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith), fun hr => ?_, fun hr => ?_⟩
  · have hs1 : s < 1 := by
      rw [hs, smoothStep]
      exact Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by norm_num)).2 (by linarith))
    have : smoothStep (1 / 2) 1 s < 1 := by
      rw [smoothStep]
      exact Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by norm_num)).2 (by linarith))
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, mul_lt_of_lt_one_left hπ this⟩
  · have hs1 : 1 / 2 < s := by
      rcases lt_or_ge (r - 1) (1 / 16) with h | h
      · rw [hs]
        refine (smoothStep_midpoint (by norm_num)).symm.le.trans_lt
          (strictMonoOn_smoothStep (by norm_num) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, h.le⟩ (by linarith))
      · rw [hs, smoothStep_of_ge (by norm_num) h]
        norm_num
    have : 0 < smoothStep (1 / 2) 1 s := by
      rw [smoothStep]
      exact Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos this hπ) (by linarith)

/-- Across the page the legs of the second ball move against the second axis of the cylinder, the
straight one turning to the third. -/
theorem exists_hasDerivAt_hopfSpace_coleg (k : Fin 3) {t : ℝ} (ht : t < 1) :
    ∃ v, HasDerivAt (fun x => hopfSpace turnedMotion (x, (colegPath k t).2.1, 1 - t)) v (1 / 2) ∧
      (k ≠ 0 ∨ 1 - t < 17 / 16 → v.2.1 < 0) ∧
      (k = 0 → v.2.1 ≤ 0 ∧ (67 / 64 < 1 - t → 0 < v.2.2)) := by
  rcases lt_or_ge (1 - t) (33 / 32) with h | h
  · obtain ⟨c, hc, hv⟩ := hasDerivAt_hopfSpace_cone isSupportedFamily_turnedMotion
      (colegPath k t).2.1 (show 0 < 1 - t by linarith) h
    exact ⟨_, hv, fun _ => neg_neg_of_pos hc,
      fun _ => ⟨(neg_neg_of_pos hc).le, fun h' => absurd h' (by linarith)⟩⟩
  rw [show (colegPath k t).2.1 = holePlace k by rw [colegPath_of_le k (by linarith)]]
  rcases fin_three_cases k with rfl | hk
  · obtain ⟨c0, s0, cpos, spos⟩ := shellTurn_mem (1 - t)
    rcases le_or_gt (1 - t) (9 / 8) with h' | h'
    · obtain ⟨e, he, hv⟩ := hasDerivAt_hopfSpace_ray_first isSupportedFamily_turnedMotion
        (show 0 < 1 - t by linarith) h'
      obtain ⟨K, hK, hI⟩ := fderiv_turnedMotion_centre_I
        (smoothStep (1 / 32) (1 / 16) (1 - t - 1))
      rw [hI, fderiv_bandDir_real (turnedMotion_centre_im _)] at hv
      have hw := bandWidth_pos
      refine ⟨_, hv, fun hh => ?_, fun _ => ⟨?_, fun hh => ?_⟩⟩
      · have hh := hh.resolve_left (fun h => h rfl)
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
        exact mul_neg_of_pos_of_neg he (div_neg_of_neg_of_pos
          (neg_neg_of_pos (mul_pos Real.two_pi_pos (mul_pos hK (cpos hh)))) (Real.cosh_pos _))
      · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos he.le (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (mul_nonneg Real.two_pi_pos.le (mul_nonneg hK.le c0)))
          (Real.cosh_pos _).le)
      · simp only [Prod.smul_snd, smul_eq_mul]
        exact mul_pos he (div_pos (mul_pos hw (mul_pos hK (spos hh))) (by positivity))
    · obtain ⟨v, hv, α, hα, β, hβ, hv2, hv3⟩ := hasDerivAt_hopfSpace_equator
        isSupportedFamily_turnedMotion turnedMotion_one_centre (show 17 / 16 ≤ 1 - t by linarith)
      obtain ⟨K, hK, hI⟩ := fderiv_turnedMotion_centre_I 1
      simp only [hI, smoothStep_of_ge (a := (1 / 2 : ℝ)) (b := 1) (by norm_num) le_rfl, one_mul,
        Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, mul_one, neg_zero] at hv2 hv3
      exact ⟨v, hv, fun hh => absurd (hh.resolve_left fun h => h rfl) (by linarith),
        fun _ => ⟨hv2.le, fun _ => by rw [hv3]; exact mul_pos hβ hK⟩⟩
  · have hne : k ≠ 0 := fun e => by subst e; simp at hk
    rcases le_or_gt (1 - t) (9 / 8) with h' | h'
    · obtain ⟨c, hc, hv⟩ := hasDerivAt_hopfSpace_ray isSupportedFamily_turnedMotion hk
        (show 0 < 1 - t by linarith) h'
      exact ⟨_, hv, fun _ => neg_neg_of_pos hc, fun e => absurd e hne⟩
    · obtain ⟨v, hv, hv2⟩ := hasDerivAt_hopfSpace_axis isSupportedFamily_turnedMotion hk
        (show 17 / 16 ≤ 1 - t by linarith)
      exact ⟨v, hv, fun _ => hv2, fun e => absurd e hne⟩

/-- Across the exchanged plane the third coordinate in space follows the second of the cylinder,
and on the first axis the first follows the third. -/
theorem exists_hasDerivAt_pictureCoords_swap {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {x a e : ℝ}
    (hq : HasDerivAt q v x) (h : q x = (a, 0, e)) (hS : 0 < axisSquare (a, e)) :
    ∃ D > (0 : ℝ), ∃ w,
      HasDerivAt (fun s => pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (q s)))) w x ∧
        w.2.2 = v.2.1 / D ∧ (e = 0 → w.1 = 2 * π / bandWidth * v.2.2 / D) := by
  obtain ⟨ha, hb, he⟩ := TangleB.hasDerivAt_coords hq
  have hD : 0 < √(1 + a ^ 2) - Real.cos (axisAngle e) := by
    refine (sub_nonneg.2 ((Real.cos_le_one _).trans
      (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a])))).lt_of_ne' fun h0 => ?_
    have h1 : √(1 + a ^ 2) = 1 := le_antisymm (by linarith [Real.cos_le_one (axisAngle e)])
      (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a]))
    have ha0 : a = 0 := by
      rw [Real.sqrt_eq_one] at h1
      exact sq_eq_zero_iff.1 (by linarith)
    rw [ha0, axisSquare_zero_fst] at hS
    linarith
  have hθ := hasDerivAt_axisAngle he
  have hS' := (((ha.fun_pow 2).const_add 1).fun_add (hb.fun_pow 2)).sqrt
    (by simp only [h]; positivity) |>.fun_sub hθ.cos
  have hS0 : √(1 + (q x).1 ^ 2 + (q x).2.1 ^ 2) - Real.cos (axisAngle (q x).2.2) ≠ 0 := by
    simpa [h] using hD.ne'
  refine ⟨_, hD, _, ((hθ.sin.fun_div hS' hS0).prodMk (((ha.fun_div hS' hS0).sub_const 1).prodMk
    (hb.fun_div hS' hS0))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), ?_,
    fun h0 => ?_⟩
  · have hp : 0 < √(1 + (q s).1 ^ 2 + (q s).2.1 ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp only [pictureCoords_eq, Manifold.coe_sphereEquiv, swapTori_apply, coe_solidPoint,
      PiLp.smul_apply, smul_eq_mul, solidDir, solidScale, Prod.mk.injEq]
    simp [axisAngle, solidAngle]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · simp only [h]
    norm_num
    field_simp
  · subst h0
    simp only [h, axisAngle_zero, Real.sin_zero, Real.cos_zero]
    norm_num
    rw [axisAngle_zero, Real.cos_zero] at hD
    field_simp

/-- The straight ribbon is turned with the step of the top. -/
theorem pictureAngle_front {h : ℝ} (hh : crossingHeight + 1 / 10 ≤ h) :
    pictureAngle h 1 = π / 2 * topStep h := by
  rw [pictureAngle, crossingStep, smoothStep_of_ge (by linarith) hh,
    crossingSwitch_of_ge (by linarith [invSqrtTwo_mem.1]), frontSwitch,
    smoothStep_of_ge (a := (9 / 10 : ℝ)) (by norm_num) (by norm_num)]
  ring

/-- Above the crossings the height is. -/
theorem half_le_pictureHeight_coleg (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hL : t < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k t)) :
    1 / 2 ≤ pictureHeight (pictureCoords (hopfColeg k t)) := by
  rcases le_or_gt (-(1 / 8)) t with h | h
  · have hs := (slabColeg_height_small k ⟨h, ht.2⟩).1
    rw [slabColeg, slabCoord_height] at hs
    have := pow_le_pow_left₀ (by linarith [ht.2] : 0 ≤ (1 - t) / 8)
      (show (1 - t) / 8 ≤ 9 / 64 by linarith) 2
    linarith
  have hl := hL h
  rcases le_total (logRadius (pictureCoords (hopfColeg k t))) 1 with h' | h'
  · rw [pictureHeight_middle ⟨le_trans (by norm_num) hl, h'⟩]
    exact hl
  · have hne : pictureCoords (hopfColeg k t) ≠ 0 := fun e => by
      rw [e, logRadius, show sqRadius (0 : ℝ × ℝ × ℝ) = 0 by simp [sqRadius]] at h'
      norm_num at h'
    linarith [one_le_pictureHeight_of_logRadius_ge hne h']

/-- **The framings of the legs of the second ball point to the front.** -/
theorem slabColegFraming_fst_pos (k : Fin 3) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) (1 / 3))
    (hL : t < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k t)) :
    0 < (slabColegFraming k t).1 := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨a, e, he, hS, hd, hcase, -⟩ := exists_coleg_point k ht' hL
  obtain ⟨v, hv, hv2, hv0⟩ := exists_hasDerivAt_hopfSpace_coleg k ht'.2
  set y := (colegPath k t).2.1
  have hp : colegPath k t = (1 / 2, y, t) := rfl
  obtain ⟨D, hD, w, hw, hw3, hw1⟩ := exists_hasDerivAt_pictureCoords_swap hv
    (show hopfSpace turnedMotion (1 / 2, y, 1 - t) = (a, 0, e) from he) hS
  set c := fun x => pictureCoords (Manifold.sphereEquiv swapTori
    (solidPoint (hopfSpace turnedMotion (x, y, 1 - t)))) with hcd
  have hcc : c (1 / 2) = pictureCoords (hopfColeg k t) := rfl
  have hc : c (1 / 2) = (2 / axisSquare (a, e) * axisZ (a, e),
      2 / axisSquare (a, e) * axisY (a, e), 0) := by
    rw [hcc, hopfColeg_eq_swap he, pictureCoords_swap_axis hS]
  have hk := div_pos two_pos hS
  have hne : c (1 / 2) ≠ 0 := by
    rw [hc, show ((2 / axisSquare (a, e) * axisZ (a, e), 2 / axisSquare (a, e) * axisY (a, e), 0) :
      ℝ × ℝ × ℝ) = (2 / axisSquare (a, e)) • (axisZ (a, e), axisY (a, e), 0) by simp]
    exact smul_ne_zero hk.ne' (axisPlane_ne_zero hS).2
  have hscale : 2 / axisSquare (a, e) * axisY (a, e) + 2 / axisSquare (a, e) * axisZ (a, e) ≤
      9 / 10 * (√2 * √((2 / axisSquare (a, e) * axisY (a, e)) ^ 2 +
        (2 / axisSquare (a, e) * axisZ (a, e)) ^ 2)) := by
    rw [mul_pow, mul_pow, ← mul_add, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
    calc 2 / axisSquare (a, e) * (axisY (a, e) + axisZ (a, e))
        ≤ 2 / axisSquare (a, e) *
          (9 / 10 * (√2 * √(axisY (a, e) ^ 2 + axisZ (a, e) ^ 2))) :=
          mul_le_mul_of_nonneg_left hd hk.le
      _ = _ := by ring
  have hF : HasDerivAt (fun x => (slabCoord ∘ hopfCochart turnedMotion) (x, y, t))
      (slabColegFraming k t) (1 / 2) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ)
      (differentiableAt_slabCoord_hopfCochart k t ⟨by linarith [ht.1], ht.2⟩).hasFDerivAt
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const (1 / 2 : ℝ) (y, t))) hp
  rcases hcase with ⟨hcond, hang⟩ | ⟨rfl, ht3, rfl, ha⟩
  · obtain ⟨K, hK, hk'⟩ := exists_hasDerivAt_slab_first hw hne
      (φ := π / 2) (by rw [hcc]; exact hang.self_of_nhds)
      (by rw [hc]; exact axisPlane_turn (a, e)) (Or.inr (by rw [hcc]; exact hang)) hscale
    rw [(TangleB.hasDerivAt_coords hF).1.unique hk']
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, hw3]
    refine mul_pos hK (neg_pos.2 (div_neg_of_neg_of_pos (hv2 ?_) hD))
    exact hcond.imp id fun h => by linarith
  · obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos ha
    set φ := pictureAngle (pictureHeight (c (1 / 2))) (pictureLatitude (c (1 / 2))) with hφd
    have hlat : pictureLatitude (c (1 / 2)) = 1 := by
      rw [hcc, hopfColeg_eq_swap he, pictureLatitude_swap_axis hS]
      exact (equator_window ha).2.2
    have hH := half_le_pictureHeight_coleg 0 ht' hL
    have hφ : φ = π / 2 * topStep (pictureHeight (c (1 / 2))) := by
      rw [hφd, hlat]
      exact pictureAngle_front (by rw [hcc]; linarith [crossingHeight_bounds.2])
    obtain ⟨K, hK, hk'⟩ := exists_hasDerivAt_slab_first hw hne (φ := φ) rfl
      (Y := 2 / axisSquare (a, 0) * axisY (a, 0)) (Z := 0)
      (by rw [hc, hZ]; simp [turnAboutSecond])
      (Or.inl (by rw [hc, hZ]; simp))
      (by rw [hZ, mul_zero] at hscale; exact hscale)
    rw [(TangleB.hasDerivAt_coords hF).1.unique hk', hw3, hw1 rfl]
    obtain ⟨hv2le, hv3⟩ := hv0 rfl
    have hv3' := hv3 (by linarith)
    have hb : 0 < 2 * π / bandWidth * v.2.2 / D :=
      div_pos (mul_pos (div_pos Real.two_pi_pos bandWidth_pos) hv3') hD
    refine mul_pos hK ?_
    rcases le_or_gt t (-(1 / 16)) with h16 | h16
    · have htop : topStep (pictureHeight (c (1 / 2))) = 0 := by
        have hle := slabColeg_height_le (0 : Fin 3) ⟨ht.1, h16⟩ hL
        rw [slabColeg, slabCoord_height, ← hcc] at hle
        exact smoothStep_of_le (by norm_num) (by linarith)
      rw [hφ, htop, mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero]
      exact hb
    · have hv2' : v.2.1 / D < 0 := div_neg_of_neg_of_pos (hv2 (Or.inr (by linarith))) hD
      have h0 : 0 ≤ topStep (pictureHeight (c (1 / 2))) := smoothStep_nonneg _ _ _
      have h1 : topStep (pictureHeight (c (1 / 2))) ≤ 1 := smoothStep_le_one _ _ _
      have hr : φ ∈ Icc 0 (π / 2) := by
        rw [hφ]
        exact ⟨by positivity, mul_le_of_le_one_right (by positivity) h1⟩
      have hcos := Real.cos_nonneg_of_mem_Icc
        (x := φ) ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, Real.pi_pos])
      rcases hsin.eq_or_lt with e0 | e0
      · have hc1 : Real.cos φ ≠ 0 := fun e1 => by
          have := Real.sin_sq_add_cos_sq φ
          rw [← e0, e1] at this
          norm_num at this
        nlinarith [mul_pos (hcos.lt_of_ne' hc1) hb]
      · nlinarith [mul_pos e0 (neg_pos.2 hv2'), mul_nonneg hcos hb.le]

/-- At a height between `1 / 2` and `3 / 4` a leg of the second ball is in the middle. -/
theorem coleg_middle_of_height_le (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hL : t < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k t))
    (h : (slabColeg k t).2.2 ≤ 3 / 4) :
    t < -(1 / 8) ∧ sphereLog (hopfColeg k t) ∈ Ico (1 / 2 : ℝ) 1 := by
  have h8 : t < -(1 / 8) := by
    by_contra hn
    rw [not_lt] at hn
    rw [(slabColeg_height_small k ⟨hn, ht.2⟩).1] at h
    have := pow_le_pow_left₀ (by linarith [ht.2] : 0 ≤ (1 - t) / 8)
      (show (1 - t) / 8 ≤ 9 / 64 by linarith) 2
    linarith
  refine ⟨h8, hL h8, ?_⟩
  by_contra hn
  rw [not_lt] at hn
  rw [slabColeg, slabCoord_height] at h
  have hne : pictureCoords (hopfColeg k t) ≠ 0 := fun e => by
    rw [sphereLog, e, logRadius, show sqRadius (0 : ℝ × ℝ × ℝ) = 0 by simp [sqRadius]] at hn
    norm_num at hn
  linarith [one_le_pictureHeight_of_logRadius_ge hne hn]

/-- **At the cuts the legs of the second ball are framed to the front.** -/
theorem eventually_hasFrontFraming_coleg (k : Fin 3) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) (1 / 3))
    (hL : t < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k t))
    (h : (slabColeg k t).2.2 ≤ 3 / 4) :
    ∀ᶠ s in 𝓝 t, HasFrontFraming (slabColeg k) (slabColegFraming k) s := by
  obtain ⟨h8, hl⟩ := coleg_middle_of_height_le k ⟨ht.1, by linarith [ht.2]⟩ hL h
  obtain ⟨l, -, hlog⟩ := exists_hasDerivAt_log_coleg k (t := t) ⟨ht.1, by linarith⟩
  filter_upwards [Ioo_mem_nhds ht.1 h8, hlog.continuousAt.eventually_mem (Ioo_mem_nhds
    (show crossingHeight + 1 / 10 < sphereLog (hopfColeg k t) by
      linarith [hl.1, crossingHeight_bounds.2]) hl.2)] with s hs hs'
  have hF : HasDerivAt (fun x => slabCoord (hopfCochart turnedMotion (x, holePlace k, s)))
      (slabColegFraming k s) (1 / 2) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ) (l := slabCoord ∘ hopfCochart turnedMotion)
      (differentiableAt_slabCoord_hopfCochart k s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasFDerivAt
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const (1 / 2 : ℝ) (holePlace k, s)))
      (colegPath_of_le k (by linarith [hs.2]))
  have hcr := crossingHeight_bounds.1
  rcases fin_three_cases k with rfl | hk
  on_goal 1 => simp only [Fin.val_zero] at hs' hF ⊢
  · obtain ⟨V, N, c, hV, -, hN1, hN2, hN3, hN⟩ := exists_frame_hopfColeg_zero_middle
      (t := s) ⟨hs.1.le, by linarith [hs.2]⟩ ⟨by linarith [hs'.1], hs'.2.le⟩
    refine ⟨N.1, hN1, c, ?_⟩
    rw [show deriv (slabColeg 0) s = V from hV.deriv, hF.unique hN]
    exact congrArg (· + c • V) (Prod.ext (by simp) (Prod.ext (by simp [hN2]) (by simp [hN3])))
  · obtain ⟨V, N, c, hV, -, hN1, hN3, hN2, hN⟩ := exists_frame_hopfColeg_middle hk
      (t := s) ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [hs'.1], hs'.2.le⟩
    refine ⟨N.1, hN1, c, ?_⟩
    rw [show deriv (slabColeg k) s = V from hV.deriv, hF.unique hN]
    exact congrArg (· + c • V)
      (Prod.ext (by simp) (Prod.ext (by simp [hN2 (Or.inr hs'.1.le)]) (by simp [hN3])))

/-- **The legs of the second ball and its coupon are the data of an upper half.** -/
theorem exists_isHalfData_colegs : ∃ a : Fin 3 → ℝ, ∃ x : Fin 3 → ℝ,
    IsHalfData false a (fun _ => 1 / 3) (fun k => slabColeg k) (fun k => slabColegFraming k)
      lastPlaque x ∧ ∀ k, a k ∈ Ioo (-(5 / 6) : ℝ) (-(1 / 8)) := by
  choose c a hc hca ha hface hlog using exists_coleg_crossing
  have hin : ∀ k : Fin 3, ∀ s ∈ Icc (a k) (1 / 3 : ℝ), s ∈ Ioo (-1 : ℝ) 1 ∧
      (s < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k s)) := fun k s hs =>
    ⟨⟨by linarith [hs.1, hca k, hc k], by linarith [hs.2]⟩,
      fun h => hlog k s ⟨by linarith [hs.1, hca k], h⟩⟩
  have hrise : ∀ k : Fin 3, ∀ s ∈ Icc (a k) (1 / 3 : ℝ),
      ∃ d > 0, HasDerivAt (fun r => (slabColeg k r).2.2) d s := fun k s hs =>
    exists_hasDerivAt_height_coleg k (hin k s hs).1 (hin k s hs).2
  have hm : ∀ k : Fin 3, StrictMonoOn (fun r => (slabColeg k r).2.2) (Icc (a k) (1 / 3)) := fun k =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hrise k s hs).choose_spec.2.continuousAt.continuousWithinAt) fun s hs => by
        rw [(hrise k s (interior_subset hs)).choose_spec.2.deriv]
        exact (hrise k s (interior_subset hs)).choose_spec.1
  have hpt : ∀ k : Fin 3, ∀ s ∈ Icc (a k) (1 / 3 : ℝ), (slabColeg k s).1 = 1 / 2 ∧
      (slabColeg k s).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (s < -(1 / 8) →
        (k = 0 → (slabColeg k s).2.1 < 1 / 4) ∧
        (k = 1 → (slabColeg k s).2.1 ∈ Ioo (1 / 4 : ℝ) (1 / 2)) ∧
        (k = 2 → 3 / 4 < (slabColeg k s).2.1)) := by
    intro k s hs
    obtain ⟨u, e, he, hS, hd, hcase, hwin⟩ := exists_coleg_point k (hin k s hs).1 (hin k s hs).2
    obtain ⟨h1, h2⟩ := slabColeg_eq k he hS (hcase.imp And.right fun h => h.2.2.1)
    rw [h2]
    exact ⟨h1, half_add_slabShrink_mem (abs_pageSlope_le (by rwa [← axisSquare]) hd), hwin⟩
  have hlow : ∀ k : Fin 3, ∀ s ∈ Icc (a k) (1 / 3 : ℝ), s < -(1 / 8) →
      (slabColeg k s).2.2 < 1 - (9 / 64) ^ 2 / 32 := fun k s hs h => by
    have h8 := (slabColeg_height_small k
      (t := -(1 / 8)) ⟨le_rfl, by norm_num⟩).1
    rw [show (1 - -(1 / 8 : ℝ)) / 8 = 9 / 64 by norm_num] at h8
    exact (hm k hs ⟨by linarith [hs.1], by norm_num⟩ h).trans_eq h8
  refine ⟨a, fun k => holePlace k, ?_, fun k => ⟨by linarith [hc k, hca k], ha k⟩⟩
  exact
  { interval := fun k => by linarith [ha k]
    smooth_ribbon := fun k => by
      obtain ⟨U, hU, hsub, h1, h2⟩ := exists_isOpen_contDiffOn_slabColeg k.2
      exact ⟨U, hU, fun s hs => hsub ⟨by linarith [hs.1, hca k, hc k], hs.2⟩, h1, h2⟩
    smooth_square := fun q hq => contDiffAt_lastPlaque hq
    centred := fun k s hs => (hpt k s hs).1
    rises := fun k s hs => by
      obtain ⟨d, hd, h⟩ := hrise k s hs
      have hdiff : DifferentiableAt ℝ (slabColeg k) s := by
        obtain ⟨U, hU, hsub, h1, -⟩ := exists_isOpen_contDiffOn_slabColeg k.2
        exact (h1.contDiffAt (hU.mem_nhds (hsub ⟨by linarith [hs.1, hca k, hc k], hs.2⟩))
          ).differentiableAt (by simp)
      rw [(TangleB.hasDerivAt_coords hdiff.hasDerivAt).2.2.unique h]
      exact hd
    framed := fun k s hs =>
      slabColegFraming_fst_pos k ⟨(hin k s hs).1.1, hs.2⟩ (hin k s hs).2
    place := fun k s hs => (hpt k s hs).2.1
    order := fun i j hij s hs t ht he => by
      by_cases hb : -(1 / 8) ≤ s ∧ -(1 / 8) ≤ t
      · have he' := he
        rw [(slabColeg_height_small i ⟨hb.1, (hin i s hs).1.2⟩).1,
          (slabColeg_height_small j ⟨hb.2, (hin j t ht).1.2⟩).1] at he'
        obtain rfl : s = t := by
          nlinarith [(hin i s hs).1.2, (hin j t ht).1.2]
        obtain ⟨u, e, hc', hmono⟩ := exists_coleg_cone (t := s) ⟨hb.1, (hin i s hs).1.2⟩
        have key : ∀ k : Fin 3, s ∈ Icc (a k) (1 / 3) → (slabColeg k s).2.1 =
            1 / 2 + slabShrink (pageSlope (axisY (u k, e k)) (axisZ (u k, e k))) := fun k hk => by
          obtain ⟨u', e', he', hS, -, hcase, -⟩ :=
            exists_coleg_point k (hin k s hk).1 (hin k s hk).2
          obtain ⟨rfl, rfl⟩ : u' = u k ∧ e' = e k := by
            have := he'.symm.trans (hc' k).1
            simpa [Prod.ext_iff] using this
          exact (slabColeg_eq k he' hS (hcase.imp And.right fun h => h.2.2.1)).2
        show (slabColeg i s).2.1 < (slabColeg j s).2.1
        rw [key i hs, key j ht]
        linarith [strictMono_slabShrink (hmono hij)]
      · have hs8 : s < -(1 / 8) := by
          by_contra hn
          rw [not_lt] at hn
          have := hlow j t ht (lt_of_not_ge fun h => hb ⟨hn, h⟩)
          rw [← he, (slabColeg_height_small i ⟨hn, (hin i s hs).1.2⟩).1] at this
          have := pow_le_pow_left₀ (by linarith [(hin i s hs).1.2] : 0 ≤ (1 - s) / 8)
            (show (1 - s) / 8 ≤ 9 / 64 by linarith) 2
          linarith
        have ht8 : t < -(1 / 8) := by
          by_contra hn
          rw [not_lt] at hn
          have := hlow i s hs hs8
          rw [he, (slabColeg_height_small j ⟨hn, (hin j t ht).1.2⟩).1] at this
          have := pow_le_pow_left₀ (by linarith [(hin j t ht).1.2] : 0 ≤ (1 - t) / 8)
            (show (1 - t) / 8 ≤ 9 / 64 by linarith) 2
          linarith
        obtain ⟨w0, w1, -⟩ := (hpt i s hs).2.2 hs8
        obtain ⟨-, u1, u2⟩ := (hpt j t ht).2.2 ht8
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
            i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by
          clear! s t hin hrise hm hpt hlow
          revert hij
          fin_cases i <;> fin_cases j <;> simp
        · linarith [w0 rfl, (u1 rfl).1]
        · linarith [w0 rfl, u2 rfl]
        · linarith [(w1 rfl).2, u2 rfl]
    left := fun s hs h => by
      have h8 := (coleg_middle_of_height_le 1 (hin 1 s hs).1 (hin 1 s hs).2
        (h.2.trans_eq (by simp [highCut]))).1
      exact (((hpt 1 s hs).2.2 h8).2.1 rfl).2
    right := fun s hs h => by
      have h8 := (coleg_middle_of_height_le 2 (hin 2 s hs).1 (hin 2 s hs).2
        (h.2.trans_eq (by simp [highCut]))).1
      exact ((hpt 2 s hs).2.2 h8).2.2 rfl
    square_centred := fun q hq => (lastPlaque_square hq).1
    square_level := fun q hq => (lastPlaque_square hq).2.1
    square_rises := fun q hq => (lastPlaque_square hq).2.2.1
    square_across := fun q hq => (lastPlaque_square hq).2.2.2.1
    square_place := fun q hq => (lastPlaque_square hq).2.2.2.2.1
    square_outside := fun q hq => (lastPlaque_square hq).2.2.2.2.2
    strictMono := strictMono_holePlace
    mem := holePlace_mem
    attached := fun k => (slabLeg_attached k).2
    face := fun k => by simpa [arcParam, lowCut] using hface k
    front := fun k s hs h => by
      refine (eventually_hasFrontFraming_coleg k ⟨(hin k s hs).1.1, hs.2⟩ (hin k s hs).2 ?_
        ).filter_mono nhdsWithin_le_nhds
      simp only [lowCut, highCut, Bool.false_eq_true, if_false] at h
      rcases h with h | h <;> rw [h]
      norm_num }

end BordismPresentation.ModularFunctor

end
