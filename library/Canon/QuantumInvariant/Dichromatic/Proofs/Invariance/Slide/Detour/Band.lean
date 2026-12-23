import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Profile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A band round the lower side of a circle

The segments from the point `(9w/2, -3)` of the line `y = -3` to the point of the circle of radius
two at the angle `7w/4` from the bottom, for `|w| ≤ 1`, form a band that covers the lower side of
the circle beyond both of its vertical tangents.  It meets the line and the circle in its ends
alone, and it covers what lies between them below a slanted segment.

## Main definitions

* `HandleCalculus.Detour.bandMap`: the band.

## Main results

* `HandleCalculus.Detour.injOn_bandMap`: it is embedded.
* `HandleCalculus.Detour.exists_band_margin`: so is a slightly larger band, with the same ends.
* `HandleCalculus.Detour.exists_bandMap_eq`: what it covers.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.Detour

/-- The point at `p.1` of the segment from `(9w/2, -3)` to the point of the circle of radius two
at the angle `7w/4` from the bottom, `w = p.2`. -/
def bandMap (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.1) * (9 / 2 * p.2) + p.1 * (2 * sin (7 / 4 * p.2)),
    -3 * (1 - p.1) - p.1 * (2 * cos (7 / 4 * p.2)))

/-- The angle between the segment and the circle, up to a positive factor. -/
def bandGap (w : ℝ) : ℝ := 9 / 2 * w * sin (7 / 4 * w) + 3 * cos (7 / 4 * w) - 2

/-- The Jacobian of the band. -/
def bandJac (p : ℝ × ℝ) : ℝ :=
  9 / 2 * (1 - p.1) * (3 - 2 * cos (7 / 4 * p.2)) + 7 / 2 * p.1 * bandGap p.2

/-- The factor by which the band leaves the circle. -/
def bandExit (p : ℝ × ℝ) : ℝ :=
  4 * bandGap p.2 + (1 - p.1) *
    ((9 / 2 * p.2 - 2 * sin (7 / 4 * p.2)) ^ 2 + (2 * cos (7 / 4 * p.2) - 3) ^ 2)

/-- The unit square of the band. -/
def bandRect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

/-- The band is smooth. -/
theorem contDiff_bandMap : ContDiff ℝ ∞ bandMap := by
  unfold bandMap
  fun_prop

/-- The band is odd in its second parameter. -/
theorem bandMap_neg (u w : ℝ) : bandMap (u, -w) = (-(bandMap (u, w)).1, (bandMap (u, w)).2) := by
  simp [bandMap, mul_neg, sin_neg, cos_neg]
  ring

/-- The distance of the segment from the line `y = -3`. -/
theorem bandMap_snd_add_three (p : ℝ × ℝ) :
    (bandMap p).2 + 3 = p.1 * (3 - 2 * cos (7 / 4 * p.2)) := by
  simp only [bandMap]
  ring

/-- The factor of the height is positive. -/
theorem three_sub_cos_pos (w : ℝ) : 0 < 3 - 2 * cos (7 / 4 * w) := by
  linarith [cos_le_one (7 / 4 * w)]

/-- The squared distance of the band from the centre. -/
theorem bandMap_normSq (p : ℝ × ℝ) :
    (bandMap p).1 ^ 2 + (bandMap p).2 ^ 2 = 4 + (1 - p.1) * bandExit p := by
  simp only [bandMap, bandExit, bandGap]
  linear_combination (4 * (2 * p.1 - 1)) * sin_sq_add_cos_sq (7 / 4 * p.2)

/-- The gap is positive. -/
theorem bandGap_pos {w : ℝ} (hw : |w| ≤ 1) : 0 < bandGap w := by
  have hev : bandGap w = bandGap |w| := by
    rcases abs_choice w with h | h <;> rw [h]
    simp [bandGap, mul_neg, sin_neg, cos_neg]
  rw [hev, bandGap]
  have h0 : (0 : ℝ) ≤ 7 / 4 * |w| := by positivity
  have hs := sin_ge_sub_cube h0
  have hc := one_sub_sq_div_two_le_cos (x := 7 / 4 * |w|)
  have hmul := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 9 / 2 * |w| by positivity)
  have hz : |w| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg w) hw
  nlinarith [sq_nonneg |w|, mul_nonneg (sq_nonneg |w|) (sub_nonneg.2 hz)]

/-- The Jacobian is positive on the square. -/
theorem bandJac_pos {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 < bandJac p := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hp
  have g := bandGap_pos (abs_le.2 h2)
  have f := three_sub_cos_pos p.2
  rcases h0.eq_or_lt with h0 | h0
  · rw [bandJac, ← h0]
    linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) f.le)
      (mul_pos (mul_pos (by norm_num) h0) g)

/-- The exit factor is positive on the square. -/
theorem bandExit_pos {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 < bandExit p := by
  obtain ⟨⟨-, h1⟩, h2⟩ := hp
  exact add_pos_of_pos_of_nonneg (by linarith [bandGap_pos (abs_le.2 h2)])
    (mul_nonneg (by linarith) (by positivity))

/-- A non-zero Jacobian makes the differential injective. -/
theorem injective_fderiv_bandMap {p : ℝ × ℝ} (hp : bandJac p ≠ 0) :
    Function.Injective (fderiv ℝ bandMap p) := by
  set s := sin (7 / 4 * p.2)
  set c := cos (7 / 4 * p.2)
  have hd := (contDiff_bandMap.differentiable (by simp) p).hasFDerivAt
  have hu : fderiv ℝ bandMap p (1, 0) = (2 * s - 9 / 2 * p.2, 3 - 2 * c) := by
    have h1 : HasDerivAt (fun u => (u, p.2)) ((1, 0) : ℝ × ℝ) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h2 := hd.comp_hasDerivAt_of_eq p.1 h1 rfl
    have h3 : HasDerivAt (fun u : ℝ =>
        ((1 - u) * (9 / 2 * p.2) + u * (2 * s), -3 * (1 - u) - u * (2 * c)))
        (-1 * (9 / 2 * p.2) + 1 * (2 * s), -3 * -1 - 1 * (2 * c)) p.1 :=
      HasDerivAt.prodMk ((((hasDerivAt_id' p.1).const_sub 1).mul_const _).fun_add
        ((hasDerivAt_id' p.1).mul_const _))
        ((((hasDerivAt_id' p.1).const_sub 1).const_mul (-3)).fun_sub
          ((hasDerivAt_id' p.1).mul_const _))
    rw [h2.unique h3]
    ext <;> simp; ring
  have hw : fderiv ℝ bandMap p (0, 1) =
      (9 / 2 * (1 - p.1) + 7 / 2 * p.1 * c, 7 / 2 * p.1 * s) := by
    have h1 : HasDerivAt (fun w => (p.1, w)) ((0, 1) : ℝ × ℝ) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have h2 := hd.comp_hasDerivAt_of_eq p.2 h1 rfl
    have ha : HasDerivAt (fun w : ℝ => 7 / 4 * w) (7 / 4) p.2 := by
      simpa using (hasDerivAt_id' p.2).const_mul (7 / 4 : ℝ)
    have h3 : HasDerivAt (fun w => bandMap (p.1, w))
        ((1 - p.1) * (9 / 2 * 1) + p.1 * (2 * (c * (7 / 4))),
          -(p.1 * (2 * (-s * (7 / 4))))) p.2 :=
      HasDerivAt.prodMk ((((hasDerivAt_id' p.2).const_mul (9 / 2 : ℝ)).const_mul (1 - p.1)).fun_add
        (((ha.sin).const_mul (2 : ℝ)).const_mul p.1))
        ((((ha.cos).const_mul (2 : ℝ)).const_mul p.1).const_sub (-3 * (1 - p.1)))
    rw [h2.unique h3]
    ext <;> simp <;> ring
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) by ext <;> simp, map_add, map_smul, map_smul,
    hu, hw] at hv
  have e1 := congrArg Prod.fst hv
  have e2 := congrArg Prod.snd hv
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, Prod.snd_add, Prod.smul_snd,
    Prod.snd_zero] at e1 e2
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hj : bandJac p = (3 - 2 * c) * (9 / 2 * (1 - p.1) + 7 / 2 * p.1 * c) -
      (2 * s - 9 / 2 * p.2) * (7 / 2 * p.1 * s) := by
    simp only [bandJac, bandGap]
    linear_combination (7 * p.1) * hsc
  refine Prod.ext ?_ ?_
  · refine (mul_eq_zero.1 (?_ : v.1 * bandJac p = 0)).resolve_right hp
    rw [hj]
    linear_combination (9 / 2 * (1 - p.1) + 7 / 2 * p.1 * c) * e2 - 7 / 2 * p.1 * s * e1
  · refine (mul_eq_zero.1 (?_ : v.2 * bandJac p = 0)).resolve_right hp
    rw [hj]
    linear_combination (3 - 2 * c) * e1 - (2 * s - 9 / 2 * p.2) * e2

/-- The parameter of the segment through the height `Y` at `w`. -/
def bandLevel (Y w : ℝ) : ℝ := (Y + 3) / (3 - 2 * cos (7 / 4 * w))

/-- The height at the level. -/
theorem bandMap_bandLevel_snd (Y w : ℝ) : (bandMap (bandLevel Y w, w)).2 = Y := by
  have h := bandMap_snd_add_three (bandLevel Y w, w)
  simp only [bandLevel] at h ⊢
  rw [div_mul_cancel₀ _ (three_sub_cos_pos w).ne'] at h
  linarith

/-- The cosine in the band decreases with `w ≥ 0`. -/
theorem cos_band_le {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 1) :
    cos (7 / 4 * w) ≤ cos (7 / 4 * v) :=
  cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three]) (by linarith)

/-- At a fixed height the band runs strictly to the right. -/
theorem strictMonoOn_bandLevel {Y v : ℝ} (hY : -3 ≤ Y) (hv : 0 ≤ v) (hlv : bandLevel Y v ≤ 1) :
    StrictMonoOn (fun w => (bandMap (bandLevel Y w, w)).1) (Icc v 1) := by
  have hlevel : ∀ w, v ≤ w → w ≤ 1 → (bandLevel Y w, w) ∈ bandRect := fun w h1 h2 =>
    ⟨⟨div_nonneg (by linarith) (three_sub_cos_pos w).le,
      (div_le_div_of_nonneg_left (by linarith) (three_sub_cos_pos v)
        (by linarith [cos_band_le hv h1 h2])).trans hlv⟩, by linarith, h2⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc v 1) ?_ fun w hw => ?_
  · refine ContinuousOn.fst (contDiff_bandMap.continuous.comp_continuousOn
      (ContinuousOn.prodMk ?_ continuousOn_id))
    exact continuousOn_const.div (by fun_prop) fun w _ => (three_sub_cos_pos w).ne'
  rw [interior_Icc] at hw
  set s := sin (7 / 4 * w)
  set c := cos (7 / 4 * w)
  set u := bandLevel Y w with hu
  have hF : 3 - 2 * c ≠ 0 := (three_sub_cos_pos w).ne'
  have ha : HasDerivAt (fun w : ℝ => 7 / 4 * w) (7 / 4) w := by
    simpa using (hasDerivAt_id' w).const_mul (7 / 4 : ℝ)
  have hlev : HasDerivAt (bandLevel Y) (-(7 / 2 * s * u) / (3 - 2 * c)) w := by
    have := (hasDerivAt_const w (Y + 3)).fun_div
      (((ha.cos).const_mul (2 : ℝ)).const_sub 3) hF
    refine this.congr_deriv ?_
    simp only [hu, bandLevel, s, c]
    field_simp
    ring
  have hd : HasDerivAt (fun w => (bandMap (bandLevel Y w, w)).1)
      (bandJac (u, w) / (3 - 2 * c)) w := by
    have h := (((hlev.const_sub 1).fun_mul ((hasDerivAt_id' w).const_mul (9 / 2 : ℝ)))).fun_add
      (hlev.fun_mul ((ha.sin).const_mul (2 : ℝ)))
    refine h.congr_deriv ?_
    generalize hL : -(7 / 2 * s * u) / (3 - 2 * c) = L
    rw [div_eq_iff hF] at hL
    rw [eq_div_iff hF]
    simp only [bandJac, bandGap, ← hu, s, c] at hL ⊢
    linear_combination (9 / 2 * w - 2 * sin (7 / 4 * w)) * hL -
      (7 * u) * sin_sq_add_cos_sq (7 / 4 * w)
  rw [hd.deriv]
  exact div_pos (bandJac_pos (hlevel w hw.1.le hw.2.le)) (three_sub_cos_pos w)

/-- The band is to the right exactly for positive `w`. -/
theorem bandMap_fst_pos {p : ℝ × ℝ} (hp : p ∈ bandRect) (hw : 0 < p.2) : 0 < (bandMap p).1 := by
  obtain ⟨⟨h0, h1⟩, -, h2⟩ := hp
  have hs : 0 < sin (7 / 4 * p.2) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
  rcases h0.eq_or_lt with h0 | h0
  · simp [bandMap, ← h0]
    linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
      (mul_pos h0 (by linarith))

/-- The band is embedded. -/
theorem injOn_bandMap : InjOn bandMap bandRect := by
  have key : ∀ p q : ℝ × ℝ, p ∈ bandRect → q ∈ bandRect → 0 ≤ p.2 → p.2 ≤ q.2 →
      bandMap p = bandMap q → p = q := by
    intro p q hp hq h0 hle e
    have hlev : ∀ r : ℝ × ℝ, bandLevel (bandMap r).2 r.2 = r.1 := fun r => by
      rw [bandLevel, bandMap_snd_add_three, mul_div_cancel_right₀ _ (three_sub_cos_pos r.2).ne']
    have hY : -3 ≤ (bandMap p).2 := by
      linarith [bandMap_snd_add_three p, mul_nonneg hp.1.1 (three_sub_cos_pos p.2).le]
    have hm := strictMonoOn_bandLevel hY h0 (by rw [hlev]; exact hp.1.2)
    have h2 : p.2 = q.2 := hm.injOn ⟨le_rfl, hle.trans hq.2.2⟩ ⟨hle, hq.2.2⟩ (by
      show (bandMap (bandLevel (bandMap p).2 p.2, p.2)).1 =
        (bandMap (bandLevel (bandMap p).2 q.2, q.2)).1
      conv_rhs => rw [e, hlev, Prod.mk.eta]
      rw [hlev, Prod.mk.eta, e])
    refine Prod.ext ?_ h2
    rw [← hlev p, ← hlev q, e, h2]
  have hneg : ∀ {p : ℝ × ℝ}, p ∈ bandRect → (p.1, -p.2) ∈ bandRect := fun hp =>
    ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  intro p hp q hq e
  rcases le_total 0 p.2 with h | h <;> rcases le_total 0 q.2 with h' | h'
  · rcases le_total p.2 q.2 with hle | hle
    exacts [key p q hp hq h hle e, (key q p hq hp h' hle e.symm).symm]
  · rcases h.eq_or_lt with h | h
    · have := key (p.1, -p.2) (q.1, -q.2) (hneg hp) (hneg hq) (by simp [← h]) (by simp [← h, h'])
        (by rw [bandMap_neg, bandMap_neg, Prod.mk.eta, Prod.mk.eta, e])
      exact Prod.ext (Prod.ext_iff.1 this).1 (neg_inj.1 (Prod.ext_iff.1 this).2)
    · rcases h'.eq_or_lt with h' | h'
      · exact (key q p hq hp h'.symm.le (h'.le.trans h.le) e.symm).symm
      · have h1 := bandMap_fst_pos hp h
        have h2 := bandMap_fst_pos (hneg hq) (neg_pos.2 h')
        rw [bandMap_neg, Prod.mk.eta, ← e] at h2
        linarith
  · rcases h'.eq_or_lt with h' | h'
    · have := key (q.1, -q.2) (p.1, -p.2) (hneg hq) (hneg hp) (by simp [← h']) (by simp [← h', h])
        (by rw [bandMap_neg, bandMap_neg, Prod.mk.eta, Prod.mk.eta, e])
      exact Prod.ext (Prod.ext_iff.1 this).1.symm (by simpa using (Prod.ext_iff.1 this).2.symm)
    · rcases h.eq_or_lt with h | h
      · exact key p q hp hq h.symm.le (h.le.trans h'.le) e
      · have h1 := bandMap_fst_pos hq h'
        have h2 := bandMap_fst_pos (hneg hp) (neg_pos.2 h)
        rw [bandMap_neg, Prod.mk.eta, e] at h2
        linarith
  · have e' : bandMap (p.1, -p.2) = bandMap (q.1, -q.2) := by
      rw [bandMap_neg, bandMap_neg, Prod.mk.eta, Prod.mk.eta, e]
    have : (p.1, -p.2) = (q.1, -q.2) := by
      rcases le_total p.2 q.2 with hle | hle
      exacts [(key _ _ (hneg hq) (hneg hp) (by simpa using h') (by simpa using hle) e'.symm).symm,
        key _ _ (hneg hp) (hneg hq) (by simpa using h) (by simpa using hle) e']
    exact Prod.ext (Prod.ext_iff.1 this).1 (neg_inj.1 (Prod.ext_iff.1 this).2)

/-- The band stays in the plane region outside the unit circle within `|x|, |y| < 5`. -/
theorem bandMap_bounds {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    1 < (bandMap p).1 ^ 2 + (bandMap p).2 ^ 2 ∧ |(bandMap p).1| < 5 ∧ |(bandMap p).2| < 5 := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [bandMap_normSq]
    have := mul_nonneg (sub_nonneg.2 h1) (bandExit_pos ⟨⟨h0, h1⟩, h2, h3⟩).le
    linarith
  · have hs := abs_sin_le_one (7 / 4 * p.2)
    have a : |(1 - p.1) * (9 / 2 * p.2)| ≤ (1 - p.1) * (9 / 2) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.1)]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by linarith) <;> linarith
    have b : |p.1 * (2 * sin (7 / 4 * p.2))| ≤ p.1 * 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_two]
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    calc |(bandMap p).1| ≤ _ := abs_add_le _ _
      _ ≤ (1 - p.1) * (9 / 2) + p.1 * 2 := add_le_add a b
      _ < 5 := by linarith
  · have h := bandMap_snd_add_three p
    have h' := mul_le_mul h1 (show 3 - 2 * cos (7 / 4 * p.2) ≤ 5 by
      linarith [neg_one_le_cos (7 / 4 * p.2)]) (three_sub_cos_pos p.2).le zero_le_one
    have := mul_nonneg h0 (three_sub_cos_pos p.2).le
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A slightly larger band is embedded and meets the line and the circle where the band does. -/
theorem exists_band_margin : ∃ s : ℝ, 0 < s ∧ InjOn bandMap (Icc (-s) (1 + s) ×ˢ Icc (-1 - s) (1 + s)) ∧
    ∀ p ∈ Icc (-s) (1 + s) ×ˢ Icc (-1 - s) (1 + s),
      Function.Injective (fderiv ℝ bandMap p) ∧ 0 < bandExit p ∧
      1 < (bandMap p).1 ^ 2 + (bandMap p).2 ^ 2 ∧ |(bandMap p).1| < 5 ∧ |(bandMap p).2| < 5 := by
  have hc : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hloc : ∀ p ∈ bandRect, ∃ u ∈ 𝓝 p, InjOn bandMap u := fun p hp => by
    let L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := (fderiv ℝ bandMap p).toLinearMap
    have hi : Function.Injective L := injective_fderiv_bandMap (bandJac_pos hp).ne'
    let e := (LinearEquiv.ofBijective L
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt bandMap (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
      have := contDiff_bandMap.contDiffAt.hasStrictFDerivAt (x := p) (by simp)
      exact this
    exact ⟨_, (hd.toOpenPartialHomeomorph bandMap).open_source.mem_nhds
      hd.mem_toOpenPartialHomeomorph_source, (hd.toOpenPartialHomeomorph bandMap).injOn⟩
  obtain ⟨t, ht, hinj⟩ := injOn_bandMap.exists_mem_nhdsSet hc
    (fun p _ => contDiff_bandMap.continuous.continuousAt) hloc
  obtain ⟨O, hO, hRO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  let P : Set (ℝ × ℝ) := {p | bandJac p ≠ 0 ∧ 0 < bandExit p ∧
    1 < (bandMap p).1 ^ 2 + (bandMap p).2 ^ 2 ∧ |(bandMap p).1| < 5 ∧ |(bandMap p).2| < 5}
  have hP : IsOpen P := by
    have hb := contDiff_bandMap.continuous
    simp only [P, ofPred_and]
    refine ((isOpen_ne_fun ?_ continuous_const).inter ((isOpen_lt continuous_const ?_).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt (by fun_prop)
        continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)))))
    · unfold bandJac bandGap
      fun_prop
    · unfold bandExit bandGap
      fun_prop
  have hRP : bandRect ⊆ P := fun p hp =>
    ⟨(bandJac_pos hp).ne', bandExit_pos hp, bandMap_bounds hp⟩
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open (hO.inter hP) (subset_inter hRO hRP)
  refine ⟨δ / 2, by linarith, ?_⟩
  have hmem : Icc (-(δ / 2)) (1 + δ / 2) ×ˢ Icc (-1 - δ / 2) (1 + δ / 2) ⊆ O ∩ P := by
    rintro ⟨u, w⟩ ⟨⟨u0, u1⟩, w0, w1⟩
    refine hsub (Metric.mem_thickening_iff.2 ⟨(max 0 (min 1 u), max (-1) (min 1 w)),
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> rw [abs_lt] <;> constructor <;>
      simp only [max_def, min_def] <;> split_ifs <;> linarith
  exact ⟨hinj.mono (hmem.trans (inter_subset_left.trans hOt)), fun p hp =>
    ⟨injective_fderiv_bandMap (hmem hp).2.1, (hmem hp).2.2⟩⟩

/-- Points of the circle below the ends of the band are on its side. -/
theorem exists_bandMap_eq_circle {X Y : ℝ} (h : X ^ 2 + Y ^ 2 = 4)
    (hY : Y ≤ -2 * cos (7 / 4)) : ∃ w ∈ Icc (-1 : ℝ) 1, bandMap (1, w) = (X, Y) := by
  have hY2 : |Y| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg X]) zero_le_two
  obtain ⟨y0, y1⟩ := abs_le.1 hY2
  set a := arccos (-Y / 2)
  have hc : cos a = -Y / 2 := cos_arccos (by linarith) (by linarith)
  have ha : a ≤ 7 / 4 := by
    rw [← arccos_cos (show (0 : ℝ) ≤ 7 / 4 by norm_num) (by linarith [pi_gt_three])]
    exact antitone_arccos (by linarith)
  have hX : |X| = 2 * sin a := by
    rw [sin_arccos, ← Real.sqrt_sq_eq_abs]
    have e : X ^ 2 = 2 ^ 2 * (1 - (-Y / 2) ^ 2) := by linear_combination h
    rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  have h0 := arccos_nonneg (-Y / 2)
  rcases le_total 0 X with hx | hx
  · refine ⟨4 / 7 * a, ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonneg hx] at hX
    simp [bandMap, ← mul_assoc, hc, ← hX]
    ring
  · refine ⟨-(4 / 7 * a), ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonpos hx] at hX
    simp [bandMap, ← mul_assoc, hc, sin_neg, cos_neg, ← hX]
    ring

/-- Points outside the circle between the line and the ends are covered up to the last
segment. -/
theorem exists_bandMap_eq {X Y : ℝ} (hX : 0 ≤ X) (hY : -3 ≤ Y) (hY' : Y ≤ -2 * cos (7 / 4))
    (hout : 4 ≤ X ^ 2 + Y ^ 2) (hlast : X ≤ (bandMap (bandLevel Y 1, 1)).1) :
    ∃ p ∈ bandRect, 0 ≤ p.2 ∧ bandMap p = (X, Y) := by
  -- the first segment at the height
  obtain ⟨v, hv, hlv, hvX⟩ : ∃ v ∈ Icc (0 : ℝ) 1, bandLevel Y v ≤ 1 ∧
      (bandMap (bandLevel Y v, v)).1 ≤ X := by
    rcases le_or_gt (-2) Y with h2 | h2
    · set a := arccos (-Y / 2)
      have hY2 : Y ≤ 2 := hY'.trans (by linarith [neg_one_le_cos (7 / 4 : ℝ)])
      have hc : cos a = -Y / 2 := cos_arccos (by linarith) (by linarith)
      have ha : a ≤ 7 / 4 := by
        rw [← arccos_cos (show (0 : ℝ) ≤ 7 / 4 by norm_num) (by linarith [pi_gt_three])]
        exact antitone_arccos (by linarith)
      refine ⟨4 / 7 * a, ⟨by linarith [arccos_nonneg (-Y / 2)], by linarith⟩, ?_⟩
      have hl : bandLevel Y (4 / 7 * a) = 1 := by
        rw [bandLevel, ← mul_assoc]
        norm_num [hc]
        rw [div_eq_one_iff_eq] <;> linarith
      refine ⟨hl.le, ?_⟩
      rw [hl]
      have hs0 := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg (-Y / 2)) (arccos_le_pi _)
      simp [bandMap, ← mul_assoc]
      nlinarith [sin_sq_add_cos_sq a]
    · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_, ?_⟩
      · rw [bandLevel, div_le_one (three_sub_cos_pos 0)]
        simp
        linarith
      · simpa [bandMap] using hX
  have hcont : ContinuousOn (fun w => (bandMap (bandLevel Y w, w)).1) (Icc v 1) :=
    ContinuousOn.fst (contDiff_bandMap.continuous.comp_continuousOn (ContinuousOn.prodMk
      (continuousOn_const.div (by fun_prop) fun w _ => (three_sub_cos_pos w).ne') continuousOn_id))
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc hv.2 hcont ⟨hvX, hlast⟩
  refine ⟨(bandLevel Y w, w), ⟨⟨div_nonneg (by linarith) (three_sub_cos_pos w).le,
    (div_le_div_of_nonneg_left (by linarith) (three_sub_cos_pos v)
      (by linarith [cos_band_le hv.1 hw.1 hw.2])).trans hlv⟩, by linarith [hv.1, hw.1], hw.2⟩,
    hv.1.trans hw.1, Prod.ext e (bandMap_bandLevel_snd Y w)⟩

end HandleCalculus.Detour

end
