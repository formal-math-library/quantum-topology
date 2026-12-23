/-
The six curves of the middle of the picture of the S-move in the slab.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ExactZone
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegsRegular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleLegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Sheared
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabLegs

/-!
# The curves of the middle in the slab

The height in the slab is affine in the logarithm of the distance in the middle, and a curve is
there only from the height `17/16` of its slab on.  So near the levels `1/4` to `1/2` each of the
curves is a rising ribbon over the five places, framed to the front, and upright off the band of
the crossings.

## Main definitions

* `BordismPresentation.ModularFunctor.levelLog`: the logarithm of the distance at a level.
* `BordismPresentation.ModularFunctor.IsMiddleLane`: a rising ribbon over one of the five places.

## Main results

* `BordismPresentation.ModularFunctor.isMiddleLane_slabLeg`, `isMiddleLane_slabColeg`: the legs to
  the holes `1`, `2`.
* `BordismPresentation.ModularFunctor.slabLeg_crossing`, `slabColeg_crossing`: the crossings of
  the levels in the middle lie on them.
* `BordismPresentation.ModularFunctor.slabLeg_zero_middle`, `slabColeg_zero_middle`: the straight
  ribbon.
-/

open Set Filter RibbonGraphB
open DGGPR (sqRadius)
open scoped ContDiff Topology Manifold Real

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The logarithm of the distance at the level `t` of the slab. -/
def levelLog (t : ℝ) : ℝ :=
  8 / 5 * t - 1 / 4

theorem levelLog_slabPlace (h : ℝ) (q : ℝ × ℝ) : levelLog (slabPlace h q).2.2 = h := by
  simp only [levelLog, slabPlace]
  ring

section Height

/-- In the middle the logarithm of the distance is the height. -/
theorem logRadius_of_pictureHeight {w : ℝ × ℝ × ℝ} (h : pictureHeight w ∈ Ioc (0 : ℝ) 1) :
    logRadius w = pictureHeight w := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hne : w ≠ 0 := by
    rintro rfl
    have h0 : logRadius (0 : ℝ × ℝ × ℝ) = 0 := by simp [logRadius, sqRadius]
    rw [pictureHeight_middle (by rw [h0]; norm_num), h0] at h
    exact lt_irrefl _ h.1
  have hlo : 0 ≤ logRadius w := not_lt.1 fun hl =>
    lt_asymm (pictureHeight_mem_of_lt hne hl).2 h.1
  have hhi : logRadius w ≤ 2 * Real.log 2 := not_lt.1 fun hl => by
    have hF := (pictureHeight_mem_of_lt (flipSpace_ne_zero hne)
      (by rw [logRadius_flipSpace hne]; linarith)).2
    rw [pictureHeight_flipSpace hne (by linarith)] at h
    linarith [h.2]
  have e := pictureHeight_eq_heightBase (v := w) ⟨by linarith [log_marks.2.1], hhi⟩
  have hL1 : logRadius w ≤ 1 := not_lt.1 fun hgt => by
    have hb := strictMono_of_deriv_pos deriv_heightBase_pos hgt
    rw [heightBase_of_mem ⟨by norm_num, le_rfl⟩] at hb
    linarith [h.2]
  rw [e, heightBase_of_mem ⟨by linarith, hL1⟩]

/-- Between the lowest and the highest slab the level gives the logarithm of the distance. -/
theorem sphereLog_of_level {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : (slabCoord x).2.2 ∈ Ioc (5 / 32 : ℝ) (25 / 32)) :
    sphereLog x = levelLog (slabCoord x).2.2 := by
  rw [slabCoord_height] at h ⊢
  rw [sphereLog, logRadius_of_pictureHeight ⟨by linarith [h.1], by linarith [h.2]⟩, levelLog]
  ring

/-- Up to the height `17/16` the rays of the slab end within `17/128` of the centre. -/
theorem hopfSpace_small {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    {p : ℝ × ℝ × ℝ} (h0 : 0 < p.2.2) (h1 : p.2.2 ≤ 17 / 16) :
    hopfSpace Θ p ≠ 0 ∧ (hopfSpace Θ p).1 ^ 2 + (hopfSpace Θ p).2.1 ^ 2 +
        (hopfSpace Θ p).2.2 ^ 2 ≤ (9 / 64) ^ 2 ∧
      sqRadius (hopfSpace Θ p) = (p.2.2 / 8) ^ 2 := by
  have hd : sqRadius (slabDir Θ p) = 1 := slabDir_mem (Θ := Θ) p
  have e : sqRadius (hopfSpace Θ p) = (p.2.2 / 8) ^ 2 := by
    rw [hopfSpace_eq_ray hΘ (by linarith), DGGPR.Spanning.sqRadius_smul, hd, mul_one]
  refine ⟨ne_zero_of_sqRadius_pos (by rw [e]; positivity), ?_, e⟩
  calc _ = sqRadius (hopfSpace Θ p) := rfl
    _ = (p.2.2 / 8) ^ 2 := e
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- A leg of the first ball reaches the middle only above the height `17/16`. -/
theorem lt_of_slabLeg_level {k : ℕ} {t : ℝ} (h0 : 0 < t) (h : 1 / 5 ≤ (slabLeg k t).2.2) :
    17 / 16 < t := by
  by_contra hn
  push Not at hn
  obtain ⟨hp, hb, e⟩ :=
    hopfSpace_small isSupportedFamily_holeMotion (p := legPath k t) h0 hn
  rw [slabLeg, slabCoord_height, hopfLeg, hopfChart, pictureHeight_solidPoint hp hb, e] at h
  have : ((legPath k t).2.2 / 8) ^ 2 ≤ (17 / 128) ^ 2 :=
    pow_le_pow_left₀ (show (0 : ℝ) ≤ t / 8 by positivity) (show t / 8 ≤ 17 / 128 by linarith) 2
  linarith

/-- A leg of the second ball reaches the middle only below the height `-1/16`. -/
theorem lt_of_slabColeg_level {k : ℕ} {t : ℝ} (h0 : t < 1) (h : (slabColeg k t).2.2 ≤ 4 / 5) :
    t < -(1 / 16) := by
  by_contra hn
  push Not at hn
  obtain ⟨hp, hb, e⟩ := hopfSpace_small isSupportedFamily_turnedMotion
    (p := CGP.UnitBall.flipHeight (colegPath k t)) (show (0 : ℝ) < 1 - t by linarith)
    (show 1 - t ≤ 17 / 16 by linarith)
  rw [slabColeg, slabCoord_height, hopfColeg, hopfCochart, hopfChart,
    pictureHeight_swapTori_solidPoint hp hb, e] at h
  have : ((CGP.UnitBall.flipHeight (colegPath k t)).2.2 / 8) ^ 2 ≤ (17 / 128) ^ 2 :=
    pow_le_pow_left₀ (show (0 : ℝ) ≤ (1 - t) / 8 by linarith)
      (show (1 - t) / 8 ≤ 17 / 128 by linarith) 2
  linarith

end Height

section Framing

/-- The derivative of a map across the middle of the face. -/
theorem fderiv_across {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {y t : ℝ} {W : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (1 / 2, y, t))
    (hW : HasDerivAt (fun a => F (a, y, t)) W (1 / 2)) :
    fderiv ℝ F (1 / 2, y, t) (1, 0, 0) = W :=
  HasDerivAt.unique (f := fun a => F (a, y, t))
    (HasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) (l := F) hF.hasFDerivAt
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk ((hasDerivAt_const _ y).prodMk
        (hasDerivAt_const _ t)))) hW

theorem contDiffAt_across_path {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ ∞ F (P t)) (hP : ContDiff ℝ ∞ P) :
    ContDiffAt ℝ ∞ (F ∘ P) t ∧ ContDiffAt ℝ ∞ (fun s => fderiv ℝ F (P s) (1, 0, 0)) t :=
  ⟨hF.comp t hP.contDiffAt,
    (((hF.fderiv_right (m := ∞) (by simp)).comp t hP.contDiffAt).clm_apply contDiffAt_const)⟩

end Framing

/-- **A lane of the middle**: a rising ribbon on an open interval at the `i`th place over its
height, framed to the front and upright off the band of the crossings. -/
structure IsMiddleLane (i : Fin 5) (U : Set ℝ) (g ν : ℝ → ℝ × ℝ × ℝ) : Prop where
  isOpen : IsOpen U
  ordConnected : U.OrdConnected
  smooth : ∀ s ∈ U, ContDiffAt ℝ ∞ g s ∧ ContDiffAt ℝ ∞ ν s
  rises : ∀ s ∈ U, 0 < (deriv g s).2.2
  front : ∀ s ∈ U, 0 < (ν s).1 - (ν s).2.2 / (deriv g s).2.2 * (deriv g s).1
  place : ∀ s ∈ U, g s = slabPlace (levelLog (g s).2.2) (middlePlace i (levelLog (g s).2.2))
  upright : ∀ s ∈ U, levelLog (g s).2.2 ≤ crossingHeight - 1 / 10 ∨
    crossingHeight + 1 / 10 ≤ levelLog (g s).2.2 → HasFrontFraming g ν s

/-- The parameters of a curve at which the logarithm of the distance is in the middle. -/
def middlePart (J : Set ℝ) (L : ℝ → ℝ) : Set ℝ :=
  J ∩ L ⁻¹' Ioo (7 / 100) (63 / 100)

theorem isMiddleLane_of_frame {i : Fin 5} {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected)
    {L : ℝ → ℝ} {g ν : ℝ → ℝ × ℝ × ℝ} (hL : ∀ s ∈ J, ∃ l > 0, HasDerivAt L l s)
    (hplace : ∀ s ∈ middlePart J L, g s = slabPlace (L s) (middlePlace i (L s)))
    (hsmooth : ∀ s ∈ middlePart J L, ContDiffAt ℝ ∞ g s ∧ ContDiffAt ℝ ∞ ν s)
    (hframe : ∀ s ∈ middlePart J L, ∃ (V N : ℝ × ℝ × ℝ) (c : ℝ), HasDerivAt g V s ∧ 0 < V.2.2 ∧
      0 < N.1 ∧ N.2.2 = 0 ∧
      (L s ≤ crossingHeight - 1 / 10 ∨ crossingHeight + 1 / 10 ≤ L s → N.2.1 = 0) ∧
      ν s = N + c • V) :
    IsMiddleLane i (middlePart J L) g ν := by
  have hc : ContinuousOn L J := fun s hs => by
    obtain ⟨l, -, h⟩ := hL s hs
    exact h.continuousAt.continuousWithinAt
  have hm : StrictMonoOn L J := strictMonoOn_of_deriv_pos hJ'.convex hc fun s hs => by
    obtain ⟨l, hl, h⟩ := hL s (interior_subset hs)
    exact h.deriv.symm ▸ hl
  have hlev : ∀ s ∈ middlePart J L, levelLog (g s).2.2 = L s := fun s hs => by
    rw [hplace s hs, levelLog_slabPlace]
  refine ⟨hc.isOpen_inter_preimage hJ isOpen_Ioo, ⟨fun x hx y hy z hz => ?_⟩, hsmooth,
    fun s hs => ?_, fun s hs => ?_, fun s hs => by rw [hlev s hs]; exact hplace s hs,
    fun s hs hw => ?_⟩
  · have hzJ : z ∈ J := hJ'.out hx.1 hy.1 hz
    exact ⟨hzJ, hx.2.1.trans_le (hm.monotoneOn hx.1 hzJ hz.1),
      (hm.monotoneOn hzJ hy.1 hz.2).trans_lt hy.2.2⟩
  · obtain ⟨V, N, c, hV, hV3, -⟩ := hframe s hs
    rwa [hV.deriv]
  · obtain ⟨V, N, c, hV, hV3, hN, hN3, -, hν⟩ := hframe s hs
    rw [hV.deriv, hν]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hN3, zero_add,
      mul_div_cancel_right₀ c hV3.ne', add_sub_cancel_right]
    exact hN
  · obtain ⟨V, N, c, hV, -, hN, hN3, hN2, hν⟩ := hframe s hs
    rw [hlev s hs] at hw
    refine ⟨N.1, hN, c, ?_⟩
    rw [hν, hV.deriv]
    congr 1
    exact Prod.ext (by simp) (Prod.ext (by simp [hN2 hw]) (by simp [hN3]))

/-- The framing of a leg over a hole as a derivative across the face. -/
theorem slabLegFraming_eq {k : ℕ} {t : ℝ} (ht : 11 / 18 ≤ t)
    (hd : DifferentiableAt ℝ (slabCoord ∘ hopfChart holeMotion) (legPath k t)) {W : ℝ × ℝ × ℝ}
    (hW : HasDerivAt (fun a => slabCoord (hopfChart holeMotion (a, holePlace k, t))) W (1 / 2)) :
    slabLegFraming k t = W := by
  rw [legPath_of_ge k ht] at hd
  rw [slabLegFraming, legPath_of_ge k ht]
  exact fderiv_across hd hW

/-- The framing of a coleg under a hole as a derivative across the face. -/
theorem slabColegFraming_eq {k : ℕ} {t : ℝ} (ht : t ≤ 1 / 9)
    (hd : DifferentiableAt ℝ (slabCoord ∘ hopfCochart turnedMotion) (colegPath k t))
    {W : ℝ × ℝ × ℝ}
    (hW : HasDerivAt (fun a => slabCoord (hopfCochart turnedMotion (a, holePlace k, t))) W
      (1 / 2)) : slabColegFraming k t = W := by
  rw [colegPath_of_le k ht] at hd
  rw [slabColegFraming, colegPath_of_le k ht]
  exact fderiv_across hd hW

section Legs

variable {k : ℕ}

/-- **The legs of the first ball to the holes `1`, `2` in the middle.** -/
theorem isMiddleLane_slabLeg (hk : k = 1 ∨ k = 2) :
    IsMiddleLane (if k = 1 then 1 else 4)
      (middlePart (Ioo (17 / 16) 2) fun s => sphereLog (hopfLeg k s))
      (slabLeg k) (slabLegFraming k) := by
  have hsm : ∀ s ∈ middlePart (Ioo (17 / 16) 2) fun s => sphereLog (hopfLeg k s),
      ContDiffAt ℝ ∞ (slabCoord ∘ hopfChart holeMotion) (legPath k s) := fun s hs =>
    (eventually_contDiffAt_slabCoord_hopfChart (by omega)
      ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩).self_of_nhds
  refine isMiddleLane_of_frame isOpen_Ioo ordConnected_Ioo
    (fun s hs => exists_hasDerivAt_logRadius_hopfLeg hk hs)
    (fun s hs => slabCoord_hopfLeg_middle hk (Ioo_subset_Icc_self hs.1)
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩)
    (fun s hs => contDiffAt_across_path (hsm s hs) (contDiff_legPath k)) fun s hs => ?_
  obtain ⟨V, N, c, hV, hV3, hN, hN3, hN2, hF⟩ := exists_frame_hopfLeg_middle hk hs.1
    ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  exact ⟨V, N, c, hV, hV3, hN, hN3, hN2,
    slabLegFraming_eq (by linarith [hs.1.1]) ((hsm s hs).differentiableAt (by simp)) hF⟩

/-- **The legs of the second ball from the holes `1`, `2` in the middle.** -/
theorem isMiddleLane_slabColeg (hk : k = 1 ∨ k = 2) :
    IsMiddleLane (if k = 1 then 2 else 3)
      (middlePart (Ioo (-1) (-(1 / 16))) fun s => sphereLog (hopfColeg k s))
      (slabColeg k) (slabColegFraming k) := by
  have hsm : ∀ s ∈ middlePart (Ioo (-1) (-(1 / 16))) fun s => sphereLog (hopfColeg k s),
      ContDiffAt ℝ ∞ (slabCoord ∘ hopfCochart turnedMotion) (colegPath k s) := fun s hs =>
    (eventually_contDiffAt_slabCoord_hopfCochart (by omega)
      ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩).self_of_nhds
  refine isMiddleLane_of_frame isOpen_Ioo ordConnected_Ioo
    (fun s hs => exists_hasDerivAt_logRadius_hopfColeg hk hs)
    (fun s hs => slabCoord_hopfColeg_middle hk (Ioo_subset_Icc_self hs.1)
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩)
    (fun s hs => contDiffAt_across_path (hsm s hs) (contDiff_colegPath k)) fun s hs => ?_
  obtain ⟨V, N, c, hV, hV3, hN, hN3, hN2, hF⟩ := exists_frame_hopfColeg_middle hk hs.1
    ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  exact ⟨V, N, c, hV, hV3, hN, hN3, hN2,
    slabColegFraming_eq (by linarith [hs.1.2]) ((hsm s hs).differentiableAt (by simp)) hF⟩

/-- A point of a leg at a middle level is on the lane. -/
theorem slabLeg_crossing {t : ℝ} (ht : t ∈ Ico (7 / 12 : ℝ) 2)
    (h : (slabLeg k t).2.2 ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    t ∈ middlePart (Ioo (17 / 16) 2) fun s => sphereLog (hopfLeg k s) := by
  have h1 := lt_of_slabLeg_level (by linarith [ht.1])
    (by linarith [h.1] : 1 / 5 ≤ (slabLeg k t).2.2)
  refine (⟨⟨h1, ht.2⟩, ?_⟩ : t ∈ Ioo (17 / 16 : ℝ) 2 ∩ (fun s => sphereLog (hopfLeg k s)) ⁻¹' _)
  show sphereLog (hopfLeg k t) ∈ Ioo (7 / 100 : ℝ) (63 / 100)
  rw [slabLeg] at h
  rw [sphereLog_of_level ⟨by linarith [h.1], by linarith [h.2]⟩, levelLog]
  constructor <;> linarith [h.1, h.2]

/-- A point of a coleg at a middle level is on the lane. -/
theorem slabColeg_crossing {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) (1 / 3))
    (h : (slabColeg k t).2.2 ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    t ∈ middlePart (Ioo (-1) (-(1 / 16))) fun s => sphereLog (hopfColeg k s) := by
  have h1 := lt_of_slabColeg_level (by linarith [ht.2])
    (by linarith [h.2] : (slabColeg k t).2.2 ≤ 4 / 5)
  refine (⟨⟨ht.1, h1⟩, ?_⟩ : t ∈ Ioo (-1 : ℝ) (-(1 / 16)) ∩
    (fun s => sphereLog (hopfColeg k s)) ⁻¹' _)
  show sphereLog (hopfColeg k t) ∈ Ioo (7 / 100 : ℝ) (63 / 100)
  rw [slabColeg] at h
  rw [sphereLog_of_level ⟨by linarith [h.1], by linarith [h.2]⟩, levelLog]
  constructor <;> linarith [h.1, h.2]

end Legs

section Straight

/-- The place of the straight ribbon is constant. -/
theorem middlePlace_zero (h : ℝ) : middlePlace 0 h = (0, slabSlope 1 0) := by
  simp [middlePlace]

theorem equatorRadius_one : equatorRadius 1 = 1 := by
  rw [equatorRadius, shellRadius_of_side (by simp [faceDist, axisDist]) (by simp [axisDist]),
    smoothStep_of_ge (by norm_num) (by norm_num)]
  simp [axisDist, sideProfile]

/-- At the seam the straight ribbon is at the height of the crossings. -/
theorem sphereLog_hopf_zero_seam :
    sphereLog (hopfLeg 0 2) = crossingHeight ∧ sphereLog (hopfColeg 0 (-1)) = crossingHeight := by
  have hq := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have hY : axisFactor 1 - 1 = √2 := by norm_num [axisFactor]
  have hc : logRadius ((0, √2, 0) : ℝ × ℝ × ℝ) = crossingHeight := by
    rw [(logRadius_axisPlane _ _).1, crossingHeight]
    norm_num
    rw [Real.log_sqrt zero_le_two]
  obtain ⟨e1, e2, -⟩ := axisY_radius_pos one_pos
  constructor
  · rw [hopfLeg_equator (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, equatorRadius_one,
      sphereLog, pictureCoords_axis, e1, e2, hY, hc]
  · rw [hopfColeg_equator (by norm_num), show -(-1 : ℝ) = 1 by norm_num, equatorRadius_one,
      sphereLog, pictureCoords_swap_radius one_pos, hY,
      show 2 / √2 = √2 by rw [div_eq_iff (by positivity)]; linarith, hc]

/-- A rising ribbon at a constant place with a framing to the front is upright. -/
theorem straight_frame {g : ℝ → ℝ × ℝ × ℝ} {L : ℝ → ℝ} {q : ℝ × ℝ} {s : ℝ}
    (he : ∀ᶠ r in 𝓝 s, g r = slabPlace (L r) q) {V N : ℝ × ℝ × ℝ} {c : ℝ}
    (hV : HasDerivAt g V s) (hN2 : N.2.1 = 0) (hN3 : N.2.2 = 0) :
    ∃ m : ℝ, N + c • V = N.1 • (1, 0, 0) + m • (0, 0, 1) := by
  obtain ⟨h1, h2, -⟩ := TangleB.hasDerivAt_coords hV
  have e1 : V.1 = 0 := h1.unique
    ((hasDerivAt_const s (1 / 2 + slabShrink q.1)).congr_of_eventuallyEq
    (he.mono fun r hr => by simp [hr, slabPlace]))
  have e2 : V.2.1 = 0 := h2.unique
    ((hasDerivAt_const s (1 / 2 + slabShrink q.2)).congr_of_eventuallyEq
      (he.mono fun r hr => by simp [hr, slabPlace]))
  exact ⟨c * V.2.2, Prod.ext (by simp [e1]) (Prod.ext (by simp [e2, hN2]) (by simp [hN3]))⟩

/-- **The straight ribbon from the first ball in the middle**: at its constant place, rising,
framed to the front. -/
theorem slabLeg_zero_middle {c : ℝ} (hc : c ∈ Icc (7 / 12 : ℝ) 2)
    (h : (slabLeg 0 c).2.2 = 1 / 4) : c < 2 ∧ ∀ s ∈ Icc c 2,
    (∀ᶠ r in 𝓝 s, slabLeg 0 r = slabPlace (sphereLog (hopfLeg 0 r)) (middlePlace 0 0)) ∧
    ∃ V, HasDerivAt (slabLeg 0) V s ∧ 0 < V.2.2 ∧
      ∃ k > (0 : ℝ), ∃ m : ℝ, slabLegFraming 0 s = k • (1, 0, 0) + m • (0, 0, 1) := by
  have h1 := lt_of_slabLeg_level (k := 0) (t := c) (by linarith [hc.1]) (by rw [h]; norm_num)
  have hLc : sphereLog (hopfLeg 0 c) = 3 / 20 := by
    rw [slabLeg] at h
    rw [sphereLog_of_level (by rw [h]; norm_num), h, levelLog]
    norm_num
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hc2 : c < 2 := hc.2.lt_of_ne fun e => by
    rw [e, sphereLog_hopf_zero_seam.1, crossingHeight] at hLc
    linarith
  have hd : ∀ s ∈ Icc c 2, ∃ l > 0, HasDerivAt (fun r => sphereLog (hopfLeg 0 r)) l s :=
    fun s hs => exists_hasDerivAt_logRadius_hopfLeg_zero ⟨h1.trans_le hs.1, hs.2⟩
  have hm : StrictMonoOn (fun r => sphereLog (hopfLeg 0 r)) (Icc c 2) :=
    strictMonoOn_of_deriv_pos (convex_Icc c 2) (fun s hs => by
      obtain ⟨l, -, hl⟩ := hd s hs
      exact hl.continuousAt.continuousWithinAt) fun s hs => by
      obtain ⟨l, hl0, hl⟩ := hd s (interior_subset hs)
      exact hl.deriv.symm ▸ hl0
  refine ⟨hc2, fun s hs => ?_⟩
  have hlo := hm.monotoneOn (left_mem_Icc.2 hc.2) hs hs.1
  have hhi := hm.monotoneOn hs (right_mem_Icc.2 hc.2) hs.2
  simp only [hLc, sphereLog_hopf_zero_seam.1, crossingHeight] at hlo hhi
  have hL : sphereLog (hopfLeg 0 s) ∈ Ioo (7 / 100) (63 / 100) := ⟨by linarith, by linarith⟩
  obtain ⟨l, -, hl⟩ := hd s hs
  have he : ∀ᶠ r in 𝓝 s, slabLeg 0 r =
      slabPlace (sphereLog (hopfLeg 0 r)) (middlePlace 0 0) := by
    filter_upwards [hl.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hL),
      Ioi_mem_nhds (h1.trans_le hs.1)] with r hr hr1
    rw [middlePlace_zero, ← middlePlace_zero (sphereLog (hopfLeg 0 r))]
    exact slabCoord_hopfLeg_zero_middle (le_of_lt hr1)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨V, N, k, hV, hV3, hN, hN2, hN3, hF⟩ := exists_frame_hopfLeg_zero_middle
    (t := s) ⟨h1.trans_le hs.1, hs.2⟩ ⟨by linarith [hL.1], by linarith [hL.2]⟩
  have hdd : DifferentiableAt ℝ (slabCoord ∘ hopfChart holeMotion) (legPath 0 s) :=
    (eventually_contDiffAt_slabCoord_hopfChart (by norm_num)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩).self_of_nhds.differentiableAt (by simp)
  obtain ⟨m, hm'⟩ := straight_frame (c := k) he hV hN2 hN3
  exact ⟨he, V, hV, hV3, N.1, hN, m, (slabLegFraming_eq (by linarith [hs.1]) hdd hF).trans hm'⟩

/-- **The straight ribbon to the second ball in the middle.** -/
theorem slabColeg_zero_middle {d : ℝ} (hd' : d ∈ Ioc (-1 : ℝ) (1 / 3))
    (h : (slabColeg 0 d).2.2 = 1 / 2) : ∀ s ∈ Icc (-1) d,
    (∀ᶠ r in 𝓝 s, slabColeg 0 r = slabPlace (sphereLog (hopfColeg 0 r)) (middlePlace 0 0)) ∧
    ∃ V, HasDerivAt (slabColeg 0) V s ∧ 0 < V.2.2 ∧
      ∃ k > (0 : ℝ), ∃ m : ℝ, slabColegFraming 0 s = k • (1, 0, 0) + m • (0, 0, 1) := by
  have h1 := lt_of_slabColeg_level (k := 0) (t := d) (by linarith [hd'.2]) (by rw [h]; norm_num)
  have hLd : sphereLog (hopfColeg 0 d) = 11 / 20 := by
    rw [slabColeg] at h
    rw [sphereLog_of_level (by rw [h]; norm_num), h, levelLog]
    norm_num
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hd : ∀ s ∈ Icc (-1) d, ∃ l > 0, HasDerivAt (fun r => sphereLog (hopfColeg 0 r)) l s :=
    fun s hs => exists_hasDerivAt_logRadius_hopfColeg_zero ⟨hs.1, hs.2.trans_lt h1⟩
  have hm : StrictMonoOn (fun r => sphereLog (hopfColeg 0 r)) (Icc (-1) d) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-1) d) (fun s hs => by
      obtain ⟨l, -, hl⟩ := hd s hs
      exact hl.continuousAt.continuousWithinAt) fun s hs => by
      obtain ⟨l, hl0, hl⟩ := hd s (interior_subset hs)
      exact hl.deriv.symm ▸ hl0
  intro s hs
  have hlo := hm.monotoneOn (left_mem_Icc.2 hd'.1.le) hs hs.1
  have hhi := hm.monotoneOn hs (right_mem_Icc.2 hd'.1.le) hs.2
  simp only [hLd, sphereLog_hopf_zero_seam.2, crossingHeight] at hlo hhi
  have hL : sphereLog (hopfColeg 0 s) ∈ Ioo (7 / 100) (63 / 100) := ⟨by linarith, by linarith⟩
  have hs1 : s < -(1 / 16) := hs.2.trans_lt h1
  obtain ⟨l, -, hl⟩ := hd s hs
  have he : ∀ᶠ r in 𝓝 s, slabColeg 0 r =
      slabPlace (sphereLog (hopfColeg 0 r)) (middlePlace 0 0) := by
    filter_upwards [hl.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hL),
      Iio_mem_nhds hs1] with r hr hr1
    rw [middlePlace_zero, ← middlePlace_zero (sphereLog (hopfColeg 0 r))]
    exact slabCoord_hopfColeg_zero_middle (le_of_lt hr1)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨V, N, k, hV, hV3, hN, hN2, hN3, hF⟩ := exists_frame_hopfColeg_zero_middle
    (t := s) ⟨hs.1, hs1⟩ ⟨by linarith [hL.1], by linarith [hL.2]⟩
  have hdd : DifferentiableAt ℝ (slabCoord ∘ hopfCochart turnedMotion) (colegPath 0 s) :=
    (eventually_contDiffAt_slabCoord_hopfCochart (by norm_num)
      ⟨by linarith [hs.1], by linarith⟩).self_of_nhds.differentiableAt (by simp)
  obtain ⟨m, hm'⟩ := straight_frame (c := k) he hV hN2 hN3
  exact ⟨he, V, hV, hV3, N.1, hN, m, (slabColegFraming_eq (by linarith) hdd hF).trans hm'⟩

end Straight

end BordismPresentation.ModularFunctor

end
