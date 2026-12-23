/-
The four coupons of the picture of the S-move in the slab.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentCoupon
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.CouponZones
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Pullback

/-!
# The coupons in the slab

The coupons of the two balls become squares with level bases in the lowest and the highest eighth
and quarter, running to the right; those of the columns become bent squares in the slabs of the
cap and of the cup, with the signs of slopes that keep them injective.  Near their bases their
middle lines, resp. the lines at the places of the holes, are the legs.

## Main definitions

* `BordismPresentation.ModularFunctor.firstPlaque`, `lastPlaque`, `capPlaque`, `cupPlaque`.

## Main results

* `BordismPresentation.ModularFunctor.firstPlaque_eq`, `lastPlaque_eq`, `capPlaque_eq`,
  `cupPlaque_eq`.
* `BordismPresentation.ModularFunctor.firstPlaque_slopes`, `lastPlaque_slopes`,
  `capPlaque_slopes`, `cupPlaque_slopes`, and `contDiffAt_firstPlaque` and the like.
* `BordismPresentation.ModularFunctor.injOn_capPlaque`, `injOn_cupPlaque`,
  `injective_fderiv_of_slopes`.
* `BordismPresentation.ModularFunctor.slabCoord_hopfLeg_base`, `slabCoord_hopfColeg_base`,
  `slabCoord_hopfLeg_two`, `slabCoord_hopfLeg_one`, `slabCoord_hopfColeg_one`,
  `slabCoord_hopfColeg_two`.
* `BordismPresentation.ModularFunctor.pictureChart_slabCoord_couponSupport`.
-/

open Set RibbonGraphB Filter
open scoped ContDiff Real Topology Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The coupon of the first ball in the slab. -/
def firstPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  slabCoord (hopfChart holeMotion (heightMap cubeHeight (RibbonDiagramB.square q)))

/-- The coupon of the second ball in the slab. -/
def lastPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  slabCoord (hopfCochart turnedMotion (RibbonDiagramB.square q))

/-- The coupon of the first column in the slab. -/
def capPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  slabCoord (hopfColumn (squeeze false (RibbonDiagramB.square q)))

/-- The coupon of the second column in the slab. -/
def cupPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  slabCoord (hopfCocolumn (squeeze true (RibbonDiagramB.square q)))

section Points

theorem firstPlaque_point (q : ℝ × ℝ) : heightMap cubeHeight (RibbonDiagramB.square q) =
    (1 / 2, 1 / 4 + q.1 / 2, 13 / 24 + q.2 / 24) := by
  simp only [heightMap, cubeHeight, RibbonDiagramB.square, Prod.mk.injEq, true_and]
  ring

theorem capPlaque_point (q : ℝ × ℝ) : squeeze false (RibbonDiagramB.square q) =
    (1 / 2, 1 / 4 + q.1 / 2, 1 / 6 + q.2 / 6) := by
  simp only [squeeze, RibbonDiagramB.square, level, Bool.false_eq_true, if_false, Prod.mk.injEq,
    true_and]
  ring

theorem cupPlaque_point (q : ℝ × ℝ) : squeeze true (RibbonDiagramB.square q) =
    (1 / 2, 1 / 4 + q.1 / 2, 2 / 3 + q.2 / 6) := by
  simp only [squeeze, RibbonDiagramB.square, level, if_true, Prod.mk.injEq, true_and]
  ring

/-- **The coupon of the first ball**, with the chart there. -/
theorem firstPlaque_eq {q : ℝ × ℝ} (hb : q.2 ∈ Ioc (-13 : ℝ) 5) :
    firstPlaque q = (1 / 2, 1 / 2 + slabShrink (holeSlope (1 / 4 + q.1 / 2) (13 / 24 + q.2 / 24)),
        ((13 / 24 + q.2 / 24) / 8) ^ 2 / 32) ∧
      (q ∈ unitSquare →
        pictureChart (firstPlaque q) =
            hopfChart holeMotion (heightMap cubeHeight (RibbonDiagramB.square q)) ∧
          ContDiffAt ℝ ∞ firstPlaque q) := by
  have e := hopfChart_middle holeMotion (1 / 4 + q.1 / 2)
    (show 13 / 24 + q.2 / 24 ≤ 1 by linarith [hb.2])
  rw [← firstPlaque_point] at e
  obtain ⟨h1, h2⟩ := slabCoord_holeAxis (1 / 4 + q.1 / 2)
    (show 13 / 24 + q.2 / 24 ∈ Ioc (0 : ℝ) (3 / 4) from
      ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  refine ⟨by rw [firstPlaque, e, h1], fun hq => ?_⟩
  obtain ⟨⟨-, ha⟩, -, hb'⟩ := hq
  obtain ⟨h3, h4⟩ := h2 (by linarith) (by linarith)
  rw [← e] at h3 h4
  refine ⟨h3, contMDiffAt_iff_contDiffAt.1 ?_⟩
  have hc : ContDiff ℝ ∞ fun q => heightMap cubeHeight (RibbonDiagramB.square q) := by
    simp only [firstPlaque_point]
    fun_prop
  exact h4.comp q ((contMDiffAt_hopfChart isSupportedFamily_holeMotion
    (by rw [firstPlaque_point]; linarith)).comp q hc.contMDiff.contMDiffAt)

/-- **The coupon of the second ball**, with the chart there. -/
theorem lastPlaque_eq {q : ℝ × ℝ} (hb : q.2 ∈ Ico (-(1 / 4) : ℝ) 2) :
    lastPlaque q = (1 / 2, 1 / 2 + slabShrink (holeSlope (1 / 4 + q.1 / 2) (2 / 3 - q.2 / 3)),
        1 - ((2 / 3 - q.2 / 3) / 8) ^ 2 / 32) ∧
      (q ∈ unitSquare →
        pictureChart (lastPlaque q) = hopfCochart turnedMotion (RibbonDiagramB.square q) ∧
          ContDiffAt ℝ ∞ lastPlaque q) := by
  have e : hopfCochart turnedMotion (RibbonDiagramB.square q) = Manifold.sphereEquiv swapTori
      (solidPoint ((holeAxis (1 / 4 + q.1 / 2) (2 / 3 - q.2 / 3)).1, 0,
        (holeAxis (1 / 4 + q.1 / 2) (2 / 3 - q.2 / 3)).2)) := by
    rw [RibbonDiagramB.square, hopfCochart_middle _ _ (by linarith [hb.1]),
      show 1 - (1 / 3 + q.2 / 3) = 2 / 3 - q.2 / 3 by ring]
  obtain ⟨h1, h2⟩ := slabCoord_swap_holeAxis (1 / 4 + q.1 / 2)
    (show 2 / 3 - q.2 / 3 ∈ Ioc (0 : ℝ) (3 / 4) from ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  refine ⟨by rw [lastPlaque, e, h1], fun hq => ?_⟩
  obtain ⟨⟨-, ha⟩, hb', -⟩ := hq
  obtain ⟨h3, h4⟩ := h2 (by linarith) (by linarith)
  rw [← e] at h3 h4
  refine ⟨h3, contMDiffAt_iff_contDiffAt.1 ?_⟩
  have hc : ContDiff ℝ ∞ RibbonDiagramB.square := by
    unfold RibbonDiagramB.square
    fun_prop
  exact h4.comp q ((contMDiffAt_hopfCochart isSupportedFamily_turnedMotion
    (by simp only [RibbonDiagramB.square]; linarith)).comp q hc.contMDiff.contMDiffAt)

/-- **The coupon of the first column**, with the chart there. -/
theorem capPlaque_eq {q : ℝ × ℝ} (ha : q.1 ∈ Icc (-(1 / 2) : ℝ) (3 / 2))
    (hb : q.2 ∈ Icc (-1 : ℝ) 2) :
    capPlaque q = (1 / 2, 1 / 2 + slabShrink (columnSlope ((q.1 - 1 / 2) / 32) (5 / 6 + q.2 / 12)),
        5 / 8 * (columnLog ((q.1 - 1 / 2) / 32) (5 / 6 + q.2 / 12) + 1 / 4)) ∧
      pictureChart (capPlaque q) = hopfColumn (squeeze false (RibbonDiagramB.square q)) ∧
        ContDiffAt ℝ ∞ capPlaque q := by
  have e : hopfColumn (squeeze false (RibbonDiagramB.square q)) = solidPoint
      ((columnAxis ((q.1 - 1 / 2) / 32) (5 / 6 + q.2 / 12)).1, 0,
        (columnAxis ((q.1 - 1 / 2) / 32) (5 / 6 + q.2 / 12)).2) := by
    rw [capPlaque_point, hopfColumn_middle,
      show (1 / 4 + q.1 / 2 - 1 / 2) / 16 = (q.1 - 1 / 2) / 32 by ring,
      show 3 / 4 + (1 / 6 + q.2 / 6) / 2 = 5 / 6 + q.2 / 12 by ring]
  obtain ⟨h1, h3, h4⟩ := slabCoord_columnAxis (v := (q.1 - 1 / 2) / 32) (u := 5 / 6 + q.2 / 12)
    (by rw [abs_le]; constructor <;> linarith [ha.1, ha.2])
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  refine ⟨by rw [capPlaque, e, h1], ?_⟩
  rw [← e] at h3 h4
  refine ⟨h3, contMDiffAt_iff_contDiffAt.1 ?_⟩
  have hc : ContDiff ℝ ∞ fun q => squeeze false (RibbonDiagramB.square q) := by
    simp only [capPlaque_point]
    fun_prop
  exact h4.comp q ((isLocalDiffeomorphAt_hopfColumn (by
    rw [capPlaque_point]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by linarith [ha.1], by linarith [ha.2]⟩,
      by linarith [hb.1], by linarith [hb.2]⟩)).contMDiffAt.comp q hc.contMDiff.contMDiffAt)

/-- **The coupon of the second column**, with the chart there. -/
theorem cupPlaque_eq {q : ℝ × ℝ} (ha : q.1 ∈ Icc (-(1 / 2) : ℝ) (3 / 2))
    (hb : q.2 ∈ Icc (-1 : ℝ) 2) :
    cupPlaque q = (1 / 2,
        1 / 2 + slabShrink (columnSlope ((q.1 - 1 / 2) / 32) (11 / 12 - q.2 / 12)),
        5 / 8 * (Real.log 2 - columnLog ((q.1 - 1 / 2) / 32) (11 / 12 - q.2 / 12) + 1 / 4)) ∧
      pictureChart (cupPlaque q) = hopfCocolumn (squeeze true (RibbonDiagramB.square q)) ∧
        ContDiffAt ℝ ∞ cupPlaque q := by
  have e : hopfCocolumn (squeeze true (RibbonDiagramB.square q)) = Manifold.sphereEquiv swapTori
      (solidPoint ((columnAxis ((q.1 - 1 / 2) / 32) (11 / 12 - q.2 / 12)).1, 0,
        (columnAxis ((q.1 - 1 / 2) / 32) (11 / 12 - q.2 / 12)).2)) := by
    rw [cupPlaque_point, hopfCocolumn_middle,
      show (1 / 4 + q.1 / 2 - 1 / 2) / 16 = (q.1 - 1 / 2) / 32 by ring,
      show 3 / 4 + (1 - (2 / 3 + q.2 / 6)) / 2 = 11 / 12 - q.2 / 12 by ring]
  obtain ⟨h1, h3, h4⟩ := slabCoord_swap_columnAxis (v := (q.1 - 1 / 2) / 32)
    (u := 11 / 12 - q.2 / 12) (by rw [abs_le]; constructor <;> linarith [ha.1, ha.2])
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
  refine ⟨by rw [cupPlaque, e, h1], ?_⟩
  rw [← e] at h3 h4
  refine ⟨h3, contMDiffAt_iff_contDiffAt.1 ?_⟩
  have hc : ContDiff ℝ ∞ fun q => squeeze true (RibbonDiagramB.square q) := by
    simp only [cupPlaque_point]
    fun_prop
  exact h4.comp q ((isLocalDiffeomorphAt_hopfCocolumn (by
    rw [cupPlaque_point]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by linarith [ha.1], by linarith [ha.2]⟩,
      by linarith [hb.1], by linarith [hb.2]⟩)).contMDiffAt.comp q hc.contMDiff.contMDiffAt)

theorem column_range_of_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    q.1 ∈ Icc (-(1 / 2) : ℝ) (3 / 2) ∧ q.2 ∈ Icc (-1 : ℝ) 2 :=
  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩

theorem contDiffAt_firstPlaque {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ContDiffAt ℝ ∞ firstPlaque q :=
  ((firstPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2 hq).2

theorem contDiffAt_lastPlaque {q : ℝ × ℝ} (hq : q ∈ unitSquare) : ContDiffAt ℝ ∞ lastPlaque q :=
  ((lastPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2 hq).2

theorem contDiffAt_capPlaque {q : ℝ × ℝ} (hq : q ∈ unitSquare) : ContDiffAt ℝ ∞ capPlaque q :=
  (capPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).2.2

theorem contDiffAt_cupPlaque {q : ℝ × ℝ} (hq : q ∈ unitSquare) : ContDiffAt ℝ ∞ cupPlaque q :=
  (cupPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).2.2

/-- **The chart undoes the coordinates on the coupons.** -/
theorem pictureChart_slabCoord_couponSupport
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ couponSupport) :
    pictureChart (slabCoord x) = x := by
  rcases hx with (hx | hx) | (hx | hx) <;> obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx
  · exact ((firstPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2 hq).1
  · exact (capPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).2.1
  · exact ((lastPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2 hq).1
  · exact (cupPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).2.1

/-- The bounds of the four squares. -/
theorem plaque_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((firstPlaque q).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (firstPlaque q).2.2 ∈ Ioo (0 : ℝ) (1 / 8)) ∧
    ((lastPlaque q).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (lastPlaque q).2.2 ∈ Ioo (3 / 4 : ℝ) 1) ∧
    ((capPlaque q).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
      (capPlaque q).2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)) ∧
    ((cupPlaque q).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
      (cupPlaque q).2.2 ∈ Ioo (1 / 8 : ℝ) (1 / 4)) := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := id hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(firstPlaque_eq ⟨by linarith, by linarith⟩).1]
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_slabShrink_lt (abs_holeSlope_le
      (y := 1 / 4 + q.1 / 2) (t := 13 / 24 + q.2 / 24) (by linarith)
      ⟨by linarith, by linarith⟩))
    have := pow_le_pow_left₀ (by linarith : 0 ≤ (13 / 24 + q.2 / 24) / 8)
      (show (13 / 24 + q.2 / 24) / 8 ≤ 1 / 12 by linarith) 2
    exact ⟨⟨by linarith, by linarith⟩,
      div_pos (pow_pos (by linarith) 2) (by norm_num), by linarith⟩
  · rw [(lastPlaque_eq ⟨by linarith, by linarith⟩).1]
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_slabShrink_lt (abs_holeSlope_le
      (y := 1 / 4 + q.1 / 2) (t := 2 / 3 - q.2 / 3) (by linarith) ⟨by linarith, by linarith⟩))
    have := pow_le_pow_left₀ (by linarith : 0 ≤ (2 / 3 - q.2 / 3) / 8)
      (show (2 / 3 - q.2 / 3) / 8 ≤ 1 / 12 by linarith) 2
    have h0 : 0 < ((2 / 3 - q.2 / 3) / 8) ^ 2 := pow_pos (by linarith) 2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := column_range_of_mem hq
    rw [(capPlaque_eq ha hb).1]
    have hv : |(q.1 - 1 / 2) / 32| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith
    have hu : 5 / 6 + q.2 / 12 ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2⟩ := slabShrink_mem (columnSlope_mem hv hu)
    obtain ⟨l1, l2⟩ := columnLog_mem hv hu
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := column_range_of_mem hq
    rw [(cupPlaque_eq ha hb).1]
    have hv : |(q.1 - 1 / 2) / 32| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith
    have hu : 11 / 12 - q.2 / 12 ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2⟩ := slabShrink_mem (columnSlope_mem hv hu)
    obtain ⟨l1, l2⟩ := columnLog_mem hv hu
    exact ⟨⟨by linarith, by linarith⟩, by linarith [Real.log_two_gt_d9],
      by linarith [Real.log_two_lt_d9]⟩

end Points

section Slopes

variable {P : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ}

theorem hasDerivAt_lines (hP : DifferentiableAt ℝ P q) :
    HasDerivAt (fun a => P (a, q.2)) (fderiv ℝ P q (1, 0)) q.1 ∧
      HasDerivAt (fun b => P (q.1, b)) (fderiv ℝ P q (0, 1)) q.2 :=
  ⟨HasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, q.2)) q.1 hP.hasFDerivAt
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)),
    HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => (q.1, b)) q.2 hP.hasFDerivAt
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))⟩

/-- The velocity of a curve in the middle plane with known coordinates. -/
theorem velocity_eq {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {η τ : ℝ → ℝ} {η' τ' s : ℝ}
    (h : HasDerivAt γ v s) (he : ∀ᶠ r in 𝓝 s, γ r = (1 / 2, 1 / 2 + slabShrink (η r), τ r))
    (hη : HasDerivAt η η' s) (hτ : HasDerivAt τ τ' s) :
    ∃ c > (0 : ℝ), v = (0, c * η', τ') := by
  obtain ⟨c, hc, hk⟩ := hasDerivAt_slabShrink (η s)
  refine ⟨c, hc, h.unique ?_⟩
  exact (((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    (((hk.comp s hη).const_add (1 / 2 : ℝ)).prodMk hτ)).congr_of_eventuallyEq he)

/-- The velocity of a curve in the middle plane with known height. -/
theorem velocity_fst_height {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {τ : ℝ → ℝ} {τ' s : ℝ}
    (h : HasDerivAt γ v s) (he : ∀ᶠ r in 𝓝 s, (γ r).1 = 1 / 2 ∧ (γ r).2.2 = τ r)
    (hτ : HasDerivAt τ τ' s) : v.1 = 0 ∧ v.2.2 = τ' := by
  refine ⟨?_, (hasDerivAt_coords h).2.unique (hτ.congr_of_eventuallyEq (he.mono fun _ h => h.2))⟩
  exact ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s h).unique
    ((hasDerivAt_const s (1 / 2 : ℝ)).congr_of_eventuallyEq (he.mono fun _ h => h.1))

/-- **The coupon of the first ball runs to the right, with level lines.** -/
theorem firstPlaque_slopes (hq : q ∈ unitSquare) :
    (fderiv ℝ firstPlaque q (1, 0)).1 = 0 ∧ 0 < (fderiv ℝ firstPlaque q (1, 0)).2.1 ∧
      (fderiv ℝ firstPlaque q (1, 0)).2.2 = 0 ∧
      (fderiv ℝ firstPlaque q (0, 1)).1 = 0 ∧ 0 < (fderiv ℝ firstPlaque q (0, 1)).2.2 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := id hq
  obtain ⟨hl, hl'⟩ := hasDerivAt_lines ((contDiffAt_firstPlaque hq).differentiableAt (by simp))
  obtain ⟨c, hc, hη⟩ := hasDerivAt_slope_holeAxis (y := 1 / 4 + q.1 / 2) (t := 13 / 24 + q.2 / 24)
    (by linarith) ⟨by linarith, by linarith⟩
  have hline : HasDerivAt (fun a : ℝ => 1 / 4 + a / 2) (1 / 2) q.1 := by
    simpa using ((hasDerivAt_id q.1).div_const 2).const_add (1 / 4 : ℝ)
  obtain ⟨k, hk, e⟩ := velocity_eq (τ := fun _ => ((13 / 24 + q.2 / 24) / 8) ^ 2 / 32) hl
    (Eventually.of_forall fun a => (firstPlaque_eq (q := (a, q.2))
      ⟨by dsimp only; linarith, by dsimp only; linarith⟩).1)
    (HasDerivAt.comp (h₂ := fun z => holeSlope z (13 / 24 + q.2 / 24)) q.1 hη hline)
    (hasDerivAt_const q.1 _)
  have hτ : HasDerivAt (fun b : ℝ => ((13 / 24 + b / 24) / 8) ^ 2 / 32)
      ((13 / 24 + q.2 / 24) / 8 / 3072) q.2 := by
    refine ((((((hasDerivAt_id q.2).div_const 24).const_add (13 / 24 : ℝ)).div_const 8).pow
      2).div_const 32).congr_deriv ?_
    simp
    ring
  obtain ⟨e1, e2⟩ := velocity_fst_height hl'
    (Filter.mem_of_superset (Ioo_mem_nhds (show (-13 : ℝ) < q.2 by linarith)
      (show q.2 < 5 by linarith)) fun b hb => by
        rw [mem_ofPred_eq, (firstPlaque_eq (q := (q.1, b)) ⟨hb.1, hb.2.le⟩).1]
        exact ⟨rfl, rfl⟩) hτ
  rw [e]
  exact ⟨rfl, mul_pos hk (mul_pos hc one_half_pos), rfl, e1, by rw [e2]; linarith⟩

/-- **The coupon of the second ball runs to the right, with level lines.** -/
theorem lastPlaque_slopes (hq : q ∈ unitSquare) :
    (fderiv ℝ lastPlaque q (1, 0)).1 = 0 ∧ 0 < (fderiv ℝ lastPlaque q (1, 0)).2.1 ∧
      (fderiv ℝ lastPlaque q (1, 0)).2.2 = 0 ∧
      (fderiv ℝ lastPlaque q (0, 1)).1 = 0 ∧ 0 < (fderiv ℝ lastPlaque q (0, 1)).2.2 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := id hq
  obtain ⟨hl, hl'⟩ := hasDerivAt_lines ((contDiffAt_lastPlaque hq).differentiableAt (by simp))
  obtain ⟨c, hc, hη⟩ := hasDerivAt_slope_holeAxis (y := 1 / 4 + q.1 / 2) (t := 2 / 3 - q.2 / 3)
    (by linarith) ⟨by linarith, by linarith⟩
  have hline : HasDerivAt (fun a : ℝ => 1 / 4 + a / 2) (1 / 2) q.1 := by
    simpa using ((hasDerivAt_id q.1).div_const 2).const_add (1 / 4 : ℝ)
  obtain ⟨k, hk, e⟩ := velocity_eq (τ := fun _ => 1 - ((2 / 3 - q.2 / 3) / 8) ^ 2 / 32) hl
    (Eventually.of_forall fun a => (lastPlaque_eq (q := (a, q.2))
      ⟨by dsimp only; linarith, by dsimp only; linarith⟩).1)
    (HasDerivAt.comp (h₂ := fun z => holeSlope z (2 / 3 - q.2 / 3)) q.1 hη hline)
    (hasDerivAt_const q.1 _)
  have hτ : HasDerivAt (fun b : ℝ => 1 - ((2 / 3 - b / 3) / 8) ^ 2 / 32)
      ((2 / 3 - q.2 / 3) / 8 / 384) q.2 := by
    refine (((((((hasDerivAt_id q.2).div_const 3).const_sub (2 / 3 : ℝ)).div_const 8).pow
      2).div_const 32).const_sub 1).congr_deriv ?_
    simp
    ring
  obtain ⟨e1, e2⟩ := velocity_fst_height hl'
    (Filter.mem_of_superset (Ioo_mem_nhds (show -(1 / 4) < q.2 by linarith)
      (show q.2 < 2 by linarith)) fun b hb => by
        rw [mem_ofPred_eq, (lastPlaque_eq (q := (q.1, b)) ⟨hb.1.le, hb.2⟩).1]
        exact ⟨rfl, rfl⟩) hτ
  rw [e]
  exact ⟨rfl, mul_pos hk (mul_pos hc one_half_pos), rfl, e1, by rw [e2]; linarith⟩

/-- **The four slopes on the coupon of the cap.** -/
theorem capPlaque_slopes (hq : q ∈ unitSquare) :
    (fderiv ℝ capPlaque q (1, 0)).1 = 0 ∧ 0 < (fderiv ℝ capPlaque q (1, 0)).2.1 ∧
      0 < (fderiv ℝ capPlaque q (1, 0)).2.2 ∧
      (fderiv ℝ capPlaque q (0, 1)).1 = 0 ∧ (fderiv ℝ capPlaque q (0, 1)).2.1 < 0 ∧
      0 < (fderiv ℝ capPlaque q (0, 1)).2.2 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := id hq
  obtain ⟨hl, hl'⟩ := hasDerivAt_lines ((contDiffAt_capPlaque hq).differentiableAt (by simp))
  have hv : |(q.1 - 1 / 2) / 32| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith
  have hu : 5 / 6 + q.2 / 12 ∈ Ico (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨⟨c, hc, hηv⟩, d, hd, hηu⟩ := hasDerivAt_slope_columnAxis hv hu
  obtain ⟨⟨m, hm, hlv⟩, n, hn, hlu⟩ := hasDerivAt_log_columnAxis hv hu
  replace hlv : HasDerivAt (fun w => columnLog w (5 / 6 + q.2 / 12)) m ((q.1 - 1 / 2) / 32) := hlv
  replace hlu : HasDerivAt (fun w => columnLog ((q.1 - 1 / 2) / 32) w) n (5 / 6 + q.2 / 12) := hlu
  have ga : HasDerivAt (fun a : ℝ => (a - 1 / 2) / 32) (1 / 32) q.1 := by
    simpa using ((hasDerivAt_id q.1).sub_const (1 / 2 : ℝ)).div_const 32
  have gb : HasDerivAt (fun b : ℝ => 5 / 6 + b / 12) (1 / 12) q.2 := by
    simpa using ((hasDerivAt_id q.2).div_const 12).const_add (5 / 6 : ℝ)
  obtain ⟨k, hk, e⟩ := velocity_eq hl
    (Filter.mem_of_superset (Ioo_mem_nhds (show -(1 / 2) < q.1 by linarith)
      (show q.1 < 3 / 2 by linarith)) fun a ha =>
        (capPlaque_eq (q := (a, q.2)) (Ioo_subset_Icc_self ha)
          ⟨by dsimp only; linarith, by dsimp only; linarith⟩).1)
    (HasDerivAt.comp (h₂ := fun w => columnSlope w (5 / 6 + q.2 / 12)) q.1 hηv ga)
    (((HasDerivAt.comp (h₂ := fun w => columnLog w (5 / 6 + q.2 / 12)) q.1 hlv ga).add_const
      (1 / 4 : ℝ)).const_mul (5 / 8 : ℝ))
  obtain ⟨k', hk', e'⟩ := velocity_eq hl'
    (Filter.mem_of_superset (Ioo_mem_nhds (show (-1 : ℝ) < q.2 by linarith)
      (show q.2 < 2 by linarith)) fun b hb =>
        (capPlaque_eq (q := (q.1, b)) ⟨by dsimp only; linarith, by dsimp only; linarith⟩
          (Ioo_subset_Icc_self hb)).1)
    (HasDerivAt.comp (h₂ := fun w => columnSlope ((q.1 - 1 / 2) / 32) w) q.2 hηu gb)
    (((HasDerivAt.comp (h₂ := fun w => columnLog ((q.1 - 1 / 2) / 32) w) q.2 hlu gb).add_const
      (1 / 4 : ℝ)).const_mul (5 / 8 : ℝ))
  rw [e, e']
  exact ⟨rfl, mul_pos hk (mul_pos hc (by norm_num)), mul_pos (by norm_num) (mul_pos hm
    (by norm_num)), rfl, mul_neg_of_pos_of_neg hk' (mul_neg_of_neg_of_pos hd (by norm_num)),
    mul_pos (by norm_num) (mul_pos hn (by norm_num))⟩

/-- **The four slopes on the coupon of the cup.** -/
theorem cupPlaque_slopes (hq : q ∈ unitSquare) :
    (fderiv ℝ cupPlaque q (1, 0)).1 = 0 ∧ 0 < (fderiv ℝ cupPlaque q (1, 0)).2.1 ∧
      (fderiv ℝ cupPlaque q (1, 0)).2.2 < 0 ∧
      (fderiv ℝ cupPlaque q (0, 1)).1 = 0 ∧ 0 < (fderiv ℝ cupPlaque q (0, 1)).2.1 ∧
      0 < (fderiv ℝ cupPlaque q (0, 1)).2.2 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := id hq
  obtain ⟨hl, hl'⟩ := hasDerivAt_lines ((contDiffAt_cupPlaque hq).differentiableAt (by simp))
  have hv : |(q.1 - 1 / 2) / 32| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith
  have hu : 11 / 12 - q.2 / 12 ∈ Ico (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨⟨c, hc, hηv⟩, d, hd, hηu⟩ := hasDerivAt_slope_columnAxis hv hu
  obtain ⟨⟨m, hm, hlv⟩, n, hn, hlu⟩ := hasDerivAt_log_columnAxis hv hu
  replace hlv : HasDerivAt (fun w => columnLog w (11 / 12 - q.2 / 12)) m ((q.1 - 1 / 2) / 32) := hlv
  replace hlu : HasDerivAt (fun w => columnLog ((q.1 - 1 / 2) / 32) w) n (11 / 12 - q.2 / 12) := hlu
  have ga : HasDerivAt (fun a : ℝ => (a - 1 / 2) / 32) (1 / 32) q.1 := by
    simpa using ((hasDerivAt_id q.1).sub_const (1 / 2 : ℝ)).div_const 32
  have gb : HasDerivAt (fun b : ℝ => 11 / 12 - b / 12) (-(1 / 12)) q.2 := by
    simpa using ((hasDerivAt_id q.2).div_const 12).const_sub (11 / 12 : ℝ)
  obtain ⟨k, hk, e⟩ := velocity_eq hl
    (Filter.mem_of_superset (Ioo_mem_nhds (show -(1 / 2) < q.1 by linarith)
      (show q.1 < 3 / 2 by linarith)) fun a ha =>
        (cupPlaque_eq (q := (a, q.2)) (Ioo_subset_Icc_self ha)
          ⟨by dsimp only; linarith, by dsimp only; linarith⟩).1)
    (HasDerivAt.comp (h₂ := fun w => columnSlope w (11 / 12 - q.2 / 12)) q.1 hηv ga)
    ((((HasDerivAt.comp (h₂ := fun w => columnLog w (11 / 12 - q.2 / 12)) q.1 hlv ga).const_sub
      (Real.log 2)).add_const (1 / 4 : ℝ)).const_mul (5 / 8 : ℝ))
  obtain ⟨k', hk', e'⟩ := velocity_eq hl'
    (Filter.mem_of_superset (Ioo_mem_nhds (show (-1 : ℝ) < q.2 by linarith)
      (show q.2 < 2 by linarith)) fun b hb =>
        (cupPlaque_eq (q := (q.1, b)) ⟨by dsimp only; linarith, by dsimp only; linarith⟩
          (Ioo_subset_Icc_self hb)).1)
    (HasDerivAt.comp (h₂ := fun w => columnSlope ((q.1 - 1 / 2) / 32) w) q.2 hηu gb)
    ((((HasDerivAt.comp (h₂ := fun w => columnLog ((q.1 - 1 / 2) / 32) w) q.2 hlu gb).const_sub
      (Real.log 2)).add_const (1 / 4 : ℝ)).const_mul (5 / 8 : ℝ))
  rw [e, e']
  exact ⟨rfl, mul_pos hk (mul_pos hc (by norm_num)),
    mul_neg_of_pos_of_neg (by norm_num) (neg_lt_zero.2 (mul_pos hm (by norm_num))), rfl,
    mul_pos hk' (mul_pos_of_neg_of_neg hd (by norm_num)),
    mul_pos (by norm_num) (neg_pos.2 (mul_neg_of_pos_of_neg hn (by norm_num)))⟩

/-- Squares with a positive determinant in the middle plane are immersed. -/
theorem injective_fderiv_of_slopes
    (hdet : 0 < (fderiv ℝ P q (1, 0)).2.1 * (fderiv ℝ P q (0, 1)).2.2 -
      (fderiv ℝ P q (1, 0)).2.2 * (fderiv ℝ P q (0, 1)).2.1) :
    Function.Injective (fderiv ℝ P q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by simp
  rw [e, map_add, map_smul, map_smul, Prod.ext_iff, Prod.ext_iff] at hv
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at hv
  obtain ⟨-, hy, hz⟩ := hv
  refine Prod.ext ?_ ?_
  · refine (mul_eq_zero.1 (?_ : v.1 * _ = 0)).resolve_right hdet.ne'
    linear_combination (fderiv ℝ P q (0, 1)).2.2 * hy - (fderiv ℝ P q (0, 1)).2.1 * hz
  · refine (mul_eq_zero.1 (?_ : v.2 * _ = 0)).resolve_right hdet.ne'
    linear_combination (fderiv ℝ P q (1, 0)).2.1 * hz - (fderiv ℝ P q (1, 0)).2.2 * hy

/-- The four squares are immersed. -/
theorem plaque_immersion (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ firstPlaque q) ∧ Function.Injective (fderiv ℝ lastPlaque q) ∧
      Function.Injective (fderiv ℝ capPlaque q) ∧ Function.Injective (fderiv ℝ cupPlaque q) := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := firstPlaque_slopes hq
  obtain ⟨p1, p2, p3, p4, p5⟩ := lastPlaque_slopes hq
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := capPlaque_slopes hq
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := cupPlaque_slopes hq
  refine ⟨injective_fderiv_of_slopes ?_, injective_fderiv_of_slopes ?_,
    injective_fderiv_of_slopes ?_, injective_fderiv_of_slopes ?_⟩
  · rw [u3, zero_mul, sub_zero]; exact mul_pos u2 u5
  · rw [p3, zero_mul, sub_zero]; exact mul_pos p2 p5
  · nlinarith [mul_pos f2 f6, mul_neg_of_pos_of_neg f3 f5]
  · nlinarith [mul_pos g2 g6, mul_neg_of_neg_of_pos g3 g5]

/-- A coordinate of a square grows along a segment on which its slope is positive. -/
theorem strictMonoOn_line {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s) (hp : ∀ s ∈ Icc (0 : ℝ) 1, 0 < f' s) :
    StrictMonoOn f (Icc 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    fun s hs => hp s (interior_subset hs)

theorem strictMonoOn_across (hP : ∀ q ∈ unitSquare, DifferentiableAt ℝ P q)
    (h : ∀ q ∈ unitSquare, 0 < (fderiv ℝ P q (1, 0)).2.1) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun a => (P (a, b)).2.1) (Icc 0 1) :=
  strictMonoOn_line
    (fun a ha => (hasDerivAt_coords (hasDerivAt_lines (hP (a, b) ⟨ha, hb⟩)).1).1)
    fun a ha => h (a, b) ⟨ha, hb⟩

/-- A bent square does not meet itself. -/
theorem injOn_of_bent (top : Bool) (hP : ∀ q ∈ unitSquare, DifferentiableAt ℝ P q)
    (hy : ∀ q ∈ unitSquare, 0 < (fderiv ℝ P q (1, 0)).2.1)
    (hy' : ∀ q ∈ unitSquare, 0 < outward top * (fderiv ℝ P q (0, 1)).2.1)
    (hT : ∀ q ∈ unitSquare, outward top * (fderiv ℝ P q (1, 0)).2.2 < 0)
    (hT' : ∀ q ∈ unitSquare, 0 < (fderiv ℝ P q (0, 1)).2.2) : InjOn P unitSquare := by
  have hY : ∀ a ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun b => outward top * (P (a, b)).2.1) (Icc 0 1) := fun a ha =>
    strictMonoOn_line (fun b hb =>
        (hasDerivAt_coords (hasDerivAt_lines (hP (a, b) ⟨ha, hb⟩)).2).1.const_mul _)
      fun b hb => hy' (a, b) ⟨ha, hb⟩
  have hA : ∀ b ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun a => -(outward top * (P (a, b)).2.2)) (Icc 0 1) := fun b hb =>
    strictMonoOn_line (fun a ha =>
        ((hasDerivAt_coords (hasDerivAt_lines (hP (a, b) ⟨ha, hb⟩)).1).2.const_mul _).neg)
      fun a ha => neg_pos.2 (hT (a, b) ⟨ha, hb⟩)
  have hB : ∀ a ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun b => (P (a, b)).2.2) (Icc 0 1) := fun a ha =>
    strictMonoOn_line (fun b hb => (hasDerivAt_coords (hasDerivAt_lines (hP (a, b) ⟨ha, hb⟩)).2).2)
      fun b hb => hT' (a, b) ⟨ha, hb⟩
  suffices key : ∀ p ∈ unitSquare, ∀ p' ∈ unitSquare, P p = P p' → p'.1 ≤ p.1 by
    rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' e
    obtain rfl : a = a' := le_antisymm (key _ hq' _ hq e.symm) (key _ hq _ hq' e)
    exact Prod.ext rfl ((hB a hq.1).injOn hq.2 hq'.2 (congrArg (fun p => p.2.2) e))
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ e
  by_contra hlt
  have hlt := not_le.1 hlt
  have e1 : (P (a, b)).2.1 = (P (a', b')).2.1 := by rw [e]
  have e2 : (P (a, b)).2.2 = (P (a', b')).2.2 := by rw [e]
  have y1 := strictMonoOn_across hP hy hb' ha ha' hlt
  have t1 := hA b' hb' ha ha' hlt
  rcases lt_trichotomy b b' with h | h | h
  · have y2 := hY a ha hb hb' h
    have t2 := hB a ha hb hb' h
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at y2 t1 <;> linarith
  · subst h
    simp only at y1
    linarith
  · have y2 := hY a ha hb' hb h
    have t2 := hB a ha hb' hb h
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at y2 t1 <;> linarith

theorem injOn_capPlaque : InjOn capPlaque unitSquare :=
  injOn_of_bent false (fun q hq => (contDiffAt_capPlaque hq).differentiableAt (by simp))
    (fun q hq => (capPlaque_slopes hq).2.1)
    (fun q hq => by simp [outward, (capPlaque_slopes hq).2.2.2.2.1])
    (fun q hq => by simp [outward, (capPlaque_slopes hq).2.2.1])
    fun q hq => (capPlaque_slopes hq).2.2.2.2.2

theorem injOn_cupPlaque : InjOn cupPlaque unitSquare :=
  injOn_of_bent true (fun q hq => (contDiffAt_cupPlaque hq).differentiableAt (by simp))
    (fun q hq => (cupPlaque_slopes hq).2.1)
    (fun q hq => by simp [outward, (cupPlaque_slopes hq).2.2.2.2.1])
    (fun q hq => by simp [outward, (cupPlaque_slopes hq).2.2.1])
    fun q hq => (cupPlaque_slopes hq).2.2.2.2.2

end Slopes

section Ends

/-- **The legs leave the coupon of the first ball along its lines over the places of the
holes.** -/
theorem slabCoord_hopfLeg_base (k : ℕ) {t : ℝ} (ht : t ≤ 43 / 72) :
    slabCoord (hopfLeg k t) = firstPlaque (holePlace k, 24 * t - 13) := by
  rw [firstPlaque, firstPlaque_point, hopfLeg, legPath,
    smoothStep_of_le (by norm_num) (by linarith)]
  ring_nf

/-- **The legs reach the coupon of the second ball along its lines over the places of the
holes.** -/
theorem slabCoord_hopfColeg_base (k : ℕ) {t : ℝ} (ht : 2 / 9 ≤ t) :
    slabCoord (hopfColeg k t) = lastPlaque (holePlace k, 3 * t - 1) := by
  rw [lastPlaque, RibbonDiagramB.square, hopfColeg, colegPath,
    smoothStep_of_ge (by norm_num) (by linarith)]
  ring_nf

theorem hopfLeg_read {k : ℕ} {t a b e : ℝ} (ht : 19 / 16 < t)
    (h : ∀ᶠ p in 𝓝 (uprightLine (holePlace k) t),
      hopfChart holeMotion p = hopfColumn (affineRead (holePlace k) a b e p)) :
    hopfLeg k t = hopfColumn (1 / 2, 1 / 2, b * t + e) := by
  rw [hopfLeg, legPath_of_ge k (by linarith), ← uprightLine, h.self_of_nhds]
  simp [affineRead, uprightLine]

theorem hopfColeg_read {k : ℕ} {t a b e : ℝ} (ht : t < -(3 / 16))
    (h : ∀ᶠ p in 𝓝 (uprightLine (holePlace k) (1 - t)),
      hopfChart turnedMotion p = hopfColumn (affineRead (holePlace k) a b e p)) :
    hopfColeg k t = hopfCocolumn (1 / 2, 1 / 2, b * t + (1 - b - e)) := by
  rw [hopfColeg, colegPath_of_le k (by linarith), ← uprightLine,
    (eventually_hopfCocolumn_read h).self_of_nhds]
  simp [affineRead, uprightLine]

/-- **The middle line of the coupon of the cap continues the third leg downwards.** -/
theorem slabCoord_hopfLeg_two {t : ℝ} (ht : 19 / 16 < t) :
    slabCoord (hopfLeg 2 t) = capPlaque (1 / 2, 12 * t - 22) := by
  rw [capPlaque, capPlaque_point,
    hopfLeg_read ht (eventually_hopfColumn_read_two isSupportedFamily_holeMotion ht)]
  congr 4 <;> ring

/-- **The middle line of the coupon of the cap continues the second leg.** -/
theorem slabCoord_hopfLeg_one {t : ℝ} (ht : 19 / 16 < t) :
    slabCoord (hopfLeg 1 t) = capPlaque (1 / 2, 26 - 12 * t) := by
  rw [capPlaque, capPlaque_point,
    hopfLeg_read ht (eventually_hopfColumn_read_one isSupportedFamily_holeMotion ht)]
  congr 4 <;> ring

/-- **The middle line of the coupon of the cup continues the second coleg.** -/
theorem slabCoord_hopfColeg_one {t : ℝ} (ht : t < -(3 / 16)) :
    slabCoord (hopfColeg 1 t) = cupPlaque (1 / 2, -12 * t - 13) := by
  rw [cupPlaque, cupPlaque_point, hopfColeg_read ht
    (eventually_hopfColumn_read_one isSupportedFamily_turnedMotion (by linarith))]
  congr 4 <;> ring

/-- **The middle line of the coupon of the cup continues the third coleg.** -/
theorem slabCoord_hopfColeg_two {t : ℝ} (ht : t < -(3 / 16)) :
    slabCoord (hopfColeg 2 t) = cupPlaque (1 / 2, 12 * t + 11) := by
  rw [cupPlaque, cupPlaque_point, hopfColeg_read ht
    (eventually_hopfColumn_read_two isSupportedFamily_turnedMotion (by linarith))]
  congr 4 <;> ring

end Ends

end BordismPresentation.ModularFunctor

end
