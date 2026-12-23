import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeBranches

/-!
# The slices of the snake

In the cube the branches stand in their order, so between suitable levels the picture shows the
coupon of the pants, a maximum, a minimum and the coupon turned over.

## Main results

* `Canon.PantsShell.IsLowerLanes.isSlab_snake`
* `Canon.PantsShell.IsSnakePicture.isWordPicture_cube`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.PantsShell

open RoundPants (colour label)
open DecoratedSurface (gradingSphere)
open Skein (RibbonPicture SpacePicture flatCoupon IsSlab IsSlice IsWordPicture)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} [n.AtLeastTwo] {l : ℤ} {o d r f : ℝ → ℝ}

theorem snakeLevel_bottom : snakeLevel (-sphereHeight - 1) = -1 := by
  rw [snakeLevel, div_eq_iff (by linarith [sphereHeight_pos])]
  ring

theorem snakeLevel_top : snakeLevel (3 * sphereHeight + 1) = 1 := by
  rw [snakeLevel, div_eq_iff (by linarith [sphereHeight_pos])]
  ring

/-- Between two levels of the cube the height is between their heights. -/
theorem snakeHeight_mem_Icc {y u v : ℝ} (hy : y ∈ Icc (snakeLevel u) (snakeLevel v))
    (hu : -sphereHeight - 1 ≤ u) (hv : v ≤ 3 * sphereHeight + 1) :
    |y| ≤ 1 ∧ snakeHeight y ∈ Icc u v := by
  have hmono := strictMono_snakeLevel
  have hy1 : |y| ≤ 1 := abs_le.2
    ⟨snakeLevel_bottom.symm.trans_le ((hmono.monotone hu).trans hy.1),
      (hy.2.trans (hmono.monotone hv)).trans_eq snakeLevel_top⟩
  refine ⟨hy1, hmono.le_iff_le.1 ?_, hmono.le_iff_le.1 ?_⟩ <;> rw [snakeLevel_snakeHeight hy1]
  exacts [hy.1, hy.2]

/-- A branch begins at the level at which its strand does, and ends where that ends. -/
theorem snakeBranch_ends {w : ℝ} (hw : w ∈ Icc (-sphereHeight - 1) (3 * sphereHeight + 1))
    (k : Fin 7) :
    ((snakeSpan k).1 = w → (snakeBranch o d r f l n k).lo = snakeLevel w) ∧
    ((snakeSpan k).2 = w → (snakeBranch o d r f l n k).hi = snakeLevel w) ∧
    ((snakeSpan k).1 ≤ w → (snakeBranch o d r f l n k).lo ≤ snakeLevel w) ∧
    (w ≤ (snakeSpan k).2 → snakeLevel w ≤ (snakeBranch o d r f l n k).hi) :=
  ⟨fun e ↦ by simp [snakeBranch, e, (snakeLevel_mem_iff.2 hw).1],
    fun e ↦ by simp [snakeBranch, e, (snakeLevel_mem_iff.2 hw).2],
    fun e ↦ max_le (snakeLevel_mem_iff.2 hw).1 (strictMono_snakeLevel.monotone e),
    fun e ↦ le_min (snakeLevel_mem_iff.2 hw).2 (strictMono_snakeLevel.monotone e)⟩

/-- The point of a branch at the level of a height. -/
theorem snakeBranch_point_level {w : ℝ}
    (hw : w ∈ Icc (-sphereHeight - 1) (3 * sphereHeight + 1)) (k : Fin 7) :
    (snakeBranch o d r f l n k).point (snakeLevel w) =
      !₂[1 - snakeLane o d r f k w / 4, snakeLevel w, 0] := by
  simp [snakeBranch, snakeHeight_snakeLevel (snakeLevel_mem_iff.2 hw)]

namespace IsLowerLanes

variable (hl : IsLowerLanes o d r f)
include hl

/-- Of two branches the one further right is the later one, but where they turn into each other. -/
theorem snakeBranch_lt {i j : Fin 7} (hij : i < j) {y : ℝ}
    (hi : y ∈ Icc (snakeBranch o d r f l n i).lo (snakeBranch o d r f l n i).hi)
    (hj : y ∈ Icc (snakeBranch o d r f l n j).lo (snakeBranch o d r f l n j).hi)
    (hne : ¬(i = 2 ∧ j = 3 ∧ snakeHeight y = peakHeight ∨
      i = 4 ∧ j = 5 ∧ snakeHeight y = 2 * sphereHeight - peakHeight)) :
    (snakeBranch o d r f l n i).point y 0 < (snakeBranch o d r f l n j).point y 0 := by
  have := hl.snakeLane_lt hij (snakeHeight_mem_span hi).2 (snakeHeight_mem_span hj).2 hne
  simp [snakeBranch]
  linarith

/-- In a slab, strands in their order and clear of the turning points stand in that order. -/
theorem isSlab_snake {L M R : List (Fin 7)} {u v : ℝ}
    (hu : u ∈ Icc (-sphereHeight - 1) (3 * sphereHeight + 1))
    (hv : v ∈ Icc (-sphereHeight - 1) (3 * sphereHeight + 1))
    (hspan : ∀ k ∈ L ++ R, (snakeSpan k).1 ≤ u ∧ v ≤ (snakeSpan k).2)
    (hsort : (L ++ M ++ R).Pairwise (· < ·))
    (hlow : v < peakHeight ∨ peakHeight < u ∨ 2 ∈ M ∧ 3 ∈ M)
    (hhigh : v < 2 * sphereHeight - peakHeight ∨ 2 * sphereHeight - peakHeight < u ∨
      4 ∈ M ∧ 5 ∈ M)
    (hex : ∀ k, (snakeSpan k).1 ≤ v → u ≤ (snakeSpan k).2 → k ∈ L ∨ k ∈ M ∨ k ∈ R) :
    IsSlab (snakeBranch o d r f l n) L M R (snakeLevel u) (snakeLevel v) := by
  set β := snakeBranch o d r f l n
  have hmono := strictMono_snakeLevel
  have hs : ∀ k ∈ L ++ R, (β k).lo ≤ snakeLevel u ∧ snakeLevel v ≤ (β k).hi := fun k hk ↦
    ⟨(snakeBranch_ends hu k).2.2.1 (hspan k hk).1, (snakeBranch_ends hv k).2.2.2 (hspan k hk).2⟩
  obtain ⟨hLM, hR', hLMR⟩ := List.pairwise_append.1 hsort
  obtain ⟨hL', hM', hLM'⟩ := List.pairwise_append.1 hLM
  have hlt : ∀ {i j : Fin 7}, i < j → (i ∉ M ∨ j ∉ M) → ∀ y ∈ Icc (snakeLevel u) (snakeLevel v),
      y ∈ Icc (β i).lo (β i).hi → y ∈ Icc (β j).lo (β j).hi →
      (β i).point y 0 < (β j).point y 0 := by
    intro i j hij hout y hy hi hj
    obtain ⟨-, hwu, hwv⟩ := snakeHeight_mem_Icc hy hu.1 hv.2
    refine hl.snakeBranch_lt hij hi hj fun e ↦ ?_
    rcases e with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
    · rcases hlow with h' | h' | ⟨h', h''⟩
      · linarith
      · linarith
      · exact hout.elim (fun g ↦ g h') fun g ↦ g h''
    · rcases hhigh with h' | h' | ⟨h', h''⟩
      · linarith
      · linarith
      · exact hout.elim (fun g ↦ g h') fun g ↦ g h''
  have hin : ∀ k ∈ L ++ R, ∀ y ∈ Icc (snakeLevel u) (snakeLevel v),
      y ∈ Icc (β k).lo (β k).hi := fun k hk y hy ↦
    ⟨(hs k hk).1.trans hy.1, hy.2.trans (hs k hk).2⟩
  have hLnM : ∀ i ∈ L, i ∉ M := fun i hi hi' ↦ (hLM' i hi i hi').false
  have hRnM : ∀ i ∈ R, i ∉ M := fun i hi hi' ↦
    (hLMR i (List.mem_append_right _ hi') i hi).false
  refine ⟨fun i hi ↦ hs i (List.mem_append_left _ hi), fun i hi ↦ hs i (List.mem_append_right _ hi),
    hL'.imp_of_mem fun hi hj hij y hy ↦ hlt hij (.inl (hLnM _ hi)) y hy
      (hin _ (List.mem_append_left _ hi) y hy) (hin _ (List.mem_append_left _ hj) y hy),
    hR'.imp_of_mem fun hi hj hij y hy ↦ hlt hij (.inl (hRnM _ hi)) y hy
      (hin _ (List.mem_append_right _ hi) y hy) (hin _ (List.mem_append_right _ hj) y hy),
    fun i hi j hj y hy hj' ↦ hlt (hLM' i hi j hj) (.inl (hLnM i hi)) y hy
      (hin i (List.mem_append_left _ hi) y hy) hj',
    fun j hj k hk y hy hj' ↦ hlt (hLMR j (List.mem_append_right _ hj) k hk) (.inr (hRnM k hk))
      y hy hj' (hin k (List.mem_append_right _ hk) y hy),
    fun i hi k hk y hy ↦ hlt (hLMR i (List.mem_append_left _ hi) k hk) (.inl (hLnM i hi)) y hy
      (hin i (List.mem_append_left _ hi) y hy) (hin k (List.mem_append_right _ hk) y hy),
    fun i y hy hi ↦ hex i ?_ ?_⟩
  · exact hmono.le_iff_le.1 (((le_max_right _ _).trans hi.1).trans hy.2)
  · exact hmono.le_iff_le.1 ((hy.1.trans hi.2).trans (min_le_right _ _))

/-- The lanes at the ports of the two squares. -/
theorem snakeLane_ports :
    snakeLane o d r f 1 (-1 / 10) = 9 / 5 ∧ snakeLane o d r f 2 (-1 / 10) = 17 / 10 ∧
    snakeLane o d r f 1 (2 * sphereHeight + 1 / 10) = 9 / 5 ∧
    snakeLane o d r f 4 (2 * sphereHeight + 1 / 10) = 17 / 10 := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  have hf : f (-1 / 10) = 9 / 5 := by
    have := (hl.right_arc 0 (left_mem_Icc.2 zero_le_one)).2
    simpa [bend_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)] using this
  have hr : r (-1 / 10) = 17 / 10 := by
    have := (hl.rising_arc 0 (left_mem_Icc.2 peakTime_mem.1.le)).2
    simpa [leftHeight, leftLane_zero] using this
  have eA : snakeFold (-1 / 10) = -1 / 10 := snakeFold_of_le (by linarith)
  have eB : snakeFold (2 * sphereHeight + 1 / 10) = -1 / 10 := by
    rw [snakeFold, min_eq_right (by linarith)]; ring
  simp only [snakeLane, eA, eB]
  simp [hf, hr]

/-- The outer strand runs left of the squares and the middle one right of them. -/
theorem snakeBranch_outside {y : ℝ} (hy : |y| ≤ 1) :
    (snakeBranch o d r f l n 0).point y 0 < 21 / 40 ∧
      21 / 40 + 3 / 40 < (snakeBranch o d r f l n 6).point y 0 := by
  obtain ⟨ha, hb⟩ := snakeLevel_mem_iff.1 ((snakeLevel_snakeHeight hy).symm ▸ abs_le.1 hy)
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  constructor
  · have hf := (snakeFold_mem (k := 0) (w := snakeHeight y) ⟨by show snakeLow ≤ _; linarith,
      by show _ ≤ snakeHigh; linarith⟩).1 (.inl rfl)
    simp [snakeBranch, snakeLane]
    linarith [(hl.outer_mem _ hf).1]
  · simp [snakeBranch, snakeLane]
    linarith [middleLane_mem.2]

/-- The falling legs run right of the squares beside them. -/
theorem snakeBranch_right_of_square {y : ℝ} :
    (y ∈ Icc (snakeLevel (-3 / 10)) (snakeLevel (-1 / 10)) →
      21 / 40 + 3 / 40 < (snakeBranch o d r f l n 3).point y 0) ∧
    (y ∈ Icc (snakeLevel (2 * sphereHeight + 1 / 10)) (snakeLevel (2 * sphereHeight + 3 / 10)) →
      21 / 40 + 3 / 40 < (snakeBranch o d r f l n 5).point y 0) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  constructor <;> intro hy
  · obtain ⟨-, hw⟩ := snakeHeight_mem_Icc hy (by linarith) (by linarith)
    simp [snakeBranch, snakeLane,
      snakeFold_of_le (show snakeHeight y ≤ sphereHeight by linarith [hw.2])]
    linarith [(hl.falling_mem (snakeHeight y) ⟨by linarith [hw.1], by linarith [hw.2]⟩).2.2 hw]
  · obtain ⟨-, hw⟩ := snakeHeight_mem_Icc hy (by linarith) (by linarith)
    have e : snakeFold (snakeHeight y) = 2 * sphereHeight - snakeHeight y :=
      min_eq_right (by linarith [hw.1])
    simp [snakeBranch, snakeLane, e]
    linarith [(hl.falling_mem (2 * sphereHeight - snakeHeight y)
      ⟨by linarith [hw.2], by linarith [hw.1]⟩).2.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩]

end IsLowerLanes

variable {S : DecoratedCobordism (gradingSphere n l)
    ((DecoratedSurface.empty n).disjointUnion (gradingSphere n l))}
  {ι : S.Carrier → E3}

namespace IsSnakePicture


variable (h : IsSnakePicture S ι)
include h

/-- The levels of the two squares. -/
theorem coupon_level {x}
    (hx : x ∈ (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)))).coupons)
    (p : Icc (0 : ℝ × ℝ) 1) {u v : ℝ} (hp : x.1 p 1 ∈ Icc (snakeLevel u) (snakeLevel v)) :
    x = ((fun p : Icc (0 : ℝ × ℝ) 1 ↦ flatCoupon (squareCorner (-3 / 10)) (3 / 40) squareHeight p),
        label l (-l) n) ∧ u ≤ -1 / 10 ∧ -3 / 10 ≤ v ∨
    x = ((fun p : Icc (0 : ℝ × ℝ) 1 ↦
          flatCoupon (squareCorner (2 * sphereHeight + 1 / 10)) (3 / 40) squareHeight p),
        turnedLabel l n) ∧ u ≤ 2 * sphereHeight + 3 / 10 ∧ 2 * sphereHeight + 1 / 10 ≤ v := by
  rw [h.coupons_cube] at hx
  have hb : ∀ w, flatCoupon (squareCorner w) (3 / 40) squareHeight p.1 1 ∈
      Icc (snakeLevel w) (snakeLevel (w + 1 / 5)) := by
    intro w
    obtain ⟨⟨-, b1⟩, -, b2⟩ := p.2
    obtain ⟨-, e1, e2⟩ := squareCorner_apply w
    rw [← e2, ← e1, show flatCoupon (squareCorner w) (3 / 40) squareHeight p.1 1 =
      squareCorner w 1 + squareHeight * p.1.2 by simp [flatCoupon]]
    have h0 := squareHeight_pos
    constructor <;>
      nlinarith [mul_nonneg h0.le (show (0 : ℝ) ≤ p.1.2 from b1),
        mul_le_mul_of_nonneg_left (show p.1.2 ≤ 1 from b2) h0.le]
  have hmono := strictMono_snakeLevel
  rcases hx with rfl | rfl
  · refine .inl ⟨rfl, ?_, hmono.le_iff_le.1 ((hb _).1.trans hp.2)⟩
    linarith [hmono.le_iff_le.1 (hp.1.trans (hb _).2)]
  · refine .inr ⟨rfl, ?_, hmono.le_iff_le.1 ((hb _).1.trans hp.2)⟩
    linarith [hmono.le_iff_le.1 (hp.1.trans (hb _).2)]

/-- Below, the slice of the coupon of the pants. -/
private theorem isSlice_square (hl : IsLowerLanes o d r f) (hl0 : l ≠ 0) :
    IsSlice (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))))
      ⟨[(colour l (-l) n 0, false)], .coupon (label l (-l) n).box,
        [(colour l (-l) n 4, false), (colour l (-l) n 0, true)]⟩
      (snakeLevel (-sphereHeight - 1)) (snakeLevel (-1 / 20)) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hmono := strictMono_snakeLevel
  obtain ⟨hc0, hc1, hc2⟩ := squareCorner_apply (-3 / 10)
  rw [show (-3 / 10 : ℝ) + 1 / 5 = -1 / 10 by norm_num] at hc2
  obtain ⟨e1, e2, -, -⟩ := hl.snakeLane_ports
  have hlabT : (label l (-l) n).top = [(colour l (-l) n 5, true), (colour l (-l) n 4, true)] := by
    rw [RoundPants.label_top, if_neg (neg_ne_zero.2 hl0), if_neg hl0]; rfl
  have hlabB : (label l (-l) n).bottom = [] := by
    rw [RoundPants.label_bottom, if_pos (add_neg_cancel l)]
  refine (h.isBranched_cube hl hl0).isSlice_coupon (L := [0]) (R := [3, 6]) (S := []) (T := [1, 2])
    (c := squareCorner (-3 / 10)) (w := 3 / 40) (h := squareHeight) (by norm_num)
    squareHeight_pos ?_ ?_ rfl rfl hlabB.symm hlabT.symm ?_ (by simp) ?_ (by simp) ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · rw [hc1]; exact hmono (by linarith)
  · rw [hc2]; exact hmono (by linarith)
  · refine hl.isSlab_snake ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ ?_ (by simp)
      (.inl hk0) (.inl (by linarith)) ?_
    · simp [snakeSpan]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · intro k hk _
      fin_cases k <;> simp [snakeSpan] at hk ⊢ <;> linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [hc2]
    exact ⟨⟨(snakeBranch_ends ⟨by linarith, by linarith⟩ 1).1 rfl,
        (snakeBranch_ends ⟨by linarith, by linarith⟩ 1).2.2.2
          (show _ ≤ (2 * sphereHeight + 1 / 10) by linarith)⟩,
      (snakeBranch_ends ⟨by linarith, by linarith⟩ 2).1 rfl,
        (snakeBranch_ends ⟨by linarith, by linarith⟩ 2).2.2.2 hk0.le⟩
  · refine List.pairwise_pair.2 fun y hy ↦ ?_
    rw [hc2] at hy
    obtain ⟨hy1, hw⟩ := snakeHeight_mem_Icc hy (by linarith) (by linarith)
    refine hl.snakeBranch_lt (by decide) ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun e ↦ ?_
    · exact ((snakeBranch_ends ⟨by linarith, by linarith⟩ 1).2.2.1 (le_refl (-1 / 10))).trans hy.1
    · exact hy.2.trans ((snakeBranch_ends ⟨by linarith, by linarith⟩ 1).2.2.2
        (show (-1 / 20 : ℝ) ≤ 2 * sphereHeight + 1 / 10 by linarith))
    · exact ((snakeBranch_ends ⟨by linarith, by linarith⟩ 2).2.2.1 (le_refl (-1 / 10))).trans hy.1
    · exact hy.2.trans ((snakeBranch_ends ⟨by linarith, by linarith⟩ 2).2.2.2 hk0.le)
    · rcases e with ⟨-, -, e⟩ | ⟨h', -, -⟩
      · linarith [hw.2]
      · simp at h'
  · intro k hk
    exact absurd hk (by simp [hlabB])
  · intro k hk
    have hk2 : k < 2 := by simpa [hlabT] using hk
    have hlen : (label l (-l) n).top.length = 2 := by rw [hlabT]; rfl
    rw [hc2]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine (snakeBranch_point_level ⟨by linarith, by linarith⟩ 1).trans ?_
      rw [e1, ← hc2]
      ext i
      fin_cases i <;> simp [flatCoupon, squareCorner, CouponLabel.portPoint, hlen]
      norm_num
    · refine (snakeBranch_point_level ⟨by linarith, by linarith⟩ 2).trans ?_
      rw [e2, ← hc2]
      ext i
      fin_cases i <;> simp [flatCoupon, squareCorner, CouponLabel.portPoint, hlen]
      norm_num
  · rw [h.coupons_cube]; exact .inl rfl
  · intro x hx p hp
    rcases h.coupon_level hx p hp with ⟨e, -⟩ | ⟨-, -, e⟩
    · exact e
    · linarith
  · intro i hi y hy
    rw [hc2, hc1] at hy
    obtain rfl := List.mem_singleton.1 hi
    rw [hc0]
    exact (hl.snakeBranch_outside (snakeHeight_mem_Icc hy (by linarith) (by linarith)).1).1
  · intro i hi y hy
    rw [hc2, hc1] at hy
    rw [hc0]
    rcases List.mem_pair.1 hi with rfl | rfl
    · exact hl.snakeBranch_right_of_square.1 hy
    · exact (hl.snakeBranch_outside (snakeHeight_mem_Icc hy (by linarith) (by linarith)).1).2

/-- Above it, the slice of the maximum. -/
private theorem isSlice_peak (hl : IsLowerLanes o d r f) (hl0 : l ≠ 0) :
    IsSlice (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))))
      ⟨[(colour l (-l) n 0, false), (colour l (-l) n 5, true)], .cap (colour l (-l) n 4, true),
        [(colour l (-l) n 0, true)]⟩ (snakeLevel (-1 / 20)) (snakeLevel sphereHeight) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hmono := strictMono_snakeLevel
  have hp : -sphereHeight - 1 ≤ peakHeight ∧ peakHeight ≤ 3 * sphereHeight + 1 :=
    ⟨by linarith, by linarith⟩
  refine (h.isBranched_cube hl hl0).isSlice_cap (L := [0, 1]) (i := 2) (j := 3) (R := [6])
    (m := snakeLevel peakHeight) rfl rfl ?_ ⟨hmono hk0, hmono (by linarith)⟩ ?_ ?_ ?_ ?_ ?_
  · refine hl.isSlab_snake ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
      (by simp [List.pairwise_cons]) (.inr (.inr ⟨by simp, by simp⟩)) (.inl (by linarith)) ?_
    · simp [snakeSpan]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · intro k hk hk'
      fin_cases k <;> simp [snakeSpan] at hk hk' ⊢ <;> linarith
  · intro x hx p hp'
    rcases h.coupon_level hx p hp' with ⟨-, e, -⟩ | ⟨-, -, e⟩ <;> linarith
  · exact ⟨rfl, (snakeBranch_ends ⟨by linarith, by linarith⟩ 2).2.2.1
      (show (-1 / 10 : ℝ) ≤ -1 / 20 by norm_num), (snakeBranch_ends hp 2).2.1 rfl⟩
  · exact ⟨rfl, (snakeBranch_ends ⟨by linarith, by linarith⟩ 3).2.2.1
      (show snakeLow ≤ -1 / 20 by linarith), (snakeBranch_ends hp 3).2.1 rfl⟩
  · rw [snakeBranch_point_level hp, snakeBranch_point_level hp, hl.snakeLane_meet.1]
  · intro y hy
    obtain ⟨hy1, hw⟩ := snakeHeight_mem_Icc (u := -1 / 20) (v := peakHeight) ⟨hy.1, hy.2.le⟩
      (by linarith) hp.2
    refine hl.snakeBranch_lt (by decide) ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun e ↦ ?_
    · exact ((snakeBranch_ends ⟨by linarith, by linarith⟩ 2).2.2.1
        (show (-1 / 10 : ℝ) ≤ -1 / 20 by norm_num)).trans hy.1
    · exact hy.2.le.trans_eq ((snakeBranch_ends hp 2).2.1 rfl).symm
    · exact ((snakeBranch_ends ⟨by linarith, by linarith⟩ 3).2.2.1
        (show snakeLow ≤ -1 / 20 by linarith)).trans hy.1
    · exact hy.2.le.trans_eq ((snakeBranch_ends hp 3).2.1 rfl).symm
    · rcases e with ⟨-, -, e⟩ | ⟨h', -, -⟩
      · exact hy.2.ne (by rw [← e, snakeLevel_snakeHeight hy1])
      · simp at h'

/-- Over the large sphere, the slice of the minimum. -/
private theorem isSlice_trough (hl : IsLowerLanes o d r f) (hl0 : l ≠ 0) :
    IsSlice (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))))
      ⟨[(colour l (-l) n 0, false), (colour l (-l) n 5, true)], .cup (colour l (-l) n 4, true),
        [(colour l (-l) n 0, true)]⟩ (snakeLevel sphereHeight)
      (snakeLevel (2 * sphereHeight + 1 / 20)) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hmono := strictMono_snakeLevel
  have hp : -sphereHeight - 1 ≤ 2 * sphereHeight - peakHeight ∧
      2 * sphereHeight - peakHeight ≤ 3 * sphereHeight + 1 := ⟨by linarith, by linarith⟩
  refine (h.isBranched_cube hl hl0).isSlice_cup (L := [0, 1]) (i := 4) (j := 5) (R := [6])
    (m := snakeLevel (2 * sphereHeight - peakHeight)) rfl rfl ?_
    ⟨hmono (by linarith), hmono (by linarith)⟩ ?_ ?_ ?_ ?_ ?_
  · refine hl.isSlab_snake ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
      (by simp [List.pairwise_cons]) (.inr (.inl (by linarith)))
      (.inr (.inr ⟨by simp, by simp⟩)) ?_
    · simp [snakeSpan]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · intro k hk hk'
      fin_cases k <;> simp [snakeSpan] at hk hk' ⊢ <;> linarith
  · intro x hx p hp'
    rcases h.coupon_level hx p hp' with ⟨-, e, -⟩ | ⟨-, -, e⟩ <;> linarith
  · exact ⟨rfl, (snakeBranch_ends ⟨by linarith, by linarith⟩ 4).2.2.2
      (show (2 * sphereHeight + 1 / 20 : ℝ) ≤ 2 * sphereHeight + 1 / 10 by linarith),
      (snakeBranch_ends hp 4).1 rfl⟩
  · exact ⟨rfl, (snakeBranch_ends ⟨by linarith, by linarith⟩ 5).2.2.2
      (show 2 * sphereHeight + 1 / 20 ≤ snakeHigh by linarith), (snakeBranch_ends hp 5).1 rfl⟩
  · rw [snakeBranch_point_level hp, snakeBranch_point_level hp, hl.snakeLane_meet.2]
  · intro y hy
    obtain ⟨hy1, hw⟩ := snakeHeight_mem_Icc (u := 2 * sphereHeight - peakHeight)
      (v := 2 * sphereHeight + 1 / 20) ⟨hy.1.le, hy.2⟩ hp.1 (by linarith)
    refine hl.snakeBranch_lt (by decide) ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun e ↦ ?_
    · exact ((snakeBranch_ends hp 4).1 rfl).trans_le hy.1.le
    · exact hy.2.trans ((snakeBranch_ends ⟨by linarith, by linarith⟩ 4).2.2.2
        (show (2 * sphereHeight + 1 / 20 : ℝ) ≤ 2 * sphereHeight + 1 / 10 by linarith))
    · exact ((snakeBranch_ends hp 5).1 rfl).trans_le hy.1.le
    · exact hy.2.trans ((snakeBranch_ends ⟨by linarith, by linarith⟩ 5).2.2.2
        (show 2 * sphereHeight + 1 / 20 ≤ snakeHigh by linarith))
    · rcases e with ⟨h', -, -⟩ | ⟨-, -, e⟩
      · simp at h'
      · exact hy.1.ne (by rw [← e, snakeLevel_snakeHeight hy1])

/-- Further up, the slice of the coupon turned over. -/
private theorem isSlice_turned (hl : IsLowerLanes o d r f) (hl0 : l ≠ 0) :
    IsSlice (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))))
      ⟨[(colour l (-l) n 0, false)], .coupon (turnedLabel l n).box,
        [(colour l (-l) n 4, false), (colour l (-l) n 0, true)]⟩
      (snakeLevel (2 * sphereHeight + 1 / 20)) (snakeLevel (2 * sphereHeight + 1 / 2)) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hmono := strictMono_snakeLevel
  obtain ⟨hc0, hc1, hc2⟩ := squareCorner_apply (2 * sphereHeight + 1 / 10)
  rw [show 2 * sphereHeight + 1 / 10 + 1 / 5 = 2 * sphereHeight + 3 / 10 by ring] at hc2
  obtain ⟨-, -, e1, e2⟩ := hl.snakeLane_ports
  have hturnT : (turnedLabel l n).top = [] := by
    show (label l (-l) n).bottom = []
    rw [RoundPants.label_bottom, if_pos (add_neg_cancel l)]
  have hturnB : (turnedLabel l n).bottom =
      [(colour l (-l) n 5, true), (colour l (-l) n 4, true)] := by
    show (label l (-l) n).top = _
    rw [RoundPants.label_top, if_neg (neg_ne_zero.2 hl0), if_neg hl0]; rfl
  refine (h.isBranched_cube hl hl0).isSlice_coupon (L := [0]) (R := [5, 6]) (S := [1, 4]) (T := [])
    (c := squareCorner (2 * sphereHeight + 1 / 10)) (w := 3 / 40) (h := squareHeight)
    (by norm_num) squareHeight_pos ?_ ?_ rfl rfl hturnB.symm hturnT.symm ?_ ?_ (by simp) ?_
    (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hc1]; exact hmono (by linarith)
  · rw [hc2]; exact hmono (by linarith)
  · refine hl.isSlab_snake ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
      (by simp [List.pairwise_cons]) (.inr (.inl (by linarith))) (.inr (.inl (by linarith))) ?_
    · simp [snakeSpan]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · intro k hk hk'
      fin_cases k <;> simp [snakeSpan] at hk hk' ⊢ <;> linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [hc1]
    exact ⟨⟨(snakeBranch_ends ⟨by linarith, by linarith⟩ 1).2.2.1
        (show (-1 / 10 : ℝ) ≤ 2 * sphereHeight + 1 / 20 by linarith),
        (snakeBranch_ends ⟨by linarith, by linarith⟩ 1).2.1 rfl⟩,
      (snakeBranch_ends ⟨by linarith, by linarith⟩ 4).2.2.1
        (show 2 * sphereHeight - peakHeight ≤ 2 * sphereHeight + 1 / 20 by linarith),
        (snakeBranch_ends ⟨by linarith, by linarith⟩ 4).2.1 rfl⟩
  · refine List.pairwise_pair.2 fun y hy ↦ ?_
    rw [hc1] at hy
    refine hl.snakeBranch_lt (by decide) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by simp)
    · exact ((snakeBranch_ends ⟨by linarith, by linarith⟩ 1).2.2.1
        (show (-1 / 10 : ℝ) ≤ 2 * sphereHeight + 1 / 20 by linarith)).trans hy.1
    · exact hy.2.trans_eq ((snakeBranch_ends (w := 2 * sphereHeight + 1 / 10)
        ⟨by linarith, by linarith⟩ 1).2.1 rfl).symm
    · exact ((snakeBranch_ends ⟨by linarith, by linarith⟩ 4).2.2.1
        (show 2 * sphereHeight - peakHeight ≤ 2 * sphereHeight + 1 / 20 by linarith)).trans hy.1
    · exact hy.2.trans_eq ((snakeBranch_ends (w := 2 * sphereHeight + 1 / 10)
        ⟨by linarith, by linarith⟩ 4).2.1 rfl).symm
  · intro k hk
    have hk2 : k < 2 := by simpa [hturnB] using hk
    have hlen : (turnedLabel l n).bottom.length = 2 := by rw [hturnB]; rfl
    rw [hc1]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine (snakeBranch_point_level ⟨by linarith, by linarith⟩ 1).trans ?_
      rw [e1, ← hc1]
      ext i
      fin_cases i <;> simp [flatCoupon, squareCorner, CouponLabel.portPoint, hlen]
      norm_num
    · refine (snakeBranch_point_level ⟨by linarith, by linarith⟩ 4).trans ?_
      rw [e2, ← hc1]
      ext i
      fin_cases i <;> simp [flatCoupon, squareCorner, CouponLabel.portPoint, hlen]
      norm_num
  · intro k hk
    exact absurd hk (by simp [hturnT])
  · rw [h.coupons_cube]; exact .inr rfl
  · intro x hx p hp
    rcases h.coupon_level hx p hp with ⟨-, e, -⟩ | ⟨e, -⟩
    · linarith
    · exact e
  · intro i hi y hy
    rw [hc2, hc1] at hy
    obtain rfl := List.mem_singleton.1 hi
    rw [hc0]
    exact (hl.snakeBranch_outside (snakeHeight_mem_Icc hy (by linarith) (by linarith)).1).1
  · intro i hi y hy
    rw [hc2, hc1] at hy
    rw [hc0]
    rcases List.mem_pair.1 hi with rfl | rfl
    · exact hl.snakeBranch_right_of_square.2 hy
    · exact (hl.snakeBranch_outside (snakeHeight_mem_Icc hy (by linarith) (by linarith)).1).2

/-- At the top, the three vertical strands. -/
private theorem isWordPicture_top (hl : IsLowerLanes o d r f) (hl0 : l ≠ 0) :
    IsWordPicture (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)))) []
      [(colour l (-l) n 0, false), (colour l (-l) n 4, false), (colour l (-l) n 0, true)]
      (snakeLevel (2 * sphereHeight + 1 / 2)) (snakeLevel (3 * sphereHeight + 1)) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hslab := hl.isSlab_snake (l := l) (n := n) (L := [0, 5, 6]) (M := []) (R := [])
    (u := 2 * sphereHeight + 1 / 2) (v := 3 * sphereHeight + 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by
      simp [snakeSpan]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    (by simp [List.pairwise_cons]) (.inr (.inl (by linarith))) (.inr (.inl (by linarith)))
    (fun k hk hk' ↦ by fin_cases k <;> simp [snakeSpan] at hk hk' ⊢ <;> linarith)
  refine (h.isBranched_cube hl hl0).isWordPicture_nil [0, 5, 6] rfl hslab.left_spans
    hslab.left_sorted (fun i y hy hi ↦ (hslab.exhaustive i y hy hi).elim id (by simp))
    fun x hx p hp ↦ ?_
  rcases h.coupon_level hx p hp with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> linarith

/-- The picture in the cube shows the slices of the snake. -/
theorem isWordPicture_cube (hl : IsLowerLanes o d r f) (hl0 : l ≠ 0) :
    IsWordPicture (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))))
      (snakeSlices l n) (snakeEnds l n) (-1) 1 := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  have hmono := strictMono_snakeLevel
  have s₁ := h.isSlice_square hl hl0
  have s₅ := h.isWordPicture_top hl hl0
  rw [snakeLevel_bottom] at s₁
  rw [snakeLevel_top] at s₅
  have htgt : (turnedLabel l n).top = [] := by
    show (label l (-l) n).bottom = []
    rw [RoundPants.label_bottom, if_pos (add_neg_cancel l)]
  have hbot : ∀ {w}, -sphereHeight - 1 < w → -1 < snakeLevel w := fun hw ↦
    snakeLevel_bottom.symm.trans_lt (hmono hw)
  have htop : ∀ {w}, w < 3 * sphereHeight + 1 → snakeLevel w < 1 := fun hw ↦
    (hmono hw).trans_eq snakeLevel_top
  refine ⟨_, ⟨hbot ?_, htop ?_⟩, s₁, _, ⟨hmono ?_, htop ?_⟩, h.isSlice_peak hl hl0, _,
    ⟨hmono ?_, htop ?_⟩, h.isSlice_trough hl hl0, _, ⟨hmono ?_, htop ?_⟩,
    h.isSlice_turned hl hl0,
    by simpa [SlicedTangle.Slice.tgt, SlicedTangle.Generator.tgt, htgt] using s₅⟩ <;> linarith

end IsSnakePicture

end Canon.PantsShell

end
