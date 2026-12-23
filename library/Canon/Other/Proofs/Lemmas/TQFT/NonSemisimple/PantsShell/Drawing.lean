import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeSlabs

/-!
# The snake is drawn by its four slices

In a chart across it a snake picture is a drawing of the coupon of the pants, a maximum, a minimum
and the coupon turned over, between straight rows at the three places of the sphere; outside the
chart it is the straight cylinder.

## Main results

* `Canon.PantsShell.exists_snakeDrawing`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.PantsShell

open RoundPants (colour)
open DecoratedSurface (gradingSphere gradingSlots)
open Skein (RibbonPicture SpacePicture RibbonPoint closedBox columnBox coord IsDrawing
  IsStraightRow)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} [n.AtLeastTwo] {l : ℤ} {o d r f : ℝ → ℝ}

/-- Below the net and above it the strands are the outer one, the leg and the middle one. -/
theorem IsLowerLanes.snakeLane_outside (hl : IsLowerLanes o d r f) {k : Fin 7} {w : ℝ}
    (hI : w ∈ Ioo snakeLow snakeHigh) (hout : w < -sphereHeight ∨ 3 * sphereHeight < w)
    (hk : w ∈ Icc (snakeSpan k).1 (snakeSpan k).2) :
    w ∈ Ioo (snakeSpan k).1 (snakeSpan k).2 ∧ ∃ j : Fin 3,
      snakeLane o d r f k w = ![outerLane, legLane, middleLane] j ∧
      snakeTip l n k = (snakeEnds l n).get (Fin.cast rfl j) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow : snakeLow + 8 * (2 * sphereHeight + 1) = sphereHeight := sub_add_cancel _ _
  have hhigh : snakeHigh = sphereHeight + 8 * (2 * sphereHeight + 1) := rfl
  have hfold : snakeFold w ∈ Icc snakeLow (-sphereHeight) := by
    rcases hout with hw | hw
    · rw [snakeFold_of_le (by linarith)]
      exact ⟨hI.1.le, hw.le⟩
    · rw [snakeFold, min_eq_right (by linarith)]
      constructor <;> linarith [hI.2]
  refine ⟨⟨hk.1.lt_of_ne fun e ↦ ?_, hk.2.lt_of_ne fun e ↦ ?_⟩, ?_⟩
  · fin_cases k <;> simp [snakeSpan] at e <;> rcases hout with h | h <;> linarith [hI.1, hI.2]
  · fin_cases k <;> simp [snakeSpan] at e <;> rcases hout with h | h <;> linarith [hI.1, hI.2]
  fin_cases k <;> simp [snakeSpan] at hk
  · exact ⟨0, hl.outer_low _ hfold, rfl⟩
  · rcases hout with h | h <;> linarith [hk.1, hk.2]
  · rcases hout with h | h <;> linarith [hk.1, hk.2]
  · exact ⟨1, hl.falling_low _ hfold, rfl⟩
  · rcases hout with h | h <;> linarith [hk.1, hk.2]
  · exact ⟨1, hl.falling_low _ hfold, rfl⟩
  · exact ⟨2, rfl, rfl⟩

/-- Each of those three lanes is that of a strand there. -/
theorem IsLowerLanes.exists_strand_outside (hl : IsLowerLanes o d r f) (j : Fin 3) {w : ℝ}
    (hI : w ∈ Ioo snakeLow snakeHigh) (hout : w < -sphereHeight ∨ 3 * sphereHeight < w) :
    ∃ k, w ∈ Icc (snakeSpan k).1 (snakeSpan k).2 ∧
      snakeLane o d r f k w = ![outerLane, legLane, middleLane] j := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow : snakeLow + 8 * (2 * sphereHeight + 1) = sphereHeight := sub_add_cancel _ _
  have hhigh : snakeHigh = sphereHeight + 8 * (2 * sphereHeight + 1) := rfl
  have hfold : snakeFold w ∈ Icc snakeLow (-sphereHeight) := by
    rcases hout with hw | hw
    · rw [snakeFold_of_le (by linarith)]
      exact ⟨hI.1.le, hw.le⟩
    · rw [snakeFold, min_eq_right (by linarith)]
      constructor <;> linarith [hI.2]
  fin_cases j
  · exact ⟨0, Ioo_subset_Icc_self hI, hl.outer_low _ hfold⟩
  · rcases hout with hw | hw
    · exact ⟨3, ⟨hI.1.le, by show w ≤ peakHeight; linarith⟩, hl.falling_low _ hfold⟩
    · exact ⟨5, ⟨by show 2 * sphereHeight - peakHeight ≤ w; linarith, hI.2.le⟩,
        hl.falling_low _ hfold⟩
  · exact ⟨6, Ioo_subset_Icc_self hI, rfl⟩

/-- Beyond the cube the heights are beyond the net. -/
theorem snakeHeight_outside {y : ℝ} :
    (y ≤ -1 → snakeHeight y < -sphereHeight) ∧ (1 ≤ y → 3 * sphereHeight < snakeHeight y) := by
  have h1 := snakeHeight_of_abs_le (show |(-1 : ℝ)| ≤ 1 by norm_num)
  have h2 := snakeHeight_of_abs_le (show |(1 : ℝ)| ≤ 1 by norm_num)
  constructor <;> intro hy
  · linarith [strictMono_snakeHeight.monotone hy, sphereHeight_pos]
  · linarith [strictMono_snakeHeight.monotone hy, sphereHeight_pos]

variable {S : DecoratedCobordism (gradingSphere n l)
    ((DecoratedSurface.empty n).disjointUnion (gradingSphere n l))}
  {ι : S.Carrier → E3}

/-- The squares lie in the cube, at heights of the net. -/
theorem IsSnakePicture.coupon_mem_cube (h : IsSnakePicture S ι) {c}
    (hc : c ∈ ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).coupons)
    (p : Icc (0 : ℝ × ℝ) 1) :
    c.1 p ∈ snakeChart '' closedBox ∧
      Real.log ‖c.1 p‖ ∈ Ioo (-sphereHeight) (3 * sphereHeight) := by
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hc
  obtain ⟨η, e, him, hu, hw⟩ := h.coupon_bounds i p.2
  change ι (S.graph.coupon i p) ∈ _ ∧ Real.log ‖ι (S.graph.coupon i p)‖ ∈ _
  rw [e, norm_slicePoint, slicePoint_mem_cube_iff him hu.le]
  exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, hw⟩

/-- Beyond the cube the snake pulled back is a straight row. -/
theorem IsSnakePicture.isStraightRow_pulled (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f)
    (hl0 : l ≠ 0) {A B a b : ℝ} (hA : A ≤ a) (hB : b ≤ B) (hab : b ≤ -1 ∨ 1 ≤ a) :
    IsStraightRow ((((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).restrict
        (snakeChart '' columnBox A B)).map snakeInv :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)))
      (snakeEnds l n) snakePlace a b := by
  have hout : ∀ y ∈ Icc a b,
      snakeHeight y < -sphereHeight ∨ 3 * sphereHeight < snakeHeight y := fun y hy ↦
    hab.imp (fun e ↦ snakeHeight_outside.1 (hy.2.trans e))
      fun e ↦ snakeHeight_outside.2 (e.trans hy.1)
  have key : ∀ j : Fin 3, ∀ y ∈ Icc a b, !₂[snakePlace j, y, 0] ∈
      ((((RibbonPicture.ofGraph S.graph).map ι :
        SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).restrict
          (snakeChart '' columnBox A B)).map snakeInv :
        SpacePicture (UnrolledWeightModule n)
          (CouponColour (UnrolledWeightModule n))).ribbonSet := by
    intro j y hy
    obtain ⟨k, hk, hlane⟩ := hl.exists_strand_outside j (snakeHeight_mem y) (hout y hy)
    obtain ⟨x, hx, he⟩ := h.strand_subset hl hl0 hk
    have hz : snakeChart !₂[snakePlace j, y, 0] = x.framed.proj := by
      rw [show x.framed.proj = _ from he, hlane, ← one_sub_lane_eq_snakePlace]
      exact snakeChart_place
    refine ⟨_, ⟨x, ⟨hx, ?_⟩, rfl⟩, ?_⟩
    · rw [← hz]
      refine mem_image_of_mem _ ⟨?_, by simp, ?_⟩
      · simpa using (abs_snakePlace_lt j).le
      · simpa using ⟨hA.trans hy.1, hy.2.trans hB⟩
    · show snakeInv x.framed.proj = _
      rw [← hz, snakeInv_snakeChart]
  refine ⟨strictMono_snakePlace, abs_snakePlace_lt, eq_empty_iff_forall_notMem.2 ?_,
    fun j y hy ↦ key j y hy, ?_⟩
  · rintro _ ⟨⟨c, ⟨hc, -⟩, rfl⟩, p, hp⟩
    obtain ⟨⟨z, -, hz⟩, hw⟩ := h.coupon_mem_cube hc p
    rw [← hz, norm_snakeChart, Real.log_exp] at hw
    have hp : snakeInv (c.1 p) ∈ columnBox a b := hp
    rw [← hz, snakeInv_snakeChart] at hp
    rcases hout _ hp.2.2 with e | e <;> linarith [hw.1, hw.2]
  · rintro _ ⟨x, ⟨hx, z, -, hz⟩, rfl⟩ hm
    have hm : snakeInv x.framed.proj ∈ columnBox a b := hm
    rw [← hz, snakeInv_snakeChart] at hm
    obtain ⟨hfl, h2, h0, k, hk, hpt, hcol, hs⟩ := h.pulled_spec hl hx hz.symm
    obtain ⟨hint, j, hlane, htip⟩ :=
      hl.snakeLane_outside (l := l) (n := n) (snakeHeight_mem _) (hout _ hm.2.2) hk
    refine ⟨j, ?_, ?_, hfl, ?_, h0 (hout _ hm.2.2), h2⟩
    · show snakeInv x.framed.proj 0 = _
      rw [← hz, snakeInv_snakeChart, hpt, ← one_sub_lane_eq_snakePlace, ← hlane]
      simp [snakeBranch]
    · show snakeInv x.framed.proj 2 = _
      rw [← hz, snakeInv_snakeChart, hpt]
      simp [snakeBranch]
    · refine ⟨hcol.trans (congrArg Prod.fst htip), ?_⟩
      rw [show ((snakeEnds l n).get j).2 = (snakeTip l n k).2 from congrArg Prod.snd htip.symm]
      exact hs hint

/-- The part in the cube of the snake pulled back is a drawing of its four slices. -/
theorem IsSnakePicture.isDrawing_cube (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f)
    (hl0 : l ≠ 0)
    {T : SlicedTangle (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))
      (snakeEnds l n) (snakeEnds l n)} (hT : T.slices = snakeSlices l n) :
    IsDrawing (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)))) T := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  refine ⟨?_, hT ▸ h.isWordPicture_cube hl hl0, h.isOfArcs_cube hl⟩
  rintro z (⟨x, hx, rfl⟩ | hz)
  · obtain ⟨-, k, y, hy, e, -⟩ := h.cube_spec hl hx
    obtain ⟨hy1, hk⟩ := snakeHeight_mem_span hy
    obtain ⟨hu0, hu8⟩ := hl.snakeLane_bounds hk
    show |x.framed.proj 0| < 1 ∧ |x.framed.proj 1| ≤ 1 ∧ |x.framed.proj 2| < 1
    rw [e]
    simpa [snakeBranch, abs_lt, hy1] using ⟨by linarith, by linarith⟩
  · simp only [mem_iUnion, mem_range] at hz
    obtain ⟨c, hc, p, rfl⟩ := hz
    rw [h.coupons_cube] at hc
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := p.2
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2
    have hw : ∀ w ∈ Icc (-1 / 2 : ℝ) (3 * sphereHeight),
        |snakeLevel w + squareHeight * p.1.2| ≤ 1 := by
      intro w hw
      obtain ⟨-, hc1, hc2⟩ := squareCorner_apply w
      have e1 := (snakeLevel_mem_iff (w := w)).2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have e2 := (snakeLevel_mem_iff (w := w + 1 / 5)).2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have h5 := squareHeight_pos
      rw [abs_le]
      constructor <;>
        nlinarith [e1.1, e2.2, mul_nonneg h5.le a2, mul_le_mul_of_nonneg_left b2 h5.le]
    rcases hc with rfl | rfl <;> simp [Skein.flatCoupon, squareCorner, abs_lt]
    · exact ⟨⟨by linarith, by linarith⟩, by simpa using hw _ ⟨by norm_num, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, by simpa using hw _ ⟨by linarith, by linarith⟩⟩

/-- A strand off the straight lanes is at a height of the net. -/
theorem IsSnakePicture.mem_cube_of_not_lane (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f)
    {q} (hq : q ∈ S.graph.strandsAlong (𝓡 3) ι univ)
    (hne : ¬∃ i, ∃ w ∈ laneHeights, q = laneStrand l i w) :
    q.2.1.proj ∈ snakeChart '' closedBox := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨η, ζ, a, him, -, -, hp, -, -, ⟨k, hk, hlane, -, -⟩, -, -⟩ := h.strand_spec hl hq
  have hnet : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      Real.log ‖shellArc (RoundPants.slot l (-l) i) t‖ ∈ Icc (-sphereHeight) sphereHeight :=
    fun i t ht ↦ hl.log_norm_net_mem (slot_ne_three l i) ht
  have hcap : ∀ t ∈ Icc (0 : ℝ) 1, Real.log ‖shellCap t‖ ∈ Icc (-sphereHeight) sphereHeight :=
    fun t ht ↦ (hl.outer_arc shellCap (.inr (.inr rfl)) t ht).1
  have hnorm : ∀ {χ : ℂ}, q.2.1.proj = slicePoint χ → Real.log ‖η‖ = Real.log ‖χ‖ := fun e ↦ by
    rw [slicePoint_injective (hp.symm.trans e)]
  have hw : Real.log ‖η‖ ∈ Icc (-sphereHeight) (3 * sphereHeight) := by
    rcases (h.strands q hq).resolve_left hne with
      (⟨i, t, ht, e, -⟩ | ⟨t, ht, e, -⟩) | (⟨i, t, ht, e, -⟩ | ⟨t, ht, e, -⟩) <;> rw [hnorm e]
    · exact ⟨(hnet i t ht).1, by linarith [(hnet i t ht).2]⟩
    · exact ⟨(hcap t ht).1, by linarith [(hcap t ht).2]⟩
    · rw [log_norm_turnSlice (im_shellArc_pos (slot_ne_three l i) t).ne']
      constructor <;> linarith [(hnet i t ht).1, (hnet i t ht).2]
    · rw [log_norm_turnSlice (im_shellCap_pos ht).ne']
      constructor <;> linarith [(hcap t ht).1, (hcap t ht).2]
  rw [hp]
  refine (slicePoint_mem_cube_iff him ?_).2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rw [← hlane]
  exact (hl.snakeLane_bounds hk).2.le

/-- Off the cube the snake is the straight cylinder. -/
theorem IsSnakePicture.restrict_compl_cube (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f) :
    ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).restrict
        (snakeChart '' closedBox)ᶜ =
    ((RibbonPicture.ofGraph (gradingSphere n l).identityCylinder.graph).map
        (fun q : (gradingSphere n l).identityCylinder.Carrier ↦ cylinderMap snakeLow snakeHigh q) :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).restrict
        (snakeChart '' closedBox)ᶜ := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  refine Prod.ext (Set.ext fun x ↦ and_congr_left fun hx ↦ ?_) (Set.ext fun c ↦ ?_)
  · rw [mem_ribbons_map_ofGraph, mem_ribbons_cylinderMap (by linarith)]
    constructor
    · rintro ⟨q, hq, hf, hc, hd, hv⟩
      have hp : q.2.1.proj ∉ snakeChart '' closedBox := fun e ↦ hx (by rwa [hf])
      obtain ⟨i, w, hw, rfl⟩ := not_not.1 fun hne ↦ hp (h.mem_cube_of_not_lane hl hq hne)
      refine ⟨i, w, ?_, hf, hc, hd.trans (congrArg _ hf).symm, hv⟩
      rcases hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> constructor <;> linarith
    · rintro ⟨i, w, hw, hf, hc, hd, hv⟩
      refine ⟨_, h.lane_mem i w (by_contra fun hw' ↦ hx ?_), hf, hc, hd.trans (congrArg _ hf), hv⟩
      obtain ⟨hw1, hw2⟩ : -sphereHeight < w ∧ w < 3 * sphereHeight :=
        ⟨not_le.1 fun e ↦ hw' (.inl ⟨hw.1, e⟩), not_le.1 fun e ↦ hw' (.inr ⟨e, hw.2⟩)⟩
      show x.framed.proj ∈ _
      rw [hf]
      show leftShell w (Subtype.val ((gradingSphere n l).point i).proj) ∈ _
      rw [show leftShell w (Subtype.val ((gradingSphere n l).point i).proj) = _ from
        leftShell_gradingPoint ((gradingSlots l).get i) w]
      obtain ⟨hs1, hs2⟩ := sqrt_three_mem
      have hu : ∀ m : Fin 3, ![outerLane, legLane, middleLane] m ∈ Ioo (0 : ℝ) 8 := fun m ↦ by
        fin_cases m <;> simp [outerLane, legLane, middleLane] <;> linarith
      refine (slicePoint_mem_cube_iff (im_planePos_pos (hu _).1 _) ?_).2 ?_
      · rw [laneOf_planePos]
        exact (hu _).2.le
      · rw [log_norm_planePos]
        constructor <;> linarith
  · exact ⟨fun ⟨hc, p, hp⟩ ↦ absurd (h.coupon_mem_cube hc p).1 hp,
      fun ⟨hc, _⟩ ↦ (notMem_empty c (coupons_cylinderMap.subset hc)).elim⟩

/-- The snake is, in a chart across it, a drawing of its four slices between straight rows, and
the straight cylinder outside the cube, which holds its coupons. -/
theorem exists_snakeDrawing (hl0 : l ≠ 0) (h : IsSnakePicture S ι)
    (T : SlicedTangle (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))
      (snakeEnds l n) (snakeEnds l n)) (hT : T.slices = snakeSlices l n) {δ : ℝ} (hδ : 0 < δ) :
    let F : SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)) :=
      (RibbonPicture.ofGraph S.graph).map ι
    (∃ P, IsDrawing (P.restrict closedBox) T ∧
      IsStraightRow P (snakeEnds l n) snakePlace (-(1 + δ)) (-1) ∧
      IsStraightRow P (snakeEnds l n) snakePlace 1 (1 + δ) ∧
      F.restrict (snakeChart '' columnBox (-(1 + δ)) (1 + δ)) = P.map snakeChart) ∧
    F.restrict (snakeChart '' closedBox)ᶜ =
      ((RibbonPicture.ofGraph (gradingSphere n l).identityCylinder.graph).map
        (fun q : (gradingSphere n l).identityCylinder.Carrier ↦ cylinderMap snakeLow snakeHigh q) :
        SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).restrict
          (snakeChart '' closedBox)ᶜ ∧
    ∀ c ∈ F.coupons, ∀ p, c.1 p ∈ snakeChart '' closedBox := by
  intro F
  obtain ⟨o, d, r, f, hl⟩ := exists_isLowerLanes
  refine ⟨?_, h.restrict_compl_cube hl, fun c hc p ↦ (h.coupon_mem_cube hc p).1⟩
  set U := snakeChart '' columnBox (-(1 + δ)) (1 + δ)
  have hbox : snakeChart '' closedBox ⊆ U := image_mono fun z hz ↦
    ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩
  refine ⟨(F.restrict U).map snakeInv, ?_, h.isStraightRow_pulled hl hl0 le_rfl (by linarith)
    (.inl le_rfl), h.isStraightRow_pulled hl hl0 (by linarith) le_rfl (.inr le_rfl), ?_⟩
  · convert h.isDrawing_cube hl hl0 hT using 1
    rw [RibbonPicture.restrict_map, inCube]
    congr 1
    refine Prod.ext (Set.ext fun x ↦ ⟨?_, fun ⟨hx, hz⟩ ↦ ?_⟩) (Set.ext fun c ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨hx, z, -, hz⟩, hm⟩
      refine ⟨hx, z, ?_, hz⟩
      rwa [mem_preimage, ← hz, snakeInv_snakeChart] at hm
    · obtain ⟨z, hzb, hz'⟩ := hz
      refine ⟨⟨hx, hbox ⟨z, hzb, hz'⟩⟩, ?_⟩
      rwa [mem_preimage, ← hz', snakeInv_snakeChart]
    · exact fun ⟨⟨hc, p, _⟩, _⟩ ↦ ⟨hc, p, (h.coupon_mem_cube hc p).1⟩
    · rintro ⟨hc, p, hp⟩
      refine ⟨⟨hc, p, hbox hp⟩, p, ?_⟩
      obtain ⟨z, hzb, hz'⟩ := hp
      rwa [mem_preimage, ← hz', snakeInv_snakeChart]
  · refine (map_snakeInv_map ?_ fun x hx ↦ ?_).symm
    · rintro _ (⟨x, ⟨-, hx⟩, rfl⟩ | hz)
      · exact image_subset_range _ _ hx
      · simp only [mem_iUnion, mem_range] at hz
        obtain ⟨c, hc, p, rfl⟩ := hz
        exact image_subset_range _ _ (h.coupon_mem_cube hc.1 p).1
    · obtain ⟨η, ζ, a, c, -, -, -, -, hf, hd, -⟩ := h.ribbon_spec hl hx.1
      rw [hf, hd]

end Canon.PantsShell

end
