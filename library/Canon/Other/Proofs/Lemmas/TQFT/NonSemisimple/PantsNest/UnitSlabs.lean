import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabPictures
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitArcs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitEvaluation

/-!
# The word of the drawing of pants with a ball

Below the height of the top of the shell the drawing of the pants with the shell and the ball is
that of the nesting with the shell on the left, with the coupon and the minimum of the outer arch;
above it the lowest point of the arc of the ball is the maximum that closes the zigzag.

## Main results

* `Canon.RoundPants.restrict_upper_eq`, `Canon.RoundPants.isDrawing_unitViewed`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (IsDrawing IsSlab IsSlice IsWordPicture RibbonPicture SpacePicture closedBox)
open UnrolledWeightModule (lineEnds degreeIndices fusionGenerator fusionGenerator_congr
  highestWeightModule unitDiagram unitSlices unitEnds)
open SlicedTangle (Slice Generator)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {l : ℤ} {r : ℕ} [r.AtLeastTwo]

/-- A present band of the inner pants stays below the top of the shell. -/
theorem movedCurve_inner_le {i : Fin 7} (hq : bandDegree false l 0 0 (.inl (true, i)) ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (bandLo (.inl (true, i))) (bandHi (.inl (true, i)))) :
    movedCurve false l 0 0 (.inl (true, i)) t 2 ≤ 3 / 5 := by
  rcases band_regime (σ := false) (k := l) (l := 0) (p := 0) ht with ⟨hn, hc⟩ |
      ⟨i', m, -, ρ, hρ, hs⟩ | ⟨m, e, -⟩
  · rw [movedCurve, nestMove_of_between false hn.le fun i ↦ (hc i).le]
    have h := coreZ_band_bounds (offsets_mem false l 0 0).2 ht
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
      simp [bandDegree, branchletDegree, innerDegrees, arcAt, legDegree] at hq <;>
      simp [nestSlide, bandCurve, core, inner_shrink_eq] at h ⊢ <;> linarith [h.2]
  · have h0 : 0 ≤ ρ := le_trans (by norm_num) hρ.1
    rw [movedCurve, hs.curve_eq, (nestMove_inner_spoke false i' m h0 (by linarith [hρ.2])).1]
    obtain ⟨⟨hg0, hg1⟩, -⟩ := stretch_bounds h0
    simp [nestCentre]
    nlinarith [(markDir_one_pos m).2, hρ.2, (markDir_one_pos m).1]
  · simp [outerEndBand] at e

/-- In a slab below the height of the top of the shell the drawing is that of the nesting. -/
theorem restrict_upper_eq {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : ∀ z ∈ U, z 1 ≤ viewY 1) :
    ((unitViewed l r).restrict closedBox).restrict U =
      ((viewedPicture false l 0 0 r).restrict closedBox).restrict U := by
  refine Prod.ext (Set.ext fun d ↦ ⟨fun ⟨⟨hd, hbox⟩, hdU⟩ ↦ ?_, fun ⟨⟨hd, hbox⟩, hdU⟩ ↦ ?_⟩)
    (Set.ext fun c ↦ ⟨fun ⟨hc, hcU⟩ ↦ ?_, fun ⟨hc, q, hq⟩ ↦ ?_⟩)
  · rcases (mem_ribbons_unitViewed l r).1 hd with ⟨q, h⟩ | ⟨t, ht, a, -, rfl⟩
    · exact ⟨⟨(mem_ribbons_viewedPicture false l 0 0 r).2 ⟨q.1.1, q.1.2, h⟩, hbox⟩, hdU⟩
    · exfalso
      have h : viewedMove false (holeArc t) 1 ≤ viewY 1 := hU _ hdU
      rw [viewedMove_holeArc ht] at h
      simp [viewY] at h
      linarith [(holeArc_bounds ht).2.2]
  · obtain ⟨q, hq, t, ht, a, ha, rfl⟩ := (mem_ribbons_viewedPicture false l 0 0 r).1 hd
    refine ⟨⟨(mem_ribbons_unitViewed l r).2
      (.inl ⟨⟨⟨q, hq⟩, fun i hi ↦ ?_⟩, t, ht, a, ha, rfl⟩), hbox⟩, hdU⟩
    simp only at hi
    subst hi
    have h : viewedCurve false l 0 0 (.inl (true, i)) t 1 ≤ viewY 1 := hU _ hdU
    rw [viewedCurve_one] at h
    linarith [strictAnti_viewY.le_iff_ge.1 h, movedCurve_inner_le hq ht]
  · rw [coupons_unit_box] at hc
    refine ⟨?_, hcU⟩
    rw [coupons_box]
    exact .inl hc
  · refine ⟨?_, q, hq⟩
    rcases preHeight_coupons (coupons_box false l 0 0 r) hc q with ⟨rfl, -⟩ | ⟨-, h⟩
    · rw [coupons_unit_box]
      rfl
    · have := hU _ hq
      simp only [viewY, preHeight, mem_Icc] at this h
      linarith

/-- The present branches among a list of branchlets. -/
def unitPresent (l : ℤ) (L : List (Fin 7)) : List (UnitStrand l) :=
  L.filterMap fun j ↦ if h : strandDegree false l 0 0 (.inl j) ≠ 0 then some ⟨j, h⟩ else none

theorem mem_unitPresent {L : List (Fin 7)} {x : UnitStrand l} :
    x ∈ unitPresent l L ↔ x.1 ∈ L := by
  simp only [unitPresent, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, e⟩
    split_ifs at e
    cases Option.some.inj e
    exact hs
  · exact fun h ↦ ⟨x.1, h, dif_pos x.2⟩

theorem pairwise_unitPresent {R : Fin 7 → Fin 7 → Prop} {L : List (Fin 7)}
    (h : L.Pairwise R) : (unitPresent l L).Pairwise fun x x' ↦ R x.1 x'.1 := by
  rw [unitPresent, List.pairwise_filterMap]
  exact h.imp fun {a b} hab x hx x' hx' ↦ by
    split_ifs at hx hx'
    cases Option.some.inj hx
    cases Option.some.inj hx'
    exact hab

theorem tips_unitPresent_side :
    (unitPresent l [2, 1, 0]).map (fun x ↦ (unitBranch l r x).tip) = unitEnds r l := by
  rw [unitEnds, lineEnds_degreeIndices]
  by_cases h : l = 0 <;>
    simp [unitPresent, unitBranch, strandDegree_unit, strandColour, branchletColour, colour,
      outerDegrees, arcAt, rises, h]

/-- The order of the branches below the shell's top. -/
theorem unitBranch_lt_low {s s' : UnitStrand l} (h : unitRank s'.1 < unitRank s.1) {zhi y : ℝ}
    (hzhi : zhi ≤ 1) (hy1 : preHeight y ≤ zhi)
    (hy : y ∈ Icc (unitBranch l r s).lo (unitBranch l r s).hi)
    (hy' : y ∈ Icc (unitBranch l r s').lo (unitBranch l r s').hi)
    (h46 : s'.1 = 4 → s.1 = 6 → 3 / 10 < preHeight y) :
    (unitBranch l r s).point y 0 < (unitBranch l r s').point y 0 :=
  unitBranch_lt h hy hy' (fun _ _ ↦ by linarith) h46

theorem unitBranch_spans {zlo zhi : ℝ} (hz : 7 / 50 ≤ zlo ∧ zhi ≤ 29 / 10) {x : UnitStrand l}
    (hlo : unitLo x.1 ≤ zlo) (hhi : zhi ≤ chainHi (.inl x.1)) :
    (unitBranch l r x).lo ≤ viewY zhi ∧ viewY zlo ≤ (unitBranch l r x).hi := by
  simp only [unitBranch, viewY]
  obtain ⟨hz1, hz2⟩ := hz
  exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩

/-- Near the shell the branches of the three radii stand in the order of the ends. -/
theorem isSlab_low {zlo zhi : ℝ} (hz : 7 / 50 ≤ zlo ∧ zlo ≤ zhi ∧ zhi ≤ 1)
    {M : List (Fin 7)} (hM : M = [6, 4] ∨ M = [] ∧ zhi < 3 / 10) :
    IsSlab (unitBranch l r) [] (unitPresent l M) (unitPresent l [2, 1, 0])
      (viewY zhi) (viewY zlo) := by
  have hin : ∀ x : UnitStrand l, x.1 ∈ [(2 : Fin 7), 1, 0] → ∀ y ∈ Icc (viewY zhi) (viewY zlo),
      y ∈ Icc (unitBranch l r x).lo (unitBranch l r x).hi := fun x hx y hy ↦ by
    have h12 : unitLo x.1 ≤ zlo ∧ zhi ≤ chainHi (.inl x.1) := by
      simp at hx
      rcases hx with e | e | e <;>
        simp [e, unitLo, IsBallSide, chainLo, chainHi, under, nestBottom, nestTop', squareHalf] <;>
        constructor <;> linarith [hz.1, hz.2.2]
    obtain ⟨h3, h4⟩ := unitBranch_spans (r := r) ⟨hz.1, hz.2.2.trans (by norm_num)⟩ h12.1 h12.2
    exact ⟨h3.trans hy.1, hy.2.trans h4⟩
  have hrow : [(2 : Fin 7), 1, 0].Pairwise fun j j' ↦ unitRank j' < unitRank j := by
    simp [unitRank_eq]
  have mR : ∀ {x : UnitStrand l}, x ∈ unitPresent l [2, 1, 0] → x.1 ∈ [(2 : Fin 7), 1, 0] :=
    fun h ↦ mem_unitPresent.1 h
  refine
    { left_spans := fun x hx ↦ absurd hx List.not_mem_nil
      right_spans := fun x hx ↦ ?_
      left_sorted := List.Pairwise.nil
      right_sorted := (pairwise_unitPresent hrow).imp_of_mem fun {x x'} hx hx' h y hy ↦
        unitBranch_lt_low h hz.2.2 (preHeight_mem hy).2 (hin _ (mR hx) y hy) (hin _ (mR hx') y hy)
          fun e _ ↦ absurd (mR hx') (by simp [e])
      left_middle := fun x hx ↦ absurd hx List.not_mem_nil
      middle_right := fun m hm x hx y hy hym ↦ ?_
      left_right := fun x hx ↦ absurd hx List.not_mem_nil
      exhaustive := fun x y hy hyx ↦ ?_ }
  · exact ⟨(hin x (mR hx) _ ⟨le_rfl, strictAnti_viewY.antitone hz.2.1⟩).1,
      (hin x (mR hx) _ ⟨strictAnti_viewY.antitone hz.2.1, le_rfl⟩).2⟩
  · have hm' := mem_unitPresent.1 hm
    have hx' := mR hx
    refine unitBranch_lt_low ?_ hz.2.2 (preHeight_mem hy).2 hym (hin _ hx' y hy)
      fun e _ ↦ absurd hx' (by simp [e])
    simp at hx'
    rcases hM with rfl | ⟨rfl, -⟩ <;> simp at hm'
    rcases hm' with e | e <;> rcases hx' with e' | e' | e' <;> simp [e, e', unitRank_eq]
  · obtain ⟨h1, h2⟩ := (mem_unitBranch hyx).1
    obtain ⟨h3, h4⟩ := preHeight_mem hy
    have h5 := ne_five x
    right
    rw [mem_unitPresent, mem_unitPresent]
    obtain e | e | e | e | e | e | e := fin_seven x.1 <;> rw [e] at h1 h5 ⊢
    · exact .inr (by simp)
    · exact .inr (by simp)
    · exact .inr (by simp)
    · exfalso
      simp [unitLo, IsBallSide, chainLo, squareHalf] at h1
      linarith [hz.2.2]
    · rcases hM with rfl | ⟨rfl, h⟩
      · exact .inl (by simp)
      · exfalso
        simp [unitLo, IsBallSide] at h1
        linarith
    · exact absurd rfl h5
    · rcases hM with rfl | ⟨rfl, h⟩
      · exact .inl (by simp)
      · exfalso
        simp [unitLo, IsBallSide] at h1
        linarith

/-- The slab of the lowest point of the arc of the ball. -/
theorem isSlice_ballCap :
    IsSlice ((unitViewed l r).restrict closedBox)
      ⟨[], .cap (highestWeightModule r 0, false), unitEnds r l⟩ (viewY 1) (viewY (1 / 5)) := by
  have hslab := isSlab_low (l := l) (r := r) (zlo := 1 / 5) (zhi := 1) (by norm_num)
    (M := [6, 4]) (.inl rfl)
  have h6 : strandDegree false l 0 0 (.inl 6) ≠ 0 := by simp [strandDegree_unit]
  have h4 : strandDegree false l 0 0 (.inl 4) ≠ 0 := by simp [strandDegree_unit]
  set i : UnitStrand l := ⟨6, h6⟩
  set j : UnitStrand l := ⟨4, h4⟩
  rw [show unitPresent l [6, 4] = [i, j] by simp [unitPresent, i, j, strandDegree_unit]] at hslab
  have hm : viewY (3 / 10) ∈ Ioo (viewY 1) (viewY (1 / 5)) :=
    ⟨strictAnti_viewY (by norm_num), strictAnti_viewY (by norm_num)⟩
  have hhi : ∀ x : UnitStrand l, IsBallSide x.1 →
      (unitBranch l r x).lo ≤ viewY 1 ∧ (unitBranch l r x).hi = viewY (3 / 10) := fun x hx ↦ by
    refine ⟨(unitBranch_spans (r := r) (zlo := 3 / 10) ⟨by norm_num, by norm_num⟩
      (by simp [unitLo, hx]) ?_).1, ?_⟩
    · rcases hx with e | e <;> simp [e, chainHi, nestTop'] <;> norm_num
    · simp only [unitBranch, unitLo, if_pos hx]
      exact min_eq_right (by simp only [viewY]; norm_num)
  refine (isBranched_unitViewed l r).isSlice_cap (i := i) (j := j) (m := viewY (3 / 10))
    rfl tips_unitPresent_side hslab hm (fun d hd q hy ↦ ?_) ⟨?_, hhi i (.inr rfl)⟩
    ⟨?_, hhi j (.inl rfl)⟩ ?_ fun y hy ↦ ?_
  · rw [coupons_unit_box] at hd
    rcases preHeight_coupons (coupons_box false l 0 0 r) (d := d)
      (by rw [coupons_box]; exact .inl hd) q with ⟨-, h⟩ | ⟨e, -⟩
    · linarith [h.1, (preHeight_mem hy).2]
    · have h' := preHeight_flatCoupon (c := outerCorner) (w := 10 / 79) (zt := 11 / 4) (zb := 9 / 4)
        (by simp [outerCorner]) (by norm_num) q
      rw [show (50 / 69 * (11 / 4 - 9 / 4) : ℝ) = 25 / 69 by norm_num] at h'
      rw [mem_singleton_iff.1 hd] at hy
      linarith [h'.1, (preHeight_mem hy).2]
  · simp [unitBranch, i, strandColour, branchletColour, colour, arcAt, rises]
  · simp [unitBranch, j, strandColour, branchletColour, colour, arcAt, rises, TangleEnd.flip]
  · simp only [unitBranch, i, j, preHeight_viewY]
    congr 2
    have hx : ∀ x : Fin 7, IsBallSide x → unitX l x (3 / 10) = holeArc (1 / 2) 0 := fun x hx ↦ by
      rw [unitX, if_pos ⟨hx, by norm_num⟩]
      have h : holeArc (1 / 2) 2 = 3 / 10 := by simp [holeArc, bend]; norm_num
      rw [← h]
      exact holeX_of_param (ballHalf_cases x)
        (by rcases ballHalf_cases x with e | e <;> simp [e, span] <;> norm_num)
    rw [hx 6 (.inr rfl), hx 4 (.inl rfl)]
  · obtain ⟨hy1, hy2⟩ := hy
    have hlow : 3 / 10 < preHeight y := by
      simp only [viewY, preHeight] at hy2 ⊢
      linarith
    have h1 : preHeight y ≤ 1 := by
      simp only [viewY, preHeight] at hy1 ⊢
      linarith
    exact unitBranch_lt_low (by simp [i, j, unitRank_eq]) le_rfl h1
      ⟨(hhi i (.inr rfl)).1.trans hy1, hy2.le.trans (hhi i (.inr rfl)).2.ge⟩
      ⟨(hhi j (.inl rfl)).1.trans hy1, hy2.le.trans (hhi j (.inl rfl)).2.ge⟩ fun _ _ ↦ hlow

variable (l r)

/-- In the cube the pants with the shell and the ball show the diagram of the zigzag. -/
theorem isDrawing_unitViewed :
    IsDrawing ((unitViewed l r).restrict closedBox) (unitDiagram r l) := by
  refine ⟨bounds_unit_box l r, ?_, isOfArcs_unitViewed l r⟩
  have hN := isBranched_viewedPicture false l 0 0 r
  have hQ := coupons_box false l 0 0 r
  set N := (viewedPicture false l 0 0 r).restrict closedBox
  set P := (unitViewed l r).restrict closedBox
  have transfer : ∀ {x : Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
      {u v : ℝ}, 1 ≤ u → IsSlice N x (viewY v) (viewY u) → IsSlice P x (viewY v) (viewY u) :=
    fun {x u v} hu h ↦ Skein.RibbonLevel.isSlice_congr
      (restrict_upper_eq fun z hz ↦ hz.2.trans (strictAnti_viewY.antitone hu)).symm h
  let tips := fun L ↦ (present false l 0 0 L).map fun x ↦ (nestBranch false l 0 0 r x).tip
  have hw : IsWordPicture P
      [⟨tips [.inl 6], .coupon (outerLabel false l 0 0 r).box, tips [.inl 0]⟩,
        ⟨tips [.inl 6, .inl 5], .cup (highestWeightModule r 0, true), tips [.inl 1, .inl 0]⟩,
        ⟨[], .cap (highestWeightModule r 0, false), unitEnds r l⟩] (unitEnds r l) (-1) 1 := by
    have e : (-1 : ℝ) = viewY (29 / 10) ∧ (1 : ℝ) = viewY (7 / 50) := by
      simp only [viewY]; norm_num
    rw [e.1, e.2]
    have hmem : ∀ {u v : ℝ}, 7 / 50 < u → u < v → viewY u ∈ Ioo (viewY v) (viewY (7 / 50)) :=
      fun h h' ↦ ⟨strictAnti_viewY h', strictAnti_viewY h⟩
    refine ⟨_, hmem (by norm_num) (by norm_num),
      transfer (by norm_num) (isSlice_outerSquare hN hQ),
      viewY 1, hmem (by norm_num) (by norm_num), transfer le_rfl ?_,
      viewY (1 / 5), hmem (by norm_num) (by norm_num), isSlice_ballCap, ?_⟩
    · refine isSlice_nestCup hN hQ (sr := .inl 4) (sl := .inl 2) (zm := 3 / 2)
        (.inl ⟨rfl, rfl, rfl⟩) ⟨by norm_num, by norm_num⟩ (by norm_num) (.inr (by norm_num))
        ?_ ?_ ?_ fun q h1 h2 ↦ ?_
      · simp [chainLo, chainHi, under, nestBottom, nestTop', squareHalf]
        norm_num
      · simp [rank]
      · simp [rank]
      · rcases q with j | q
        · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
            simp [chainLo, squareHalf] at h1 ⊢
          all_goals linarith
        · obtain rfl | rfl | rfl | rfl := fin_four q <;>
            simp [chainHi, squareHalf] at h2 ⊢ <;> linarith
    · have hslab := isSlab_low (l := l) (r := r) (zlo := 7 / 50) (zhi := 1 / 5) (by norm_num)
        (M := []) (.inr ⟨rfl, by norm_num⟩)
      refine (isBranched_unitViewed l r).isWordPicture_nil _ ?_ hslab.right_spans
        hslab.right_sorted (fun i y hy hi ↦ ?_) fun d hd q hy ↦ ?_
      · rw [tips_unitPresent_side]
        simp [Slice.tgt, Generator.tgt]
      · simpa [unitPresent] using hslab.exhaustive i y hy hi
      · rw [coupons_unit_box] at hd
        rw [mem_singleton_iff.1 hd] at hy
        have h' := preHeight_flatCoupon (c := outerCorner) (w := 10 / 79) (zt := 11 / 4)
          (zb := 9 / 4) (by simp [outerCorner]) (by norm_num) q
        rw [show (50 / 69 * (11 / 4 - 9 / 4) : ℝ) = 25 / 69 by norm_num] at h'
        linarith [h'.1, (preHeight_mem hy).2]
  show IsWordPicture P (unitSlices r l) (unitEnds r l) (-1) 1
  convert hw using 2
  simp only [unitSlices, tips, present_cons_cons, List.map_append, tips_present_singleton,
    lineEnds_degreeIndices, unitEnds]
  simp [strandDegree, branchletDegree, strandColour, branchletColour, strandRises, rises, arcAt,
    legDegree, colour, outerDegrees, outerLabel]
  exact fusionGenerator_congr (r := r) (s' := degreeIndices r [l + 0])
    (t' := degreeIndices r [0, l]) (by simp) (by simp [degreeIndices]) rfl

end Canon.RoundPants

end
