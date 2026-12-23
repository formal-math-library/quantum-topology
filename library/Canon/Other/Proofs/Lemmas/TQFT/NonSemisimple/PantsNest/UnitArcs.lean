import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.NestCoupons
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitBranches

/-!
# The pants with the ball in the drawing

Moved and seen in the box, the pants with the shell and the ball consist of the bands of the nesting
with the shell on the left, save those of the inner pants, and of the arc of the ball. In the cube
they are arcs that form the branches.

## Main definitions

* `Canon.RoundPants.unitViewed`, `Canon.RoundPants.UnitBand`, `Canon.RoundPants.holePoint`.

## Main results

* `Canon.RoundPants.mem_ribbons_unitViewed`, `Canon.RoundPants.coupons_unitViewed`;
* `Canon.RoundPants.isOfArcs_unitViewed`, `Canon.RoundPants.isBranched_unitViewed`,
  `Canon.RoundPants.bounds_unit_box`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (IsBranched RibbonPicture RibbonPoint SpacePicture closedBox flatCoupon)
open Skein.RibbonExamples (framedPoint)
open DecoratedSurface (gradingSphere gradingColour gradingSlots)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (l : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The pants with the ball in the drawing. -/
def unitViewed : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (unitPicture r l).map (viewedMove false)

/-- The bands of the outer pants and of the shell that are present. -/
abbrev UnitBand : Type :=
  {q : PresentBand false l 0 0 // ∀ i, q.1 ≠ .inl (true, i)}

/-- The decorated point of the arc of the ball in the drawing. -/
def holePoint (t a : ℝ) :
    RibbonPoint (UnrolledWeightModule r) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (framedPoint (viewedMove false (holeArc t))
      (fderiv ℝ (viewedMove false) (holeArc t) (holeArcField t)),
    framedPoint (viewedMove false (holeArc t))
      (a • fderiv ℝ (viewedMove false) (holeArc t) (holeArcSpeed t)), gradingColour r 0 0)

theorem mem_ribbons_unitPicture {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ (unitPicture r l).ribbons ↔
      (∃ q : UnitBand l, ∃ t ∈ Icc (bandLo q.1.1) (bandHi q.1.1), ∃ a : ℝ, 0 < a ∧
          d = bandPoint false l 0 0 r q.1.1 t a) ∨
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ d = (framedPoint (holeArc t) (holeArcField t),
          framedPoint (holeArc t) (a • holeArcSpeed t), gradingColour r 0 0) := by
  have hu : ∀ P Q : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
      (P.union Q).ribbons = P.ribbons ∪ Q.ribbons := fun _ _ ↦ rfl
  have hout : outerDegrees false l 0 0 = (l, 0) := by simp [outerDegrees]
  have hoff : outerOffset false l 0 0 = offset l 0 := by simp [outerOffset, hout]
  have hcurve : ∀ j, bandCurve false l 0 0 (.inl (false, j)) = core (offset l 0) (arcAt j) :=
    fun j ↦ funext fun t ↦ by rw [← hoff]; rfl
  rw [unitPicture, hu, hu, Set.mem_union, Set.mem_union, mem_ribbons_shell, mem_ribbons_pants]
  constructor
  · rintro ((⟨m, hm, t, ht, a, ha, rfl⟩ | ⟨t, ht, a, ha, rfl⟩) | ⟨i, hi, t, ht, a, ha, rfl⟩)
    · have hq : bandDegree false l 0 0 (.inr m) ≠ 0 := by
        rw [mem_gradingSlots] at hm
        simp only [bandDegree, shellDegree, cond_false]
        split_ifs with h
        exacts [hm h, one_ne_zero]
      refine .inl ⟨⟨⟨.inr m, hq⟩, by simp⟩, t, ht, a, ha, ?_⟩
      simp only [bandPoint, bandSpeed, bandColour, shellDegree, cond_false]
      rfl
    · exact .inr ⟨t, ht, a, ha, by rw [(hasDerivAt_holeArc t).deriv]⟩
    · obtain ⟨j, rfl, hj⟩ := arcAt_surj (i := i) ht false
      refine .inl ⟨⟨⟨.inl (false, j), ?_⟩, by simp⟩, t, hj, a, ha, ?_⟩
      · simpa [bandDegree, branchletDegree, hout] using (mem_slots _ _).1 hi
      · simp [bandPoint, bandSpeed, bandColour, hcurve, bandField, branchletColour, hout, hoff]
  · rintro (⟨⟨⟨(⟨b | b, j⟩ | m), hq⟩, hb⟩, t, ht, a, ha, rfl⟩ | ⟨t, ht, a, ha, rfl⟩)
    · refine .inr ⟨arcAt j, (mem_slots _ _).2 ?_, t, Icc_band_subset _ ht, a, ha, ?_⟩
      · simpa [bandDegree, branchletDegree, hout] using hq
      · simp [bandPoint, bandSpeed, bandColour, hcurve, bandField, branchletColour, hout, hoff]
    · exact absurd rfl (hb j)
    · refine .inl (.inl ⟨m, mem_gradingSlots.2 fun h ↦ ?_, t, Icc_band_subset _ ht, a, ha, ?_⟩)
      · simpa [bandDegree, shellDegree, h] using hq
      · simp only [bandPoint, bandSpeed, bandColour, shellDegree, cond_false]
        rfl
    · exact .inl (.inr ⟨t, ht, a, ha, by rw [(hasDerivAt_holeArc t).deriv]⟩)

theorem coupons_unitPicture :
    (unitPicture r l).coupons =
      {((fun q : Icc (0 : ℝ × ℝ) 1 ↦ couponPoint q), outerLabel false l 0 0 r)} := by
  have hu : ∀ P Q : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
      (P.union Q).coupons = P.coupons ∪ Q.coupons := fun _ _ ↦ rfl
  have hp : ((RibbonPicture.ofGraph (graph l 0 r)).map domain.val :
      SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).coupons =
        {((fun q : Icc (0 : ℝ × ℝ) 1 ↦ couponPoint q), label l 0 r)} := by
    simp only [RibbonPicture.map, RibbonPicture.ofGraph, RibbonPicture.coupons, ← range_comp]
    refine range_unique.trans (congrArg _ (Prod.ext (funext fun q ↦ ?_) rfl))
    exact val_coupon q
  have hs : ((RibbonPicture.ofGraph (gradingSphere r l).identityCylinder.graph).map
      (fun q : (gradingSphere r l).identityCylinder.Carrier ↦ shellMap (-2) q) :
        SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).coupons =
          ∅ := by
    simp [RibbonPicture.map, RibbonPicture.ofGraph, RibbonPicture.coupons]
  have ha : (holeArcPicture r).coupons = ∅ := rfl
  simp only [unitPicture, hu, hp, hs, ha, Set.empty_union]
  simp [outerLabel, outerDegrees]

/-- The ribbons in the drawing: those of the present bands and the arc of the ball. -/
theorem mem_ribbons_unitViewed {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ (unitViewed l r).ribbons ↔
      (∃ q : UnitBand l, ∃ t ∈ Icc (bandLo q.1.1) (bandHi q.1.1), ∃ a : ℝ, 0 < a ∧
          d = (framedPoint (viewedCurve false l 0 0 q.1.1 t) (viewedField false l 0 0 q.1.1 t),
            framedPoint (viewedCurve false l 0 0 q.1.1 t)
              (a • viewedSpeed false l 0 0 q.1.1 t), bandColour false l 0 0 r q.1.1)) ∨
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ d = holePoint r t a := by
  have hT : ∀ x v : E3, tangentMap (𝓡 3) (𝓡 3) (viewedMove false) (framedPoint x v) =
      framedPoint (viewedMove false x) (fderiv ℝ (viewedMove false) x v) := fun x v ↦ by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (viewedMove false) x v = _
    rw [mfderiv_eq_fderiv]
    rfl
  constructor
  · rintro ⟨d', hd', rfl⟩
    rcases (mem_ribbons_unitPicture l r).1 hd' with
      ⟨q, t, ht, a, ha, rfl⟩ | ⟨t, ht, a, ha, rfl⟩
    · refine .inl ⟨q, t, ht, a, ha, ?_⟩
      simp only [bandPoint, RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, hT,
        map_smul]
      rfl
    · refine .inr ⟨t, ht, a, ha, ?_⟩
      simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, hT, map_smul]
      rfl
  · rintro (⟨q, t, ht, a, ha, rfl⟩ | ⟨t, ht, a, ha, rfl⟩)
    · refine ⟨_, (mem_ribbons_unitPicture l r).2 (.inl ⟨q, t, ht, a, ha, rfl⟩), ?_⟩
      simp only [bandPoint, RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, hT,
        map_smul]
      rfl
    · refine ⟨_, (mem_ribbons_unitPicture l r).2 (.inr ⟨t, ht, a, ha, rfl⟩), ?_⟩
      simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, hT, map_smul]
      rfl

theorem coupons_unitViewed : (unitViewed l r).coupons = {outerSquare false l 0 0 r} := by
  show (fun c ↦ (viewedMove false ∘ c.1, c.2)) '' (unitPicture r l).coupons = _
  rw [coupons_unitPicture, image_singleton]
  exact congrArg _ (Prod.ext (funext fun q ↦ viewedMove_couponPoint false q) rfl)

theorem coupons_unit_subset_box {c} (hc : c ∈ (unitViewed l r).coupons)
    (q : Icc (0 : ℝ × ℝ) 1) : c.1 q ∈ closedBox :=
  coupons_subset_box false l 0 0 r (c := c) (by
    rw [coupons_viewedPicture]
    rw [coupons_unitViewed] at hc
    exact .inl hc) q

theorem coupons_unit_box :
    ((unitViewed l r).restrict closedBox).coupons = {outerSquare false l 0 0 r} := by
  rw [← coupons_unitViewed]
  exact Set.ext fun c ↦ ⟨And.left,
    fun hc ↦ ⟨hc, ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, coupons_unit_subset_box l r hc _⟩⟩⟩

theorem height_mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    holeArc t 2 ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  obtain ⟨h1, h2⟩ := (holeArc_bounds ht).2
  constructor <;> linarith

theorem viewedMove_holeArc_mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    viewedMove false (holeArc t) ∈ closedBox ∧ |viewedMove false (holeArc t) 0| < 1 := by
  have hx : |holeArc t 0| ≤ 39 / 10 := by
    obtain ⟨h1, h2⟩ := (holeArc_bounds ht).1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [viewedMove_holeArc ht]
  refine ⟨fun i ↦ ?_, by simpa using abs_viewX_lt false hx⟩
  obtain rfl | rfl | rfl := fin_three i
  · simpa using (abs_viewX_lt false hx).le
  · simpa using abs_le.2 (viewY_mem_iff.2 (height_mem_box ht))
  · simp

/-- The points in the cube keep away from its sides. -/
theorem bounds_unit_box :
    ∀ z ∈ ((unitViewed l r).restrict closedBox).points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := by
  rintro z (⟨d, ⟨hd, hbox⟩, rfl⟩ | hz)
  · rcases (mem_ribbons_unitViewed l r).1 hd with ⟨q, t, ht, a, -, rfl⟩ | ⟨t, ht, a, -, rfl⟩
    · refine ⟨(viewedCurve_eq_strandPoint ht (range_subset_box _
        ((viewedCurve_mem_closedBox false l 0 0 ht).1 hbox))).2.2, hbox 1, ?_⟩
      show |viewedCurve false l 0 0 q.1.1 t 2| < 1
      rw [(viewed_plane false l 0 0 q.1.1 t).1, abs_zero]
      exact one_pos
    · refine ⟨(viewedMove_holeArc_mem_box ht).2, hbox 1, ?_⟩
      show |viewedMove false (holeArc t) 2| < 1
      simp [viewedMove_holeArc ht]
  · obtain ⟨c, hc, q, rfl⟩ := mem_iUnion₂.1 hz
    rw [coupons_unit_box] at hc
    obtain rfl := mem_singleton_iff.1 hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
    simp at h1 h2 h3 h4
    simp [flatCoupon, outerCorner, viewY]
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

/-- The arcs in the cube: those of the present bands and that of the ball. -/
def unitArc : UnitBand l ⊕ Unit → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))
  | .inl q => boxArc false l 0 0 q.1
  | .inr _ => fun t ↦ framedPoint (viewedMove false (holeArc t))
      (fderiv ℝ (viewedMove false) (holeArc t) (holeArcField t))

/-- The colours of the arcs. -/
def unitArcColour : UnitBand l ⊕ Unit → UnrolledWeightModule r
  | .inl q => bandColour false l 0 0 r q.1.1
  | .inr _ => gradingColour r 0 0

theorem hasDerivAt_viewedMove_holeArc (t : ℝ) :
    HasDerivAt (fun u ↦ viewedMove false (holeArc u))
      (fderiv ℝ (viewedMove false) (holeArc t) (holeArcSpeed t)) t :=
  ((contDiff_viewedMove false).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_holeArc t)

theorem ribbons_unit_box :
    ((unitViewed l r).restrict closedBox).ribbons =
      ⋃ i, RibbonPicture.strandRibbon (unitArc l i) (Icc 0 1) (unitArcColour l r i) := by
  have hv : ∀ u ∈ Icc (0 : ℝ) 1,
      ((tangentMapWithin 𝓘(ℝ) (𝓡 3) (fun v ↦ (unitArc l (.inr ()) v).proj) (Icc 0 1)
        ⟨u, (1 : ℝ)⟩).2 : E3) =
        fderiv ℝ (viewedMove false) (holeArc u) (holeArcSpeed u) := fun u hu ↦
    Skein.RibbonExamples.velocityWithin_eq _ (hasDerivAt_viewedMove_holeArc u) hu
  refine Set.ext fun d ↦ ⟨fun ⟨hd, hbox⟩ ↦ ?_, fun hd ↦ ?_⟩
  · rcases (mem_ribbons_unitViewed l r).1 hd with ⟨q, h⟩ | ⟨t, ht, a, ha, rfl⟩
    · exact mem_iUnion.2 ⟨.inl q, (mem_strandRibbon_boxArc false l 0 0 r q.1).2 ⟨h, hbox⟩⟩
    · refine mem_iUnion.2 ⟨.inr (), t, ht, a, ha, ?_⟩
      rw [hv t ht]
      rfl
  · obtain ⟨q | u, hd⟩ := mem_iUnion.1 hd
    · obtain ⟨h, hbox⟩ := (mem_strandRibbon_boxArc false l 0 0 r q.1).1 hd
      exact ⟨(mem_ribbons_unitViewed l r).2 (.inl ⟨q, h⟩), hbox⟩
    · obtain ⟨t, ht, a, ha, rfl⟩ := hd
      refine ⟨(mem_ribbons_unitViewed l r).2 (.inr ⟨t, ht, a, ha, ?_⟩),
        (viewedMove_holeArc_mem_box ht).1⟩
      rw [hv t ht]
      rfl

/-- A band that meets the arc of the ball does so on a marked point, with one field. -/
theorem bandField_eq_holeArcField {q : UnitBand l} {t u : ℝ}
    (ht : t ∈ Icc (bandLo q.1.1) (bandHi q.1.1)) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : bandCurve false l 0 0 q.1.1 t = holeArc u) :
    bandField false l 0 0 q.1.1 t = holeArcField u := by
  obtain ⟨⟨hx0, hx1⟩, hz0, hz1⟩ := holeArc_bounds hu
  have hle : ‖holeArc u - planePoint 2 0‖ ≤ 1 := by
    obtain ⟨a, b⟩ := step_mem u
    have hb := bend_mem hu
    rw [holeArc, sub_eq_add_neg, neg_planePoint, planePoint_add]
    refine norm_planePoint_le zero_le_one ?_
    nlinarith [mul_nonneg (show 0 ≤ u + step u by linarith [hu.1])
      (show (0 : ℝ) ≤ 2 - (u + step u) by linarith [hu.2]), hb.1, hb.2]
  rcases hq : q.1.1 with ⟨b | b, j⟩ | m
  · rw [hq] at h ht
    obtain ⟨m, e, f⟩ := outer_band_rim (c := 2) ht (.inl rfl) (by rw [h]; exact hle)
    rw [f]
    obtain ⟨e0, f0, e1, f1⟩ := holeArc_ends
    rcases eq_end_of_norm hu (by
        rw [← h, e, add_sub_cancel_left, norm_markDir]) with rfl | rfl
    · rw [h, e0] at e
      rw [← markDir_injective (add_left_cancel e), f0]
    · rw [h, e1] at e
      rw [← markDir_injective (add_left_cancel e), f1]
  · exact absurd hq (q.2 j)
  · exfalso
    rw [hq] at h ht
    obtain ⟨h1, h2⟩ := shellRadius_mem (shellTime_mem (m := m) (Icc_band_subset _ ht)).1
    have := congrArg (fun v : E3 ↦ v 0) h
    simp [bandCurve, holeCentre, centre_add_markDir] at this
    obtain rfl | rfl | rfl := fin_three m <;> simp at this <;> linarith

theorem isOfArcs_unitViewed : ((unitViewed l r).restrict closedBox).IsOfArcs := by
  refine RibbonPicture.isOfArcs_of_finite (b := unitArc l) (x := unitArcColour l r) (fun i ↦ ?_)
    (fun i j s hs t ht e ↦ ?_) (ribbons_unit_box l r)
  · rcases i with q | u
    · have h : ContDiff ℝ ∞ (boxTime false l 0 0 q.1.1) := by unfold boxTime; fun_prop
      exact (Skein.RibbonExamples.contMDiff_framedPoint ((contDiff_viewedCurve _ _ _ _ _).comp h)
        ((contDiff_viewedField _ _ _ _ _).comp h)).contMDiffOn
    · exact (Skein.RibbonExamples.contMDiff_framedPoint
        ((contDiff_viewedMove false).comp contDiff_holeArc)
        ((((contDiff_viewedMove false).fderiv_right (by simp)).comp contDiff_holeArc).clm_apply
          contDiff_holeArcField)).contMDiffOn
  · have mixed : ∀ (q : UnitBand l) {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        (unitArc l (.inl q) s).proj = (unitArc l (.inr ()) t).proj →
        unitArc l (.inl q) s = unitArc l (.inr ()) t := fun q {s t} hs ht e ↦ by
      change boxView (nestMove false (bandCurve false l 0 0 q.1.1 (boxTime false l 0 0 q.1.1 s))) =
        boxView (nestMove false (holeArc t)) at e
      have e' := (nestMove false).injective (bijective_boxView.1 e)
      have ef := bandField_eq_holeArcField l (boxTime_mem _ _ _ _ hs).1 ht e'
      simp only [unitArc, boxArc, viewedField, viewedCurve, movedCurve, e', ef]
      rfl
    rcases i with q | u <;> rcases j with q' | u'
    · change viewedCurve false l 0 0 q.1.1 (boxTime false l 0 0 q.1.1 s) =
        viewedCurve false l 0 0 q'.1.1 (boxTime false l 0 0 q'.1.1 t) at e
      simp only [unitArc, boxArc]
      rw [e, viewedField_eq false l 0 0 (boxTime_mem _ _ _ _ hs).1 (boxTime_mem _ _ _ _ ht).1 e]
    · exact mixed q hs ht e
    · exact (mixed q' ht hs e.symm).symm
    · change boxView (nestMove false (holeArc s)) = boxView (nestMove false (holeArc t)) at e
      have e' := congrArg (fun v : E3 ↦ v 0) ((nestMove false).injective (bijective_boxView.1 e))
      have hm : StrictMono fun t ↦ holeArc t 0 := fun a b h ↦ by
        have := monotone_step h.le
        simp [holeArc]
        linarith
      rw [hm.injective e']

/-- In the cube the picture is made of the branches. -/
theorem isBranched_unitViewed :
    IsBranched ((unitViewed l r).restrict closedBox) (unitBranch l r) := by
  have hside : ∀ q : UnitBand l, ∃ j : Fin 7, bandStrand false q.1.1 = .inl j ∧
      strandDegree false l 0 0 (.inl j) ≠ 0 ∧
      (IsBallSide j → q.1.1 = .inl (false, j)) := fun ⟨⟨q, hq⟩, hb⟩ ↦ by
    rw [← strandDegree_bandStrand] at hq
    rcases q with ⟨b | b, j⟩ | m
    · exact ⟨j, rfl, hq, fun _ ↦ rfl⟩
    · exact absurd rfl (hb j)
    · exact ⟨_, rfl, hq, fun h ↦ by
        obtain rfl | rfl | rfl := fin_three m <;> simp [IsBallSide] at h⟩
  -- a band is on its branch
  have hband : ∀ (q : UnitBand l) {t : ℝ}, t ∈ Icc (bandLo q.1.1) (bandHi q.1.1) →
      movedCurve false l 0 0 q.1.1 t 2 ∈ Icc (7 / 50 : ℝ) (29 / 10) →
      ∃ s : UnitStrand l, bandStrand false q.1.1 = .inl s.1 ∧
        viewY (movedCurve false l 0 0 q.1.1 t 2) ∈
          Icc (unitBranch l r s).lo (unitBranch l r s).hi ∧
        (unitBranch l r s).point (viewY (movedCurve false l 0 0 q.1.1 t 2)) =
          viewedCurve false l 0 0 q.1.1 t := fun q {t} ht hz ↦ by
    obtain ⟨j, hj, hd, hb⟩ := hside q
    obtain ⟨h1, h2, -⟩ := viewedCurve_eq_strandPoint ht (range_subset_box _ hz)
    rw [hj] at h1 h2
    set z := movedCurve false l 0 0 q.1.1 t 2
    have h35 : IsBallSide j → 3 / 5 ≤ z := fun h ↦ by
      have e : movedCurve false l 0 0 q.1.1 t 2 = bandCurve false l 0 0 q.1.1 t 2 ∨
          ∃ m, q.1.1 = outerEndBand m ∧ ∃ ρ : ℝ, 97 / 25 ≤ ρ ∧
            bandCurve false l 0 0 q.1.1 t = 0 + ρ • markDir m := by
        rcases band_regime (σ := false) (k := l) (l := 0) (p := 0) ht with ⟨hn, hc⟩ |
            ⟨i, m, e, -⟩ | ⟨m, e, ρ, -, hle, hs⟩
        · left
          rw [movedCurve, nestMove_of_between false hn.le fun i ↦ (hc i).le]
          simp [nestSlide]
        · exfalso
          rw [hb h] at e
          obtain rfl | rfl | rfl := fin_three i <;> simp [endBand, holeSite] at e
        · exact .inr ⟨m, e, ρ, hle, hs.curve_eq⟩
      rcases e with e | ⟨m, -, ρ, hle, e⟩
      · have hc := coreZ_band_bounds (offsets_mem false l 0 0).1 (b := false) (j := j)
          (t := t) (by rw [← hb h]; exact ht)
        rw [show z = bandCurve false l 0 0 q.1.1 t 2 from e, hb h]
        rcases h with rfl | rfl <;> simp [bandCurve, core] at hc ⊢ <;> linarith [hc.1]
      · show 3 / 5 ≤ movedCurve false l 0 0 q.1.1 t 2
        rw [movedCurve, e, zero_add, (nestMove_outer_spoke false m (.inl (by linarith))).1]
        simp
        nlinarith [(markDir_one_pos m).1, (stretch_bounds (ρ := ρ) (by linarith)).2]
    have hlo : unitLo j ≤ z := by
      unfold unitLo
      split_ifs with h
      exacts [by linarith [h35 h], h2.1]
    refine ⟨⟨j, hd⟩, hj, ⟨max_le (viewY_mem_iff.2 hz).1 (strictAnti_viewY.antitone h2.2),
      le_min (viewY_mem_iff.2 hz).2 (strictAnti_viewY.antitone hlo)⟩, ?_⟩
    rw [h1]
    simp [unitBranch, strandPoint, preHeight_viewY, unitX_eq_chainX h35]
  -- the arc is on the branches
  have harc : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ∃ s : UnitStrand l, s.1 = (if t ≤ 1 / 2 then 4 else 6) ∧
        viewY (holeArc t 2) ∈ Icc (unitBranch l r s).lo (unitBranch l r s).hi ∧
        (unitBranch l r s).point (viewY (holeArc t 2)) = viewedMove false (holeArc t) :=
    fun {t} ht ↦ by
    set j : Fin 7 := if t ≤ 1 / 2 then 4 else 6 with hj
    have hb : IsBallSide j := by rw [hj]; split_ifs <;> simp [IsBallSide]
    have hd : strandDegree false l 0 0 (.inl j) ≠ 0 := by
      rw [strandDegree_unit]; rcases hb with e | e <;> simp [e]
    have hspan : t ∈ span (ballHalf j) := by
      obtain ⟨h0, h1⟩ := ht
      rw [hj]; split_ifs with h <;> simp [ballHalf, span] <;> constructor <;> linarith
    have hz := (holeArc_bounds ht).2
    refine ⟨⟨j, hd⟩, rfl, ⟨max_le (viewY_mem_iff.2 (height_mem_box ht)).1
      (strictAnti_viewY.antitone ?_),
      le_min (viewY_mem_iff.2 (height_mem_box ht)).2 (strictAnti_viewY.antitone ?_)⟩, ?_⟩
    · rcases hb with e | e <;> simp [e, chainHi, nestTop'] <;> linarith [hz.2]
    · simpa [unitLo, hb] using hz.1
    · simp only [unitBranch, preHeight_viewY, viewedMove_holeArc ht]
      congr 3
      rcases hz.2.lt_or_eq with h | h
      · rw [unitX, if_pos ⟨hb, h⟩, holeX_of_param (ballHalf_cases j) hspan]
      · rw [unitX_eq_chainX fun _ ↦ h.ge, h, chainX_seam_unit hb, ← h,
          holeX_of_param (ballHalf_cases j) hspan]
  refine IsBranched.of_arcs (ribbons_unit_box l r) (continuousOn_unitBranch (r := r))
    (fun s y _ ↦ unitBranch_point_one s y) (fun i u hu ↦ ?_) (fun s y hy ↦ ?_)
    (fun i u hu ↦ ?_) fun i u hu j y hy e v hv ↦ ?_
  · rcases i with q | i
    · obtain ⟨ht, hz⟩ := boxTime_mem false l 0 0 (q := q.1.1) hu
      obtain ⟨s, -, hy, e⟩ := hband q ht hz
      exact ⟨s, _, hy, e⟩
    · obtain ⟨s, -, hy, e⟩ := harc hu
      exact ⟨s, _, hy, e⟩
  · obtain ⟨hlo, hbox⟩ := mem_unitBranch hy
    set z := preHeight y
    by_cases hs : IsBallSide s.1 ∧ z < 3 / 5
    · obtain ⟨h4, hz⟩ := hs
      obtain ⟨t, hsp, ht, -, -, e, ex⟩ := exists_half_param (ballHalf_cases s.1)
        (z := z) ⟨by simpa [unitLo, h4] using hlo.1, hz.le⟩
      refine ⟨.inr (), t, ht, ?_⟩
      show viewedMove false (holeArc t) = _
      rw [viewedMove_holeArc ht, e]
      simp [unitBranch, unitX, z, h4, hz, viewY_preHeight, ← ex]
    · obtain ⟨q, hq, t, ht, e⟩ : ∃ q : UnitBand l, bandStrand false q.1.1 = .inl s.1 ∧
          ∃ t ∈ Icc (bandLo q.1.1) (bandHi q.1.1), movedCurve false l 0 0 q.1.1 t 2 = z := by
        by_cases h4 : IsBallSide s.1
        · have hz : 3 / 5 ≤ z := le_of_not_gt fun h ↦ hs ⟨h4, h⟩
          obtain ⟨hA, hB⟩ := outer_band_ends (σ := false) (k := l) (l := 0) (p := 0) s.1
          have hlow : max (seam s.1) (chainLo false (.inl s.1)) ≤ z := by
            rcases h4 with h | h <;> simp [h, seam, chainLo, under, nestBottom] <;>
              constructor <;> linarith
          obtain ⟨t, ht, e⟩ := exists_height (hA.imp fun t h ↦ ⟨h.1, h.2.trans hlow⟩)
            (hB.imp fun t h ↦ ⟨h.1, (le_min hlo.2 hbox.2).trans h.2⟩)
          exact ⟨⟨⟨.inl (false, s.1), s.2⟩, by simp⟩, rfl, t, ht, e⟩
        · obtain ⟨q, hq, t, ht, e⟩ := exists_band_param (σ := false) (k := l) (l := 0) (p := 0)
            (mem_chain_of_mem_unit hlo) hbox
          have hd : bandDegree false l 0 0 q ≠ 0 := by
            rw [← strandDegree_bandStrand, hq]; exact s.2
          refine ⟨⟨⟨q, hd⟩, fun i hi ↦ ?_⟩, hq, t, ht, e⟩
          have h5 := ne_five s
          simp only at hi
          subst hi
          obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
            simp [bandStrand] at hq <;> simp [IsBallSide, ← hq] at h4 h5
      obtain ⟨s', hs', -, hp⟩ := hband q ht (e.symm ▸ hbox)
      obtain rfl : s' = s := Subtype.ext (Sum.inl.inj (hs'.symm.trans hq))
      obtain ⟨u, hu, rfl⟩ := exists_boxTime false l 0 0 ht (e.symm ▸ hbox)
      refine ⟨.inl q, u, hu, ?_⟩
      show viewedCurve false l 0 0 q.1.1 (boxTime false l 0 0 q.1.1 u) = _
      rw [← hp, e, viewY_preHeight]
  · rcases i with q | i
    · obtain ⟨ht, -⟩ := boxTime_mem false l 0 0 (q := q.1.1) hu
      refine ⟨_, hasDerivAt_boxArc false l 0 0 q.1 u, (viewed_plane false l 0 0 q.1.1 _).2, ?_⟩
      have := mul_pos (boxLength_pos false l 0 0 q.1.1) (viewed_left false l 0 0 ht)
      simp [unitArc, boxArc]
      linarith
    · obtain ⟨h1, h2, h3⟩ := holeArc_plane u
      obtain ⟨hp, D, hD, eD⟩ := fderiv_viewedMove_plane false h1
      refine ⟨_, hasDerivAt_viewedMove_holeArc u, hp _ h2, ?_⟩
      have h := mul_pos hD (holeArc_left hu)
      rw [← eD _ _ h3 h2] at h
      simpa [unitArc, framedPoint, Skein.coord] using h
  · -- the branch through an inner point is the one of the arc
    have huniq : ∀ {s : UnitStrand l}, y ∈ Icc (unitBranch l r s).lo (unitBranch l r s).hi →
        (unitBranch l r s).point y = (unitBranch l r j).point y → s = j := fun {s} hys hp ↦ by
      by_contra hne
      have hz1 : preHeight y < chainHi (.inl j.1) := by
        have := (le_max_right _ _).trans_lt hy.1
        simp only [viewY, preHeight] at this ⊢
        linarith
      have hz0 : unitLo j.1 < preHeight y := by
        have := hy.2.trans_le (min_le_right _ _)
        simp only [viewY, preHeight] at this ⊢
        linarith
      rcases lt_trichotomy (unitRank s.1) (unitRank j.1) with h | h | h
      · refine (unitBranch_lt h (Ioo_subset_Icc_self hy) hys (fun _ e ↦ ?_) fun _ e ↦ ?_).ne
          (congrArg (· 0) hp.symm)
        · simpa [e, chainHi] using hz1
        · simpa [e, unitLo, IsBallSide] using hz0
      · exact hne (Subtype.ext (Sum.inl.inj (rank_injective (σ := false) h)))
      · refine (unitBranch_lt h hys (Ioo_subset_Icc_self hy) (fun e _ ↦ ?_) fun e _ ↦ ?_).ne
          (congrArg (· 0) hp)
        · simpa [e, chainHi] using hz1
        · simpa [e, unitLo, IsBallSide] using hz0
    rcases i with q | i
    · obtain ⟨ht, hz⟩ := boxTime_mem false l 0 0 (q := q.1.1) hu
      obtain ⟨s, hs, hys, hp⟩ := hband q ht hz
      change viewedCurve false l 0 0 q.1.1 (boxTime false l 0 0 q.1.1 u) =
        (unitBranch l r j).point y at e
      set z := movedCurve false l 0 0 q.1.1 (boxTime false l 0 0 q.1.1 u) 2
      have hzy : viewY z = y := by rw [← viewedCurve_one, e, unitBranch_point_one]
      obtain rfl := huniq (hzy ▸ hys) ((hzy ▸ hp).trans e)
      refine ⟨?_, ?_⟩
      · exact (strandColour_bandStrand false l 0 0 r q.1.1).symm.trans (by rw [hs]; rfl)
      rw [hv.unique (hasDerivAt_boxArc false l 0 0 q.1 u), PiLp.smul_apply, smul_eq_mul,
        viewedSpeed_one]
      have hpos := boxLength_pos false l 0 0 q.1.1
      have hjz : z < chainHi (.inl s.1) := by
        have := (le_max_right _ _).trans_lt hy.1
        rw [← hzy] at this
        exact strictAnti_viewY.lt_iff_gt.1 this
      have hsgn := movedSpeed_sign (σ := false) (k := l) (l := 0) (p := 0) ht fun b i e3 h3 e4 ↦ by
        cases b
        swap
        · exact q.2 i e3
        have hb : bandCurve false l 0 0 q.1.1 (boxTime false l 0 0 q.1.1 u) 2 = 3 / 2 := by
          rw [e4, e3]
          simp [bandCurve, core, h3, coreZ, bend]
          norm_num
        rw [show z = 3 / 2 from
          (movedCurve_two_middle ht (.inl (by rw [hb]; norm_num))).trans hb] at hjz
        rw [e3] at hs
        obtain rfl := Sum.inl.inj hs
        obtain h | h | h | h | h | h | h := fin_seven s.1 <;> simp [h, arcAt] at h3 <;>
          simp [h, chainHi] at hjz
      rw [hs] at hsgn
      simp only [unitBranch]
      cases h : rises s.1 <;> simp [strandRises, h] at hsgn ⊢ <;> nlinarith
    · obtain ⟨s, hs, hys, hp⟩ := harc hu
      change viewedMove false (holeArc u) = (unitBranch l r j).point y at e
      have hzy : viewY (holeArc u 2) = y := by
        rw [← unitBranch_point_one (r := r) j y, ← e, viewedMove_holeArc hu]
        simp
      obtain rfl := huniq (hzy ▸ hys) ((hzy ▸ hp).trans e)
      refine ⟨?_, ?_⟩
      · show gradingColour r 0 0 = strandColour false l 0 0 r (.inl s.1)
        rw [hs]
        split_ifs <;> simp [strandColour, branchletColour, colour, arcAt, gradingColour]
      have hne : u ≠ 1 / 2 := fun h2 ↦ by
        have := hy.2.trans_le (min_le_right _ _)
        rw [← hzy, hs, h2] at this
        simp [unitLo, IsBallSide, holeArc, bend, viewY] at this
        norm_num at this
      obtain ⟨-, hfall, hrise⟩ := holeArcSpeed_sign hu
      rw [hv.unique (hasDerivAt_viewedMove_holeArc u)]
      have hd : fderiv ℝ (viewedMove false) (holeArc u) (holeArcSpeed u) 1 =
          -(50 / 69) * holeArcSpeed u 2 := by
        have hh : ∀ {γ : ℝ → E3} {w : E3} (i : Fin 3), HasDerivAt γ w u →
            HasDerivAt (fun v ↦ γ v i) (w i) u := fun {γ w} i h ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u h
        refine (hh 1 (hasDerivAt_viewedMove_holeArc u)).unique ?_
        refine ((((hh 2 (hasDerivAt_holeArc u)).const_sub (38 / 25)).const_mul
          (50 / 69 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
        have hcont := contDiff_holeArc.continuous.continuousAt (x := u)
        obtain ⟨⟨x0, x1⟩, z0, z1⟩ := holeArc_bounds hu
        have hn : ‖holeArc u‖ < 97 / 25 := by
          refine lt_of_le_of_lt (b := 3) ?_ (by norm_num)
          simp [holeArc] at x0 x1 z0 z1 ⊢
          exact norm_planePoint_le (by norm_num) (by nlinarith)
        have hz : (7 / 25 : ℝ) < holeArc u 2 := by linarith
        filter_upwards [hcont.eventually
            ((isOpen_lt continuous_norm continuous_const).mem_nhds hn),
          hcont.eventually ((isOpen_lt continuous_const
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds hz)] with v h1 h2
        have h2 : (7 / 25 : ℝ) < holeArc v 2 := h2
        rw [viewedMove, comp_apply, nestMove_of_between false (le_of_lt h1) fun i ↦ ?_]
        · simp [boxView, nestSlide]
        · have := PiLp.norm_apply_le (holeArc v - planePoint (holeAbscissas false i) 0) (2 : Fin 3)
          simp [Real.norm_eq_abs] at this
          linarith [le_abs_self (holeArc v 2)]
      simp only [unitBranch, hs, hd]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_pos h.le]
        simp [rises]
        linarith [hfall h]
      · rw [if_neg (not_le.2 h)]
        simp [rises]
        linarith [hrise h]

end Canon.RoundPants

end
