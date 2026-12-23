import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.NestSpokes

/-!
# The straight rows below and above the cube

Next to the bottom and the top of the cube the radii of the present marked points stand upright in
the drawing, from left to right in the order of the ends of the two diagrams: below the cube those
of the large sphere, above it those of the small spheres.

## Main definitions

* `Canon.RoundPants.headMarks`, `Canon.RoundPants.footMarks`: the marked points in their order.
* `Canon.RoundPants.headPlace`, `Canon.RoundPants.footPlace`: their places in the drawing.

## Main results

* `Canon.RoundPants.isStraightRow_heads`, `Canon.RoundPants.isStraightRow_feet`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (RibbonPicture RibbonPoint SpacePicture IsStraightRow IsFramedLeft columnBox coord)
open Skein.RibbonExamples (framedPoint)
open Skein.RibbonTangle (IsEnd)
open DecoratedSurface (gradingColour gradingSlots)
open UnrolledWeightModule (lineEnds degreeIndices highestWeightModule nestTop)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (σ : Bool) (k l p : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The end in the drawing at a marked point of a sphere of the degree `d`. -/
def markTip (d : ℤ) (m : Fin 3) : TangleEnd (UnrolledWeightModule r) :=
  (gradingColour r d m, ![true, true, false] m)

/-- The present marked points of the large sphere, from left to right in the drawing. -/
def headMarks : List (Fin 3) := (gradingSlots (k + l + p)).reverse

/-- The place in the drawing of a marked point of the large sphere. -/
def headPlace (m : Fin 3) : ℝ := -(20 / 79) * (markSlope m * (29 / 10))

/-- The present marked points of the small spheres, from left to right in the drawing. -/
def footMarks : List (Fin 3 × Fin 3) :=
  [2, 1, 0].flatMap fun i ↦ (gradingSlots (holeDegrees k l p i)).reverse.map (Prod.mk i)

/-- The place in the drawing of a marked point of a small sphere. -/
def footPlace (im : Fin 3 × Fin 3) : ℝ :=
  -(20 / 79) * (nestCentres im.1 + markSlope im.2 * (7 / 50))

variable {r} in
theorem mem_headMarks {m : Fin 3} : m ∈ headMarks k l p ↔ (m = 1 → k + l + p ≠ 0) := by
  rw [headMarks, List.mem_reverse, mem_gradingSlots]

variable {r} in
theorem mem_footMarks {i m : Fin 3} :
    (i, m) ∈ footMarks k l p ↔ (m = 1 → holeDegrees k l p i ≠ 0) := by
  obtain rfl | rfl | rfl := fin_three i <;> simp [footMarks, mem_gradingSlots]

/-- The ends below the cube. -/
theorem map_markTip_heads :
    (headMarks k l p).map (markTip r (k + l + p)) =
      [(highestWeightModule r 0, false)] ++ lineEnds r (degreeIndices r [k + l + p]) ++
        [(highestWeightModule r 0, true)] := by
  rw [lineEnds_degreeIndices]
  by_cases h : k + l + p = 0 <;> simp [headMarks, gradingSlots, markTip, gradingColour, h]

/-- The ends above the cube. -/
theorem map_markTip_feet :
    (footMarks k l p).map (fun im ↦ markTip r (holeDegrees k l p im.1) im.2) =
      nestTop r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p := by
  simp only [nestTop, lineEnds_degreeIndices]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> by_cases hp : p = 0 <;>
    simp [footMarks, gradingSlots, markTip, gradingColour, holeDegrees, TangleEnd.flip, hk, hl, hp]

theorem markSlope_cases (m : Fin 3) :
    (markSlope m = -(4 / 3) ∨ markSlope m = 0 ∨ markSlope m = 4 / 3) ∧
      markSlope m * ![3 / 5, 1, 3 / 5] m = ![-4 / 5, 0, 4 / 5] m := by
  obtain rfl | rfl | rfl := fin_three m <;> simp [markSlope] <;> norm_num

/-- Near the bottom of the box a radius about a centre of the nest stands upright. -/
theorem boxView_foot (i m : Fin 3) {g : ℝ}
    (hg : |g * ![3 / 5, 1, 3 / 5] m - 7 / 50| ≤ 1 / 2000) :
    boxView (nestCentre i + g • markDir m) =
      !₂[footPlace (i, m), viewY (g * ![3 / 5, 1, 3 / 5] m), 0] := by
  obtain ⟨hc, hf⟩ := markSlope_cases m
  set z := g * ![3 / 5, 1, 3 / 5] m with hzdef
  obtain ⟨hz1, hz2⟩ := abs_le.1 hg
  have h := viewX_bottom true i hc hg
  have e : nestSlide true (planePoint (holeAbscissas true i + markSlope m * z) z) =
      nestCentre i + g • markDir m := by
    rw [nestSlide_planePoint, nestShift_near true (i := i) ?_, shiftWidth_of_le (by nlinarith),
      nestCentre, centre_add_markDir, planePoint_inj, ← hf, hzdef]
    · exact ⟨by ring, rfl⟩
    · rw [add_sub_cancel_left, abs_le]
      rcases hc with hc | hc | hc <;> rw [hc] <;> constructor <;> linarith
  rw [← e]
  show nestView true _ = _
  rw [nestView_planePoint, h, footPlace]

/-- Near the top of the box a radius about the origin stands upright. -/
theorem boxView_head (m : Fin 3) {g : ℝ}
    (hg : |g * ![3 / 5, 1, 3 / 5] m - 29 / 10| ≤ 1 / 2000) :
    boxView (0 + g • markDir m) = !₂[headPlace m, viewY (g * ![3 / 5, 1, 3 / 5] m), 0] := by
  obtain ⟨hc, hf⟩ := markSlope_cases m
  set z := g * ![3 / 5, 1, 3 / 5] m with hzdef
  obtain ⟨hz1, hz2⟩ := abs_le.1 hg
  have h := viewX_top true hc hg
  have e : nestSlide true (planePoint (markSlope m * z) z) = 0 + g • markDir m := by
    rw [nestSlide_planePoint, shiftWidth_of_ge (by nlinarith), zero_add, markDir, smul_planePoint,
      planePoint_inj, ← hf, hzdef]
    exact ⟨by ring, rfl⟩
  rw [← e]
  show nestView true _ = _
  rw [nestView_planePoint, h, headPlace]

/-- Where a radius stands upright its direction is vertical. -/
theorem fderiv_boxView_radius {c : EuclideanSpace ℝ (Fin 3)} {m : Fin 3} {g X : ℝ}
    (h : ∀ᶠ g' in 𝓝 g,
      boxView (c + g' • markDir m) = !₂[X, viewY (g' * ![3 / 5, 1, 3 / 5] m), 0]) :
    fderiv ℝ boxView (c + g • markDir m) (markDir m) =
      !₂[0, -(50 / 69) * ![3 / 5, 1, 3 / 5] m, 0] := by
  have hl : HasDerivAt (fun s : ℝ ↦ boxView (c + s • markDir m))
      (fderiv ℝ boxView (c + g • markDir m) (markDir m)) g :=
    (contDiff_boxView.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt g
      (((hasDerivAt_id' g).smul_const (markDir m)).const_add c |>.congr_deriv (one_smul ℝ _))
  ext i
  refine (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt g hl).congr_of_eventuallyEq
    (f₁ := fun s ↦ (!₂[X, viewY (s * ![3 / 5, 1, 3 / 5] m), 0] : E3) i)
    (h.mono fun s hs ↦ (congrArg (fun v : E3 ↦ v i) hs).symm)).unique ?_
  obtain rfl | rfl | rfl := fin_three i
  · simpa using hasDerivAt_const g X
  · simp only [viewY]
    exact ((((hasDerivAt_id' g).mul_const (![3 / 5, 1, 3 / 5] m)).const_sub (38 / 25)).const_mul
      (50 / 69 : ℝ)
      |>.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun s ↦ by simp)
  · simpa using hasDerivAt_const g (0 : ℝ)

variable {σ k l p}

/-- In the drawing of a nesting every point is framed to the left. -/
theorem isFramedLeft_viewedPicture {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3}
    (hd : d ∈ (viewedPicture σ k l p r).ribbons) : IsFramedLeft d := by
  obtain ⟨q, -, t, ht, a, ha, rfl⟩ := (mem_ribbons_viewedPicture σ k l p r).1 hd
  refine ⟨(viewed_plane σ k l p q t).2, ?_⟩
  have := mul_pos ha (viewed_left σ k l p ht)
  simp [RibbonPoint.framed, RibbonPoint.direction]
  linarith

/-- An upright radius is an end of a row. -/
theorem spokePoint_upright {c : EuclideanSpace ℝ (Fin 3)} {d : ℤ} {m : Fin 3} {g a X Y : ℝ}
    (ha : 0 < a) (hb : boxView (c + g • markDir m) = !₂[X, Y, 0])
    (hD : fderiv ℝ boxView (c + g • markDir m) (markDir m) =
      !₂[0, -(50 / 69) * ![3 / 5, 1, 3 / 5] m, 0]) :
    (spokePoint r c d m g a).framed.proj = !₂[X, Y, 0] ∧
      IsEnd (spokePoint r c d m g a) (markTip r d m) ∧
      coord 0 (spokePoint r c d m g a).direction = 0 ∧
      coord 2 (spokePoint r c d m g a).direction = 0 := by
  refine ⟨hb, ⟨rfl, ?_⟩, ?_, ?_⟩
  · show bif ![true, true, false] m then 0 < ((a * markSign m) •
        fderiv ℝ boxView (c + g • markDir m) (markDir m)) 1
      else ((a * markSign m) • fderiv ℝ boxView (c + g • markDir m) (markDir m)) 1 < 0
    rw [hD]
    obtain rfl | rfl | rfl := fin_three m <;> simp [markSign] <;> linarith
  all_goals
    show ((a * markSign m) • fderiv ℝ boxView (c + g • markDir m) (markDir m)) _ = 0
    rw [hD]
    simp

variable (σ k l p)

/-- The places of a list of marks as places of the ends that they show. -/
def rowPlace {α : Type*} {tip : α → TangleEnd (UnrolledWeightModule r)} (L : List α)
    (place : α → ℝ) {s : List (TangleEnd (UnrolledWeightModule r))} (hs : L.map tip = s)
    (j : Fin s.length) : ℝ :=
  place (L.get (j.cast (by rw [← hs, List.length_map])))

variable {r} in
/-- Marks whose radii fill a part of the column make a straight row. -/
theorem isStraightRow_of_marks {α : Type*} {tip : α → TangleEnd (UnrolledWeightModule r)}
    {L : List α} {place : α → ℝ} {s : List (TangleEnd (UnrolledWeightModule r))}
    (hs : L.map tip = s)
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))} {a b : ℝ}
    (hmono : L.Pairwise fun i j ↦ place i < place j) (habs : ∀ i ∈ L, |place i| < 1)
    (hcoup : (P.restrict (columnBox a b)).coupons = ∅)
    (hcov : ∀ i ∈ L, ∀ y ∈ Icc a b, !₂[place i, y, 0] ∈ P.ribbonSet)
    (hstr : ∀ d ∈ P.ribbons, d.framed.proj ∈ columnBox a b → ∃ i ∈ L,
      d.framed.proj 0 = place i ∧ d.framed.proj 2 = 0 ∧ IsFramedLeft d ∧ IsEnd d (tip i) ∧
        coord 0 d.direction = 0 ∧ coord 2 d.direction = 0) :
    IsStraightRow P s (rowPlace r L place hs) a b where
  strictMono i j hij := List.pairwise_iff_get.1 hmono _ _ hij
  abs_lt j := habs _ (List.get_mem _ _)
  coupons := hcoup
  covered j y hy := hcov _ (List.get_mem _ _) y hy
  straight d hd hU := by
    obtain ⟨i, hi, h0, h2, hl, he, hd0, hd2⟩ := hstr d hd hU
    obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hi
    refine ⟨n.cast (by rw [← hs, List.length_map]), h0, h2, hl, ?_, hd0, hd2⟩
    subst hs
    simpa using he

/-- The coupons are strictly inside the cube in height. -/
theorem coupon_height_lt {c} (hc : c ∈ (viewedPicture σ k l p r).coupons)
    (q : Icc (0 : ℝ × ℝ) 1) : |c.1 q 1| < 1 := by
  obtain ⟨⟨-, h3⟩, -, h4⟩ := q.2
  simp at h3 h4
  rw [coupons_viewedPicture] at hc
  rcases hc with rfl | rfl <;>
    simp [Skein.flatCoupon, outerCorner, innerCorner, viewY] <;> rw [abs_lt] <;>
    constructor <;> linarith

theorem coupons_row_eq_empty {a b A B : ℝ} (h : 1 ≤ a ∨ b ≤ -1) :
    (((viewedPicture σ k l p r).restrict (columnBox A B)).restrict (columnBox a b)).coupons = ∅ :=
  eq_empty_of_forall_notMem fun c ⟨⟨hc, _⟩, q, _, _, hy⟩ ↦ by
    have := abs_lt.1 (coupon_height_lt σ k l p r hc q)
    rcases h with h | h <;> linarith [hy.1, hy.2]

variable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4000)

include hδ hδ' in
/-- Below the cube the heads stand upright. -/
theorem isStraightRow_heads :
    IsStraightRow ((viewedPicture σ k l p r).restrict (columnBox (-(1 + δ)) (1 + δ)))
      ([(highestWeightModule r 0, false)] ++ lineEnds r (degreeIndices r [k + l + p]) ++
        [(highestWeightModule r 0, true)])
      (rowPlace r (headMarks k l p) headPlace (map_markTip_heads k l p r))
      (-(1 + δ)) (-1) := by
  have hup : ∀ m {g : ℝ}, |g * ![3 / 5, 1, 3 / 5] m - 29 / 10| < 1 / 2000 →
      boxView (0 + g • markDir m) = !₂[headPlace m, viewY (g * ![3 / 5, 1, 3 / 5] m), 0] ∧
      fderiv ℝ boxView (0 + g • markDir m) (markDir m) =
        !₂[0, -(50 / 69) * ![3 / 5, 1, 3 / 5] m, 0] := fun m g h ↦
    ⟨boxView_head m h.le, fderiv_boxView_radius <| by
      filter_upwards [(isOpen_lt (continuous_abs.comp ((continuous_id.mul continuous_const).sub
        continuous_const)) continuous_const).mem_nhds h] with g' hg'
      exact boxView_head m (le_of_lt hg')⟩
  refine isStraightRow_of_marks (map_markTip_heads k l p r) ?_ (fun m _ ↦ ?_)
    (coupons_row_eq_empty σ k l p r (.inr le_rfl)) (fun m hm y hy ↦ ?_) fun d hd hU ↦ ?_
  · by_cases h : k + l + p = 0 <;>
      simp [headMarks, gradingSlots, headPlace, markSlope, h]
  · obtain rfl | rfl | rfl := fin_three m <;> simp [headPlace, markSlope] <;> norm_num
  · obtain ⟨hy1, hy2⟩ := hy
    have hz : |preHeight y - 29 / 10| < 1 / 2000 := by
      rw [abs_lt]; simp only [preHeight]; constructor <;> linarith
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    obtain ⟨ρ, hρ, hor, eg⟩ : ∃ ρ ∈ endRange 2 m, (77 / 20 < ρ ∨ m = 1 ∧ 11 / 4 ≤ ρ) ∧
        outerStretch ρ * ![3 / 5, 1, 3 / 5] m = preHeight y := by
      have hc : Continuous fun ρ ↦ outerStretch ρ * ![3 / 5, 1, 3 / 5] m :=
        continuous_outerStretch.mul continuous_const
      obtain ⟨hlow, h4⟩ := outerStretch_ends
      obtain rfl | rfl | rfl := fin_three m
      all_goals simp at hc ⊢
      · obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc (show (193 / 50 : ℝ) ≤ 4 by norm_num)
          hc.continuousOn (show preHeight y ∈ Icc _ _ from ⟨by
            simp [hlow (193 / 50) (by norm_num) (by norm_num)]; linarith, by simp [h4]; linarith⟩)
        exact ⟨ρ, by simpa [endRange] using hρ, by linarith [hρ.1], e⟩
      · obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc (show (11 / 4 : ℝ) ≤ 4 by norm_num)
          hc.continuousOn (show preHeight y ∈ Icc _ _ from ⟨by
            simp [hlow (11 / 4) (by norm_num) (by norm_num)]; linarith, by simp [h4]; linarith⟩)
        exact ⟨ρ, by simpa [endRange] using hρ, .inr hρ.1, e⟩
      · obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc (show (193 / 50 : ℝ) ≤ 4 by norm_num)
          hc.continuousOn (show preHeight y ∈ Icc _ _ from ⟨by
            simp [hlow (193 / 50) (by norm_num) (by norm_num)]; linarith, by simp [h4]; linarith⟩)
        exact ⟨ρ, by simpa [endRange] using hρ, by linarith [hρ.1], e⟩
    obtain ⟨hb, hD⟩ := hup m (g := outerStretch ρ) (by rw [eg]; exact hz)
    have hp := (spokePoint_upright r (d := k + l + p) one_pos hb hD).1
    rw [eg, viewY_preHeight] at hp
    refine ⟨_, ⟨top_spoke_mem r σ ((mem_headMarks k l p).1 hm) hρ hor one_pos, ?_⟩, hp⟩
    rw [hp]
    have habs : |headPlace m| ≤ 1 := by
      obtain rfl | rfl | rfl := fin_three m <;> simp [headPlace, markSlope] <;> norm_num
    exact ⟨by simpa using habs, by simp, by simp; constructor <;> linarith⟩
  · obtain ⟨hd, -⟩ := hd
    have hfr := isFramedLeft_viewedPicture r hd
    obtain ⟨q, hq, t, ht, a, ha, rfl⟩ := (mem_ribbons_viewedPicture σ k l p r).1 hd
    obtain ⟨-, -, hy1, hy2⟩ := hU
    change -(1 + δ) ≤ viewedCurve σ k l p q t 1 at hy1
    change viewedCurve σ k l p q t 1 ≤ -1 at hy2
    rw [viewedCurve_one, viewY] at hy1 hy2
    obtain ⟨m, hm, ρ, hρ, hor, a', ha', ez, e⟩ :=
      band_point_top r hq ht (by linarith) ha
    rw [e] at hfr ⊢
    obtain ⟨hb, hD⟩ := hup m (g := outerStretch ρ) (by rw [← ez, abs_lt]; constructor <;> linarith)
    obtain ⟨h1, h2, h3, h4⟩ := spokePoint_upright r (d := k + l + p) ha' hb hD
    exact ⟨m, (mem_headMarks k l p).2 hm, by rw [h1]; simp, by rw [h1]; simp, hfr, h2, h3, h4⟩

include hδ hδ' in
/-- Above the cube the feet stand upright. -/
theorem isStraightRow_feet :
    IsStraightRow ((viewedPicture σ k l p r).restrict (columnBox (-(1 + δ)) (1 + δ)))
      (nestTop r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p)
      (rowPlace r (footMarks k l p) footPlace (map_markTip_feet k l p r))
      1 (1 + δ) := by
  have hup : ∀ i m {g : ℝ}, |g * ![3 / 5, 1, 3 / 5] m - 7 / 50| < 1 / 2000 →
      boxView (nestCentre i + g • markDir m) =
        !₂[footPlace (i, m), viewY (g * ![3 / 5, 1, 3 / 5] m), 0] ∧
      fderiv ℝ boxView (nestCentre i + g • markDir m) (markDir m) =
        !₂[0, -(50 / 69) * ![3 / 5, 1, 3 / 5] m, 0] := fun i m g h ↦
    ⟨boxView_foot i m h.le, fderiv_boxView_radius <| by
      filter_upwards [(isOpen_lt (continuous_abs.comp ((continuous_id.mul continuous_const).sub
        continuous_const)) continuous_const).mem_nhds h] with g' hg'
      exact boxView_foot i m (le_of_lt hg')⟩
  refine isStraightRow_of_marks (map_markTip_feet k l p r) ?_ (fun im _ ↦ ?_)
    (coupons_row_eq_empty σ k l p r (.inl le_rfl)) (fun im hm y hy ↦ ?_) fun d hd hU ↦ ?_
  · by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> by_cases hp : p = 0 <;>
      simp [footMarks, gradingSlots, holeDegrees, footPlace, markSlope, nestCentres, hk, hl,
        hp] <;> norm_num
  · obtain ⟨i, m⟩ := im
    obtain rfl | rfl | rfl := fin_three i <;> obtain rfl | rfl | rfl := fin_three m <;>
      simp [footPlace, markSlope, nestCentres] <;> norm_num
  · obtain ⟨i, m⟩ := im
    obtain ⟨hy1, hy2⟩ := hy
    have hz : |preHeight y - 7 / 50| < 1 / 2000 := by
      rw [abs_lt]; simp only [preHeight]; constructor <;> linarith
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    have hc : Continuous fun ρ ↦ innerStretch ρ * ![3 / 5, 1, 3 / 5] m :=
      continuous_innerStretch.mul continuous_const
    obtain ⟨h0, h1⟩ := innerStretch_ends
    obtain ⟨ρ, hρ, eg⟩ := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 57 / 200 by norm_num)
      hc.continuousOn (show preHeight y ∈ Icc _ _ from
        ⟨by obtain rfl | rfl | rfl := fin_three m <;> simp <;> linarith,
          by obtain rfl | rfl | rfl := fin_three m <;> simp [h1] <;> linarith⟩)
    change innerStretch ρ * ![3 / 5, 1, 3 / 5] m = preHeight y at eg
    obtain ⟨hb, hD⟩ := hup i m (g := innerStretch ρ) (by rw [eg]; exact hz)
    have hp := (spokePoint_upright r (d := holeDegrees k l p i) one_pos hb hD).1
    rw [eg, viewY_preHeight] at hp
    refine ⟨_, ⟨bottom_spoke_mem r σ ((mem_footMarks k l p).1 hm) hρ one_pos, ?_⟩, hp⟩
    rw [hp]
    have habs : |footPlace (i, m)| ≤ 1 := by
      obtain rfl | rfl | rfl := fin_three i <;> obtain rfl | rfl | rfl := fin_three m <;>
        simp [footPlace, markSlope, nestCentres] <;> norm_num
    exact ⟨by simpa using habs, by simp, by simp; constructor <;> linarith⟩
  · obtain ⟨hd, -⟩ := hd
    have hfr := isFramedLeft_viewedPicture r hd
    obtain ⟨q, hq, t, ht, a, ha, rfl⟩ := (mem_ribbons_viewedPicture σ k l p r).1 hd
    obtain ⟨-, -, hy1, hy2⟩ := hU
    change 1 ≤ viewedCurve σ k l p q t 1 at hy1
    change viewedCurve σ k l p q t 1 ≤ 1 + δ at hy2
    rw [viewedCurve_one, viewY] at hy1 hy2
    obtain ⟨i, m, -, hm, ρ, hρ, a', ha', ez, e⟩ :=
      band_point_bottom r hq ht (by linarith) ha
    rw [e] at hfr ⊢
    obtain ⟨hb, hD⟩ :=
      hup i m (g := innerStretch ρ) (by rw [← ez, abs_lt]; constructor <;> linarith)
    obtain ⟨h1, h2, h3, h4⟩ := spokePoint_upright r (d := holeDegrees k l p i) ha' hb hD
    exact ⟨(i, m), (mem_footMarks k l p).2 hm, by rw [h1]; simp, by rw [h1]; simp, hfr, h2, h3,
      h4⟩

end Canon.RoundPants
