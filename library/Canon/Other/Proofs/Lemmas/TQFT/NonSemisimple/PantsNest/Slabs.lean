import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Branches
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Evaluation

/-!
# The slabs of the drawing of two nested pants

A picture made of the branches of two nested round pants and of their two coupons shows, from the
bottom to the top, the coupon of the outer pants, the minimum of its arch, the coupon of the inner
pants and the minimum of its arch.

## Main definitions

* `Canon.RoundPants.present`, `Canon.RoundPants.outerSquare`, `Canon.RoundPants.innerSquare`.

## Main results

* `Canon.RoundPants.isWordPicture_nestLeft`, `Canon.RoundPants.isWordPicture_nestRight`.
-/

noncomputable section

open Set Function

namespace Canon.RoundPants

open Skein (Branch IsBranched IsSlab IsSlice IsWordPicture flatCoupon SpacePicture)
open UnrolledWeightModule (lineEnds degreeIndices fusionGenerator fusionGenerator_congr
  nestLeftSlices nestRightSlices highestWeightModule periodicity)
open SlicedTangle (Slice Generator)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (σ : Bool) (k l p : ℤ)

/-- The strands of a list that are present. -/
def present (L : List NestStrand) : List (PresentStrand σ k l p) :=
  L.filterMap fun s ↦ if h : strandDegree σ k l p s ≠ 0 then some ⟨s, h⟩ else none

variable {σ k l p}

@[simp]
theorem mem_present {L : List NestStrand} {x : PresentStrand σ k l p} :
    x ∈ present σ k l p L ↔ x.1 ∈ L := by
  simp only [present, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, e⟩
    split_ifs at e
    cases Option.some.inj e
    exact hs
  · exact fun h ↦ ⟨x.1, h, dif_pos x.2⟩

theorem present_append (L L' : List NestStrand) :
    present σ k l p (L ++ L') = present σ k l p L ++ present σ k l p L' :=
  List.filterMap_append

theorem present_cons_cons (s s' : NestStrand) (L : List NestStrand) :
    present σ k l p (s :: s' :: L) = present σ k l p [s] ++ present σ k l p (s' :: L) :=
  present_append [s] (s' :: L)

theorem pairwise_present {R : NestStrand → NestStrand → Prop} {L : List NestStrand}
    (h : L.Pairwise R) : (present σ k l p L).Pairwise fun x x' ↦ R x.1 x'.1 := by
  rw [present, List.pairwise_filterMap]
  exact h.imp fun {a b} hab x hx x' hx' ↦ by
    split_ifs at hx hx'
    cases Option.some.inj hx
    cases Option.some.inj hx'
    exact hab

variable {r : ℕ} [r.AtLeastTwo]

theorem tips_present_singleton (s : NestStrand) :
    (present σ k l p [s]).map (fun x ↦ (nestBranch σ k l p r x).tip) =
      if strandDegree σ k l p s = 0 then [] else [(strandColour σ k l p r s, !strandRises s)] := by
  by_cases h : strandDegree σ k l p s = 0 <;> simp [present, nestBranch, h]

theorem lineEnds_degreeIndices (d : ℤ) :
    lineEnds r (degreeIndices r [d]) = if d = 0 then [] else [((periodicity r).obj ⟨d⟩, true)] := by
  by_cases h : d = 0 <;> simp [lineEnds, degreeIndices, h]
  rfl

/-! ### Heights -/

theorem preHeight_mem {zlo zhi y : ℝ} (hy : y ∈ Icc (viewY zhi) (viewY zlo)) :
    preHeight y ∈ Icc zlo zhi := by
  obtain ⟨h1, h2⟩ := hy
  simp only [viewY, preHeight, mem_Icc] at h1 h2 ⊢
  constructor <;> linarith

theorem nestBranch_spans {zlo zhi : ℝ} (hz : 7 / 50 ≤ zlo ∧ zhi ≤ 29 / 10)
    {x : PresentStrand σ k l p} (hlo : chainLo σ x.1 ≤ zlo) (hhi : zhi ≤ chainHi x.1) :
    (nestBranch σ k l p r x).lo ≤ viewY zhi ∧ viewY zlo ≤ (nestBranch σ k l p r x).hi := by
  simp only [nestBranch, viewY]
  obtain ⟨hz1, hz2⟩ := hz
  exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩

theorem nestBranch_lo_eq {x : PresentStrand σ k l p} (h : chainHi x.1 ≤ 29 / 10) :
    (nestBranch σ k l p r x).lo = viewY (chainHi x.1) :=
  max_eq_right (by simp only [viewY]; linarith)

theorem nestBranch_hi_eq {x : PresentStrand σ k l p} (h : 7 / 50 ≤ chainLo σ x.1) :
    (nestBranch σ k l p r x).hi = viewY (chainLo σ x.1) :=
  min_eq_right (by simp only [viewY]; linarith)

theorem nestBranch_point_viewY (x : PresentStrand σ k l p) (z : ℝ) :
    (nestBranch σ k l p r x).point (viewY z) =
      !₂[viewX σ (chainX σ (outerOffset σ k l p) (innerOffset σ k l p) x.1 z) z, viewY z, 0] := by
  simp [nestBranch, strandPoint, preHeight_viewY]

/-- Strands in the order of descending ranks, all that pass between two heights, make a slab. -/
theorem isSlab_present {L M R : List NestStrand} {zlo zhi : ℝ}
    (hz : 7 / 50 ≤ zlo ∧ zhi ≤ 29 / 10)
    (hspan : ∀ s ∈ L ++ R, chainLo σ s ≤ zlo ∧ zhi < chainHi s)
    (hrow : (L ++ R).Pairwise fun s s' ↦ rank σ s' < rank σ s)
    (hmid : ∀ m ∈ M, (∀ s ∈ L, rank σ m < rank σ s) ∧ ∀ s ∈ R, rank σ s < rank σ m)
    (hex : ∀ s, chainLo σ s ≤ zhi → zlo ≤ chainHi s → s ∈ L ++ M ++ R) :
    IsSlab (nestBranch σ k l p r) (present σ k l p L) (present σ k l p M) (present σ k l p R)
      (viewY zhi) (viewY zlo) := by
  have hin : ∀ x : PresentStrand σ k l p, x.1 ∈ L ++ R → ∀ y ∈ Icc (viewY zhi) (viewY zlo),
      y ∈ Icc (nestBranch σ k l p r x).lo (nestBranch σ k l p r x).hi := fun x hx y hy ↦ by
    obtain ⟨h1, h2⟩ := hspan _ hx
    obtain ⟨h3, h4⟩ := nestBranch_spans (r := r) hz h1 h2.le
    exact ⟨h3.trans hy.1, hy.2.trans h4⟩
  have hlt : ∀ x x' : PresentStrand σ k l p, rank σ x'.1 < rank σ x.1 →
      (x.1 ∈ L ++ R ∨ x'.1 ∈ L ++ R) → ∀ y ∈ Icc (viewY zhi) (viewY zlo),
      y ∈ Icc (nestBranch σ k l p r x).lo (nestBranch σ k l p r x).hi →
      y ∈ Icc (nestBranch σ k l p r x').lo (nestBranch σ k l p r x').hi →
      (nestBranch σ k l p r x).point y 0 < (nestBranch σ k l p r x').point y 0 :=
    fun x x' hr hor y hy hyx hyx' ↦ nestBranch_lt hr hyx hyx' fun he ↦ by
      refine (preHeight_mem hy).2.trans_lt ?_
      rcases hor with h | h
      · exact (hspan _ h).2
      · refine lt_of_lt_of_eq (hspan _ h).2 ?_
        rcases he with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', chainHi]
  obtain ⟨hL, hR, hLR⟩ := List.pairwise_append.1 hrow
  have mL : ∀ {x : PresentStrand σ k l p}, x ∈ present σ k l p L → x.1 ∈ L ++ R := fun h ↦
    List.mem_append_left _ (mem_present.1 h)
  have mR : ∀ {x : PresentStrand σ k l p}, x ∈ present σ k l p R → x.1 ∈ L ++ R := fun h ↦
    List.mem_append_right _ (mem_present.1 h)
  exact
    { left_spans := fun x hx ↦ nestBranch_spans hz (hspan _ (mL hx)).1 (hspan _ (mL hx)).2.le
      right_spans := fun x hx ↦ nestBranch_spans hz (hspan _ (mR hx)).1 (hspan _ (mR hx)).2.le
      left_sorted := (pairwise_present hL).imp_of_mem fun hx hx' h y hy ↦
        hlt _ _ h (.inl (mL hx)) y hy (hin _ (mL hx) y hy) (hin _ (mL hx') y hy)
      right_sorted := (pairwise_present hR).imp_of_mem fun hx hx' h y hy ↦
        hlt _ _ h (.inl (mR hx)) y hy (hin _ (mR hx) y hy) (hin _ (mR hx') y hy)
      left_middle := fun x hx m hm y hy hym ↦ hlt x m
        ((hmid _ (mem_present.1 hm)).1 _ (mem_present.1 hx)) (.inl (mL hx)) y hy
        (hin _ (mL hx) y hy) hym
      middle_right := fun m hm x hx y hy hym ↦ hlt m x
        ((hmid _ (mem_present.1 hm)).2 _ (mem_present.1 hx)) (.inr (mR hx)) y hy hym
        (hin _ (mR hx) y hy)
      left_right := fun x hx x' hx' y hy ↦ hlt x x'
        (hLR _ (mem_present.1 hx) _ (mem_present.1 hx')) (.inl (mL hx)) y hy (hin _ (mL hx) y hy)
        (hin _ (mR hx') y hy)
      exhaustive := fun x y hy hyx ↦ by
        obtain ⟨h1, h2⟩ := (mem_nestBranch σ k l p r hyx).1
        obtain ⟨h3, h4⟩ := preHeight_mem hy
        simpa [or_assoc] using hex x.1 (h1.trans h4) (h3.trans h2) }

/-! ### The coupons -/

variable (σ k l p r)

/-- The coupon of the outer pants in the drawing. -/
abbrev outerSquare : (Icc (0 : ℝ × ℝ) 1 → E3) ×
    CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (fun q ↦ flatCoupon outerCorner (10 / 79) (25 / 69) q, outerLabel σ k l p r)

/-- The coupon of the inner pants in the drawing. -/
abbrev innerSquare : (Icc (0 : ℝ × ℝ) 1 → E3) ×
    CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (fun q ↦ flatCoupon (innerCorner σ) (5 / 158) (25 / 276) q, innerLabel σ k l p r)

/-- The strands left of the coupon of the inner pants. -/
def leftOfInner : List NestStrand :=
  bif σ then [.inl 6, .inl 5, .inl 4, .inl 2] else [.inl 6]

/-- The strands right of the coupon of the inner pants. -/
def rightOfInner : List NestStrand :=
  bif σ then [.inl 0] else [.inl 4, .inl 2, .inl 1, .inl 0]

/-- The strand that ends on the coupon of the inner pants from the outer one. -/
def innerStem : NestStrand := .inl (bif σ then 1 else 5)

variable {σ k l p r}

private theorem flatCoupon_eq (c : E3) (w h : ℝ) (q : ℝ × ℝ) :
    flatCoupon c w h q = !₂[c 0 + w * q.1, c 1 + h * q.2, c 2] := by
  ext i
  fin_cases i <;> simp [flatCoupon]

theorem preHeight_flatCoupon {c : E3} {w zt zb : ℝ} (hc : c 1 = viewY zt) (hz : zb ≤ zt)
    (q : Icc (0 : ℝ × ℝ) 1) :
    preHeight (flatCoupon c w (50 / 69 * (zt - zb)) q 1) ∈ Icc zb zt := by
  obtain ⟨⟨-, h0⟩, -, h1⟩ := q.2
  simp only [Prod.snd_zero, Prod.snd_one] at h0 h1
  simp only [flatCoupon_eq, hc, preHeight, viewY, mem_Icc]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor <;> nlinarith

theorem abscissaAt_special (δ : ℝ) :
    abscissaAt δ 3 (11 / 4) = 0 ∧ abscissaAt δ 2 (3 / 2) = 0 ∧ abscissaAt δ 4 (3 / 2) = 0 ∧
      abscissaAt δ 1 (9 / 4) = coreX δ 4 0 ∧ abscissaAt δ 5 (9 / 4) = coreX δ 5 0 := by
  have key : ∀ (j : Fin 7) {t z x : ℝ}, t ∈ span j → coreZ (arcAt j) t = z →
      coreX δ (arcAt j) t = x → abscissaAt δ j z = x := fun j t z x ht hz hx ↦ by
    rw [← hz, abscissaAt_coreZ δ j ht, hx]
  refine ⟨key 3 (t := 1) ?_ ?_ ?_, key 2 (t := 1 / 2) ?_ ?_ ?_, key 4 (t := 1 / 2) ?_ ?_ ?_,
    key 1 (t := 0) ?_ ?_ rfl, key 5 (t := 0) ?_ ?_ rfl⟩ <;>
  simp [span, arcAt, coreZ, coreX, squareHalf, bend] <;> norm_num

theorem abscissaAt_sides {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) {j : Fin 7} {z : ℝ}
    (hz : z ∈ branchDom j) :
    (j = 0 → abscissaAt δ j z ≤ -54 / 25) ∧ (j = 6 → 54 / 25 ≤ abscissaAt δ j z) ∧
      (j = 1 ∨ j = 2 → abscissaAt δ j z ≤ 0) ∧ (j = 4 ∨ j = 5 → 0 ≤ abscissaAt δ j z) ∧
      (3 / 5 ≤ z → (j = 0 → abscissaAt δ j z ≤ -14 / 5) ∧ (j = 6 → 14 / 5 ≤ abscissaAt δ j z) ∧
        (j = 2 → -6 / 5 ≤ abscissaAt δ j z) ∧ (j = 4 → abscissaAt δ j z ≤ 6 / 5)) := by
  obtain ⟨t, ht, rfl, e⟩ := exists_param δ hz
  rw [e]
  have hd := hδ.1
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> simp [arcAt]
  · obtain ⟨⟨-, h⟩, -, h', -⟩ := side_bounds (δ := δ) ht
    exact ⟨by linarith, fun hz ↦ by linarith [h' hz]⟩
  · linarith [(branchlet_leg_bounds hδ ht).1.2]
  · obtain ⟨⟨-, h⟩, -, h', -⟩ := arch_bounds (δ := δ) ht
    exact ⟨h, fun hz ↦ by linarith [h' hz]⟩
  · obtain ⟨e, f, m⟩ := arch_mirror δ t
    obtain ⟨⟨-, h⟩, -, h', -⟩ := arch_bounds (δ := δ) (m ht)
    exact ⟨by linarith, fun hz ↦ by linarith [h' (by linarith)]⟩
  · obtain ⟨⟨-, h⟩, -, -, -, e, -⟩ := branchlet_leg_bounds (t := t) hδ ht
    linarith
  · obtain ⟨e, f, m⟩ := side_mirror δ t
    obtain ⟨⟨-, h⟩, -, h', -⟩ := side_bounds (δ := δ) (m ht)
    exact ⟨by linarith, fun hz ↦ by linarith [h' (by linarith)]⟩

/-- Beside the coupon of the inner pants the strands of the two sides are off its width. -/
theorem chainX_beside_inner {δ δ' : ℝ} (hδ : δ ∈ Icc 0 portOffset) (hδ' : δ' ∈ Icc 0 portOffset)
    {s : NestStrand} {z : ℝ} (hz : z ∈ Icc (chainLo σ s) (chainHi s)) :
    (s ∈ leftOfInner σ → holeCentre σ + 1 / 16 < chainX σ δ δ' s z) ∧
      (s ∈ rightOfInner σ → chainX σ δ δ' s z < holeCentre σ - 1 / 16) := by
  obtain ⟨hI, hO⟩ := follow_spec σ hz
  simp only [chainX]
  rcases hf : follow σ s z with ⟨b | b, i⟩ <;> simp only [branchX]
  · obtain ⟨hd, hu⟩ := hO i hf
    obtain ⟨h0, h6, h12, h45, hhigh⟩ := abscissaAt_sides hδ hd
    have hs : s = .inl i := by
      rcases s with j | q
      · simp only [follow] at hf
        split_ifs at hf
        · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
            simp [under] at hf <;> subst hf <;> rfl
        · exact congrArg Sum.inl (congrArg Prod.snd hf)
      · simp [follow] at hf
    subst hs
    constructor <;> intro hm <;> cases σ <;>
      simp [leftOfInner, rightOfInner] at hm <;>
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
      simp at hm <;> simp [under, seam, holeCentre] at hu hhigh h0 h6 h12 h45 ⊢ <;>
      first
        | linarith
        | linarith [(hhigh (by linarith))]
  · obtain ⟨hd, -, -⟩ := hI i hf
    obtain ⟨h0, h6, -⟩ := abscissaAt_sides hδ' hd
    rcases s with j | q
    · simp only [follow] at hf
      split_ifs at hf
      · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
          simp [under] at hf <;> subst hf <;>
          simp [leftOfInner, rightOfInner, holeCentre] at h0 h6 ⊢ <;> linarith
      · simp at hf
    · constructor <;> intro hm <;> cases σ <;> simp [leftOfInner, rightOfInner] at hm

theorem nestShift_near_hole {x : ℝ} (h : |x - holeCentre σ| ≤ 1 / 16) : nestShift σ x = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  cases σ <;> simp [holeCentre, nestShift, rightShift] at h1 h2 ⊢ <;>
    rw [leftShift_of_le (by linarith)]

/-- Of two legs the right one of the degrees comes first, if it is present. -/
theorem getElem_present_legs {sR sL : NestStrand} {d : ℤ × ℤ}
    (hR : strandDegree σ k l p sR = d.2) (hL : strandDegree σ k l p sL = d.1) {j : ℕ}
    (hj : j < (present σ k l p [sR, sL]).length) :
    ((present σ k l p [sR, sL])[j]).1 = if d.2 ≠ 0 ∧ j = 0 then sR else sL := by
  by_cases h2 : d.2 = 0 <;> by_cases h1 : d.1 = 0 <;> simp [present, hR, hL, h1, h2] at hj ⊢ <;>
    rcases j with _ | _ | j <;> simp_all


theorem port_upper {d : ℤ × ℤ} {sR sL : NestStrand} (hR : strandDegree σ k l p sR = d.2)
    (hL : strandDegree σ k l p sL = d.1) {f : NestStrand → ℝ} {c : ℝ → ℝ}
    (h5 : f sR = c (coreX (offset d.1 d.2) 5 0)) (h4 : f sL = c (coreX (offset d.1 d.2) 4 0))
    {j : ℕ} (hj : j < (label d.1 d.2 r).top.length)
    (hj' : j < (present σ k l p [sR, sL]).length) :
    f ((present σ k l p [sR, sL])[j]).1 =
      c (1 / 4 - ((label d.1 d.2 r).portPoint (.inr ⟨j, hj⟩)).1 / 2) := by
  have h := (label_upper d.1 d.2 r ⟨j, hj⟩).2.2.2.2
  rw [getElem_present_legs hR hL hj', ← h, upperLeg]
  split_ifs <;> assumption

/-- The heights of the two coupons. -/
theorem preHeight_coupons {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))}
    (hQ : P.coupons = {outerSquare σ k l p r, innerSquare σ k l p r}) {d} (hd : d ∈ P.coupons)
    (q : Icc (0 : ℝ × ℝ) 1) :
    d = outerSquare σ k l p r ∧ preHeight (d.1 q 1) ∈ Icc (9 / 4) (11 / 4) ∨
      d = innerSquare σ k l p r ∧ preHeight (d.1 q 1) ∈ Icc (9 / 16) (11 / 16) := by
  rw [hQ] at hd
  rcases hd with rfl | rfl
  · have h := preHeight_flatCoupon (c := outerCorner) (w := 10 / 79) (zt := 11 / 4) (zb := 9 / 4)
      (by simp [outerCorner]) (by norm_num) q
    rw [show (50 / 69 * (11 / 4 - 9 / 4) : ℝ) = 25 / 69 by norm_num] at h
    exact .inl ⟨rfl, h⟩
  · have h := preHeight_flatCoupon (c := innerCorner σ) (w := 5 / 158) (zt := 11 / 16)
      (zb := 9 / 16) (by simp [innerCorner]) (by norm_num) q
    rw [show (50 / 69 * (11 / 16 - 9 / 16) : ℝ) = 25 / 276 by norm_num] at h
    exact .inr ⟨rfl, h⟩

/-- The slab of the coupon of the outer pants. -/
theorem isSlice_outerSquare {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} (hP : IsBranched P (nestBranch σ k l p r))
    (hQ : P.coupons = {outerSquare σ k l p r, innerSquare σ k l p r}) :
    IsSlice P ⟨(present σ k l p [.inl 6]).map (fun x ↦ (nestBranch σ k l p r x).tip),
      .coupon (outerLabel σ k l p r).box,
      (present σ k l p [.inl 0]).map (fun x ↦ (nestBranch σ k l p r x).tip)⟩
      (viewY (29 / 10)) (viewY (19 / 10)) := by
  obtain ⟨hδ, hδ'⟩ := offsets_mem σ k l p
  have hc : (outerCorner : E3) 0 = -(5 / 79) ∧ (outerCorner : E3) 1 = viewY (11 / 4) ∧
      (outerCorner : E3) 2 = 0 := by simp [outerCorner]
  have hh : (outerCorner : E3) 1 + 25 / 69 = viewY (9 / 4) := by
    rw [hc.2.1]; simp only [viewY]; norm_num
  obtain ⟨e3, -, -, e1, e5⟩ := abscissaAt_special (outerOffset σ k l p)
  have hup : ∀ {x z : ℝ}, 9 / 4 ≤ z → z ≤ 11 / 4 → viewX σ x z = -(20 / 79) * x := fun h h' ↦
    viewX_affine σ ⟨by linarith, by linarith⟩ (.inr (by linarith))
  have hfar : ∀ {z : ℝ}, z ∈ Icc (9 / 4 : ℝ) (11 / 4) →
      54 / 25 ≤ chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (.inl 6) z ∧
        chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (.inl 0) z ≤ -54 / 25 := by
    intro z hz
    have hd : z ∈ branchDom 6 ∧ z ∈ branchDom 0 := by
      simp [branchDom]; constructor <;> linarith [hz.1, hz.2]
    have h6 := (abscissaAt_sides hδ hd.1).2.1 rfl
    have h0 := (abscissaAt_sides hδ hd.2).1 rfl
    have hs : ¬z ≤ seam 6 ∧ ¬z ≤ seam 0 := by
      simp [seam]; linarith [hz.1]
    simp [chainX, follow, hs, branchX]
    exact ⟨h6, h0⟩
  refine hP.isSlice_coupon (S := present σ k l p [.inl 3]) (T := present σ k l p [.inl 5, .inl 1])
    (c := outerCorner) (w := 10 / 79) (h := 25 / 69) (by norm_num) (by norm_num) ?_ ?_ rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hc.2.1]; simp only [viewY]; norm_num
  · rw [hh]; simp only [viewY]; norm_num
  · rw [tips_present_singleton]
    refine ((label_bottom _ _ r).trans ?_).symm
    simp [strandDegree, branchletDegree, arcAt, legDegree, strandColour, branchletColour,
      strandRises, rises]
  · rw [present_cons_cons, List.map_append, tips_present_singleton, tips_present_singleton]
    refine ((label_top _ _ r).trans ?_).symm
    simp [strandDegree, branchletDegree, arcAt, legDegree, strandColour, branchletColour,
      strandRises, rises]
  · rw [← present_append]
    refine isSlab_present ⟨by norm_num, le_rfl⟩ ?_ ?_ ?_ fun s h1 h2 ↦ ?_
    · simp [chainLo, chainHi, under, nestBottom, nestTop']
      cases σ <;> simp <;> norm_num
    · cases σ <;> simp [rank]
    · cases σ <;> simp [rank]
    · rcases s with j | q
      · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          simp [chainHi, squareHalf] at h2 ⊢ <;> linarith
      · obtain rfl | rfl | rfl | rfl := fin_four q <;> simp [chainHi, squareHalf] at h2 <;> linarith
  · intro x hx
    have hx1 := List.mem_singleton.1 (mem_present.1 hx)
    refine ⟨(nestBranch_spans (r := r) (zlo := 11 / 4) ⟨by norm_num, le_rfl⟩ ?_ ?_).1, ?_⟩
    · simp [hx1, chainLo, squareHalf]; norm_num
    · simp [hx1, chainHi, nestTop']; norm_num
    · rw [hc.2.1, nestBranch_hi_eq] <;> simp [hx1, chainLo, squareHalf] <;> norm_num
  · intro x hx
    have hx1 : chainHi x.1 = 9 / 4 ∧ chainLo σ x.1 ≤ 19 / 10 := by
      have := mem_present.1 hx
      simp at this
      rcases this with e | e <;> cases σ <;>
        simp [e, chainHi, chainLo, under, nestBottom, squareHalf] <;> norm_num
    refine ⟨?_, (nestBranch_spans (r := r) (zhi := 9 / 4) ⟨by norm_num, by norm_num⟩ hx1.2
      hx1.1.ge).2⟩
    rw [hh, nestBranch_lo_eq (by rw [hx1.1]; norm_num), hx1.1]
  · exact (pairwise_present (R := fun _ _ ↦ False) (List.pairwise_singleton _ _)).imp False.elim
  · refine (pairwise_present (L := [.inl 5, .inl 1]) (R := fun s s' ↦ s = .inl 5 ∧ s' = .inl 1)
      (by simp)).imp fun {x x'} ⟨e, e'⟩ y hy ↦ ?_
    rw [hh] at hy
    obtain ⟨hlo, hhi⟩ := preHeight_mem hy
    have hspan : ∀ w : PresentStrand σ k l p, w.1 = .inl 5 ∨ w.1 = .inl 1 →
        y ∈ Icc (nestBranch σ k l p r w).lo (nestBranch σ k l p r w).hi := fun w hw ↦ by
      obtain ⟨h1, h2⟩ := nestBranch_spans (r := r) (x := w) (zlo := 19 / 10) (zhi := 9 / 4)
        ⟨by norm_num, by norm_num⟩
        (by rcases hw with e | e <;> cases σ <;>
              simp [e, chainLo, under, nestBottom, squareHalf] <;> norm_num)
        (by rcases hw with e | e <;> simp [e, chainHi, squareHalf] <;> norm_num)
      exact ⟨h1.trans hy.1, hy.2.trans h2⟩
    exact nestBranch_lt (by cases σ <;> simp [e, e', rank]) (hspan _ (.inl e)) (hspan _ (.inr e'))
      (by simp [e, e'])
  · intro i hi
    have hm : ∀ x ∈ present σ k l p [.inl 3], x.1 = .inl 3 := fun x hx ↦
      List.mem_singleton.1 (mem_present.1 hx)
    rw [(label_lower _ _ r ⟨i, hi⟩).2.2, hc.2.1, nestBranch_point_viewY,
      hm _ (List.getElem_mem _), flatCoupon_eq]
    simp [chainX, follow, seam, branchX, hup (show (9 / 4 : ℝ) ≤ 11 / 4 by norm_num) le_rfl,
      hc]
    norm_num
    exact e3
  · intro j hj
    have hp2 := (label_upper _ _ r ⟨j, hj⟩).2.2.1
    have key := port_upper (σ := σ) (k := k) (l := l) (p := p) (r := r)
      (d := outerDegrees σ k l p) (sR := .inl 5) (sL := .inl 1)
      (f := fun s ↦ chainX σ (outerOffset σ k l p) (innerOffset σ k l p) s (9 / 4)) (c := id)
      rfl rfl (by
        have : ¬(9 / 4 : ℝ) ≤ seam 5 := by simp [seam]; norm_num
        simp [chainX, follow, this, branchX]; exact e5)
      (by
        have : ¬(9 / 4 : ℝ) ≤ seam 1 := by simp [seam]; norm_num
        simp [chainX, follow, this, branchX]; exact e1) hj
    rw [hh, nestBranch_point_viewY, key, flatCoupon_eq, hp2,
      hup le_rfl (show (9 / 4 : ℝ) ≤ 11 / 4 by norm_num), hc.1, hc.2.2, ← hh]
    simp only [id, mul_one]
    congr 2
    ring
  · rw [hQ]; exact .inl rfl
  · intro d hd q hy
    rcases preHeight_coupons hQ hd q with ⟨e, -⟩ | ⟨-, h⟩
    · exact e
    · linarith [h.2, (preHeight_mem hy).1]
  · intro x hx y hy
    have hx1 := List.mem_singleton.1 (mem_present.1 hx)
    rw [hc.2.1, show viewY (11 / 4) + 25 / 69 = viewY (9 / 4) from hc.2.1 ▸ hh] at hy
    obtain ⟨hlo, hhi⟩ := preHeight_mem hy
    have h := strictAnti_viewX σ (preHeight y) (lt_of_lt_of_le
      (show (1 / 4 : ℝ) < 54 / 25 by norm_num) (hfar ⟨hlo, hhi⟩).1)
    simp only [hup hlo hhi] at h
    simp [nestBranch, strandPoint, hx1, hc, hup hlo hhi]
    linarith
  · intro x hx y hy
    have hx1 := List.mem_singleton.1 (mem_present.1 hx)
    rw [hc.2.1, show viewY (11 / 4) + 25 / 69 = viewY (9 / 4) from hc.2.1 ▸ hh] at hy
    obtain ⟨hlo, hhi⟩ := preHeight_mem hy
    simp [nestBranch, strandPoint, hx1, hc, hup hlo hhi]
    linarith [(hfar ⟨hlo, hhi⟩).2]

/-- A slab with the minimum of one of the two arches, seen as it is in the drawing. -/
theorem isSlice_nestCup {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} (hP : IsBranched P (nestBranch σ k l p r))
    (hQ : P.coupons = {outerSquare σ k l p r, innerSquare σ k l p r})
    {L R : List NestStrand} {sr sl : NestStrand} {zlo zm zhi : ℝ}
    (hpair : sr = .inl 4 ∧ sl = .inl 2 ∧ zm = 3 / 2 ∨ sr = .inr 2 ∧ sl = .inr 1 ∧ zm = 3 / 8)
    (hz : 7 / 50 ≤ zlo ∧ zhi ≤ 29 / 10) (hm : zlo < zm ∧ zm < zhi)
    (hfree : zhi < 9 / 16 ∨ 11 / 16 < zlo ∧ zhi < 9 / 4)
    (hspan : ∀ s ∈ L ++ R, chainLo σ s ≤ zlo ∧ zhi < chainHi s)
    (hrow : (L ++ R).Pairwise fun s s' ↦ rank σ s' < rank σ s)
    (hmid : ∀ m ∈ [sr, sl], (∀ s ∈ L, rank σ m < rank σ s) ∧ ∀ s ∈ R, rank σ s < rank σ m)
    (hex : ∀ s, chainLo σ s ≤ zhi → zlo ≤ chainHi s → s ∈ L ++ [sr, sl] ++ R) :
    IsSlice P ⟨(present σ k l p L).map (fun x ↦ (nestBranch σ k l p r x).tip),
      .cup (highestWeightModule r 0, true),
      (present σ k l p R).map (fun x ↦ (nestBranch σ k l p r x).tip)⟩ (viewY zhi) (viewY zlo) := by
  have hfacts : strandDegree σ k l p sr = 1 ∧ strandDegree σ k l p sl = 1 ∧
      chainHi sr = zm ∧ chainHi sl = zm ∧ chainLo σ sr ≤ zlo ∧ chainLo σ sl ≤ zlo ∧
      rank σ sl < rank σ sr ∧ zm ≤ 29 / 10 := by
    have h := hz.1
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases σ <;>
      simp [strandDegree, branchletDegree, arcAt, innerAt, legDegree, chainHi, chainLo, under,
        nestBottom, rank] <;> norm_num <;> linarith
  obtain ⟨dr, dl, hhr, hhl, hlr, hll, hrk, hzm⟩ := hfacts
  have nr : strandDegree σ k l p sr ≠ 0 := by simp [dr]
  have nl : strandDegree σ k l p sl ≠ 0 := by simp [dl]
  set i : PresentStrand σ k l p := ⟨sr, nr⟩
  set j : PresentStrand σ k l p := ⟨sl, nl⟩
  have hslab := isSlab_present (k := k) (l := l) (p := p) (r := r) hz hspan hrow hmid hex
  rw [show present σ k l p [sr, sl] = [i, j] by simp [present, dr, dl, i, j]] at hslab
  refine hP.isSlice_cup (i := i) (j := j) (m := viewY zm) rfl rfl hslab
    ⟨strictAnti_viewY hm.2, strictAnti_viewY hm.1⟩ (fun d hd q hy ↦ ?_) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_
    fun y hy ↦ ?_
  · have h' := preHeight_mem hy
    rcases preHeight_coupons hQ hd q with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases hfree with g | g <;>
      linarith [h.1, h.2, h'.1, h'.2]
  · simp only [nestBranch, i]
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [strandColour, branchletColour, colour, strandRises, rises, arcAt, innerAt]
  · exact (nestBranch_spans (r := r) (x := i) (zhi := zm) ⟨hz.1, hzm⟩ hlr hhr.ge).2
  · rw [nestBranch_lo_eq (x := i) (hhr.trans_le hzm), show chainHi i.1 = zm from hhr]
  · simp only [nestBranch, j, TangleEnd.flip]
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [strandColour, branchletColour, colour, strandRises, rises, arcAt, innerAt]
  · exact (nestBranch_spans (r := r) (x := j) (zhi := zm) ⟨hz.1, hzm⟩ hll hhl.ge).2
  · rw [nestBranch_lo_eq (x := j) (hhl.trans_le hzm), show chainHi j.1 = zm from hhl]
  · rw [nestBranch_point_viewY, nestBranch_point_viewY]
    congr 2
    obtain ⟨-, e2, e4, -⟩ := abscissaAt_special (outerOffset σ k l p)
    obtain ⟨-, e2', e4', -⟩ := abscissaAt_special (innerOffset σ k l p)
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [chainX, follow, seam, branchX, innerAt, i, j] <;> norm_num <;>
      simp [e2, e4, e2', e4']
  · obtain ⟨hy1, hy2⟩ := hy
    have hlt : preHeight y < zm := by
      simp only [viewY, preHeight] at hy1 ⊢
      linarith
    have hspan : ∀ w : PresentStrand σ k l p, chainLo σ w.1 ≤ zlo → chainHi w.1 = zm →
        y ∈ Icc (nestBranch σ k l p r w).lo (nestBranch σ k l p r w).hi := fun w h h' ↦ by
      obtain ⟨h1, h2⟩ := nestBranch_spans (r := r) (x := w) (zhi := zm) ⟨hz.1, hzm⟩ h h'.ge
      exact ⟨h1.trans hy1.le, hy2.trans h2⟩
    exact nestBranch_lt hrk (hspan i hlr hhr) (hspan j hll hhl) fun _ ↦ hlt.trans_eq hhr.symm

/-- The slab of the coupon of the inner pants. -/
theorem isSlice_innerSquare {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} (hP : IsBranched P (nestBranch σ k l p r))
    (hQ : P.coupons = {outerSquare σ k l p r, innerSquare σ k l p r}) :
    IsSlice P ⟨(present σ k l p (leftOfInner σ)).map (fun x ↦ (nestBranch σ k l p r x).tip),
      .coupon (innerLabel σ k l p r).box,
      (present σ k l p (rightOfInner σ)).map (fun x ↦ (nestBranch σ k l p r x).tip)⟩
      (viewY 1) (viewY (1 / 2)) := by
  obtain ⟨hδ, hδ'⟩ := offsets_mem σ k l p
  have hc : innerCorner σ 0 = -(20 / 79) * (holeCentre σ + 1 / 16) ∧
      innerCorner σ 1 = viewY (11 / 16) ∧ innerCorner σ 2 = 0 := by simp [innerCorner]
  have hh : innerCorner σ 1 + 25 / 276 = viewY (9 / 16) := by
    rw [hc.2.1]; simp only [viewY]; norm_num
  obtain ⟨e3, -, -, e1, e5⟩ := abscissaAt_special (innerOffset σ k l p)
  have hup : ∀ {x z : ℝ}, 9 / 16 ≤ z → z ≤ 11 / 16 → |x - holeCentre σ| ≤ 1 / 16 →
      viewX σ x z = -(20 / 79) * x := fun h h' hx ↦
    viewX_affine σ ⟨by linarith, by linarith⟩ (.inl (nestShift_near_hole hx))
  have hleg : ∀ s, s = (.inr 3 : NestStrand) ∨ s = (.inr 0 : NestStrand) → chainHi s = 9 / 16 ∧
      chainLo σ s ≤ 1 / 2 := by
    rintro s (rfl | rfl) <;> simp [chainHi, chainLo, nestBottom, squareHalf] <;> norm_num
  have hside : ∀ s ∈ leftOfInner σ ++ rightOfInner σ, chainLo σ s ≤ 1 / 2 ∧ 1 < chainHi s := by
    cases σ <;> simp [leftOfInner, rightOfInner, chainLo, chainHi, under, nestBottom, nestTop',
      squareHalf] <;> norm_num
  have hstem : chainLo σ (innerStem σ) = 11 / 16 ∧ 1 ≤ chainHi (innerStem σ) ∧
      chainX σ (outerOffset σ k l p) (innerOffset σ k l p) (innerStem σ) (11 / 16) =
        holeCentre σ := by
    cases σ <;> simp [innerStem, chainLo, chainHi, under, squareHalf, chainX, follow, seam,
      branchX] <;> norm_num <;> exact e3
  refine hP.isSlice_coupon (S := present σ k l p [innerStem σ])
    (T := present σ k l p [.inr 3, .inr 0]) (c := innerCorner σ) (w := 5 / 158) (h := 25 / 276)
    (by norm_num) (by norm_num) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hc.2.1]; simp only [viewY]; norm_num
  · rw [hh]; simp only [viewY]; norm_num
  · rw [tips_present_singleton]
    refine ((label_bottom _ _ r).trans ?_).symm
    cases σ <;> simp [innerStem, strandDegree, branchletDegree, arcAt, legDegree, strandColour,
      branchletColour, strandRises, rises, outerDegrees, innerDegrees, colour] <;> rfl
  · rw [present_cons_cons, List.map_append, tips_present_singleton, tips_present_singleton]
    refine ((label_top _ _ r).trans ?_).symm
    simp [strandDegree, branchletDegree, arcAt, legDegree, strandColour, branchletColour,
      strandRises, rises, innerAt]
  · rw [← present_append]
    refine isSlab_present ⟨by norm_num, by norm_num⟩ hside ?_ ?_ fun s h1 h2 ↦ ?_
    · cases σ <;> simp [leftOfInner, rightOfInner, rank]
    · cases σ <;> simp [leftOfInner, rightOfInner, innerStem, innerAt, rank]
    · rcases s with j | q
      · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
          simp [leftOfInner, rightOfInner, innerStem, chainLo, squareHalf] at h1 ⊢
        all_goals linarith
      · obtain rfl | rfl | rfl | rfl := fin_four q <;>
          simp [chainHi, squareHalf] at h2 ⊢ <;> linarith
  · intro x hx
    have hx1 := List.mem_singleton.1 (mem_present.1 hx)
    refine ⟨(nestBranch_spans (r := r) (zlo := 11 / 16) ⟨by norm_num, by norm_num⟩
      (hstem.1.le.trans' (by rw [hx1])) (by rw [hx1]; exact hstem.2.1)).1, ?_⟩
    rw [hc.2.1, nestBranch_hi_eq (by rw [hx1, hstem.1]; norm_num), hx1, hstem.1]
  · intro x hx
    have hx1 := hleg x.1 (by simpa using mem_present.1 hx)
    refine ⟨?_, (nestBranch_spans (r := r) (zhi := 9 / 16) ⟨by norm_num, by norm_num⟩ hx1.2
      hx1.1.ge).2⟩
    rw [hh, nestBranch_lo_eq (by rw [hx1.1]; norm_num), hx1.1]
  · exact (pairwise_present (R := fun _ _ ↦ False) (List.pairwise_singleton _ _)).imp False.elim
  · refine (pairwise_present (L := [.inr 3, .inr 0]) (R := fun s s' ↦ s = .inr 3 ∧ s' = .inr 0)
      (by simp)).imp fun {x x'} ⟨e, e'⟩ y hy ↦ ?_
    rw [hh] at hy
    have hspan : ∀ w : PresentStrand σ k l p, w.1 = .inr 3 ∨ w.1 = .inr 0 →
        y ∈ Icc (nestBranch σ k l p r w).lo (nestBranch σ k l p r w).hi := fun w hw ↦ by
      obtain ⟨h1, h2⟩ := nestBranch_spans (r := r) (x := w) (zlo := 1 / 2) (zhi := 9 / 16)
        ⟨by norm_num, by norm_num⟩ (hleg _ hw).2 (hleg _ hw).1.ge
      exact ⟨h1.trans hy.1, hy.2.trans h2⟩
    exact nestBranch_lt (by cases σ <;> simp [e, e', rank, innerAt]) (hspan _ (.inl e))
      (hspan _ (.inr e')) (by simp [e, e'])
  · intro i hi
    have hm : ∀ x ∈ present σ k l p [innerStem σ], x.1 = innerStem σ := fun x hx ↦
      List.mem_singleton.1 (mem_present.1 hx)
    rw [(label_lower _ _ r ⟨i, hi⟩).2.2, hc.2.1, nestBranch_point_viewY, hm _ (List.getElem_mem _),
      hstem.2.2, flatCoupon_eq, hc.1, hc.2.1, hc.2.2,
      hup (by norm_num) le_rfl (by simp)]
    congr 2
    · ring
    · simp
  · intro j hj
    obtain ⟨-, -, hp2, ⟨hp0, hp1⟩, -⟩ := label_upper _ _ r ⟨j, hj⟩
    have key := port_upper (σ := σ) (k := k) (l := l) (p := p) (r := r)
      (d := innerDegrees σ k l p) (sR := .inr 3) (sL := .inr 0)
      (f := fun s ↦ chainX σ (outerOffset σ k l p) (innerOffset σ k l p) s (9 / 16))
      (c := fun u ↦ holeCentre σ + u / 4)
      rfl rfl (by simp [chainX, follow, branchX, innerAt]; norm_num; exact e5)
      (by simp [chainX, follow, branchX, innerAt]; norm_num; exact e1) hj
    rw [hh, nestBranch_point_viewY, key, flatCoupon_eq, hp2, hc.1, hc.2.2,
      hup le_rfl (show (9 / 16 : ℝ) ≤ 11 / 16 by norm_num)
        (abs_le.2 ⟨by linarith, by linarith⟩), ← hh]
    simp only [mul_one]
    congr 2
    ring
  · rw [hQ]; exact .inr rfl
  · intro d hd q hy
    rcases preHeight_coupons hQ hd q with ⟨-, h⟩ | ⟨e, -⟩
    · linarith [h.1, (preHeight_mem hy).2]
    · exact e
  · intro x hx y hy
    rw [hh, hc.2.1] at hy
    obtain ⟨hlo, hhi⟩ := preHeight_mem hy
    have hm := mem_present.1 hx
    obtain ⟨hlo', hhi'⟩ := hside x.1 (List.mem_append_left _ hm)
    have hz : preHeight y ∈ Icc (chainLo σ x.1) (chainHi x.1) :=
      ⟨by linarith, by linarith⟩
    have h := strictAnti_viewX σ (preHeight y)
      ((chainX_beside_inner hδ hδ' hz).1 (mem_present.1 hx))
    simp only [hup hlo hhi (show |holeCentre σ + 1 / 16 - holeCentre σ| ≤ 1 / 16 by norm_num)] at h
    simpa [nestBranch, strandPoint, hc.1] using h
  · intro x hx y hy
    rw [hh, hc.2.1] at hy
    obtain ⟨hlo, hhi⟩ := preHeight_mem hy
    have hm := mem_present.1 hx
    obtain ⟨hlo', hhi'⟩ := hside x.1 (List.mem_append_right _ hm)
    have hz : preHeight y ∈ Icc (chainLo σ x.1) (chainHi x.1) :=
      ⟨by linarith, by linarith⟩
    have h := strictAnti_viewX σ (preHeight y)
      ((chainX_beside_inner hδ hδ' hz).2 (mem_present.1 hx))
    simp only [hup hlo hhi (show |holeCentre σ - 1 / 16 - holeCentre σ| ≤ 1 / 16 by norm_num)] at h
    simp [nestBranch, strandPoint, hc.1]
    linarith

/-- The word of the drawing, in the tips of the present strands. -/
theorem isWordPicture_nest {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} (hP : IsBranched P (nestBranch σ k l p r))
    (hQ : P.coupons = {outerSquare σ k l p r, innerSquare σ k l p r})
    (s : List (TangleEnd (UnrolledWeightModule r))) :
    let tips := fun L ↦ (present σ k l p L).map fun x ↦ (nestBranch σ k l p r x).tip
    IsWordPicture P
      [⟨tips [.inl 6], .coupon (outerLabel σ k l p r).box, tips [.inl 0]⟩,
        ⟨tips [.inl 6, .inl 5], .cup (highestWeightModule r 0, true), tips [.inl 1, .inl 0]⟩,
        ⟨tips (leftOfInner σ), .coupon (innerLabel σ k l p r).box, tips (rightOfInner σ)⟩,
        ⟨tips (leftOfInner σ ++ [.inr 3]), .cup (highestWeightModule r 0, true),
          tips (.inr 0 :: rightOfInner σ)⟩] s (-1) 1 := by
  intro tips
  have e : (-1 : ℝ) = viewY (29 / 10) ∧ (1 : ℝ) = viewY (7 / 50) := by
    simp only [viewY]; norm_num
  rw [e.1, e.2]
  have hmem : ∀ {u v : ℝ}, 7 / 50 < u → u < v → viewY u ∈ Ioo (viewY v) (viewY (7 / 50)) :=
    fun h h' ↦ ⟨strictAnti_viewY h', strictAnti_viewY h⟩
  refine ⟨_, hmem (by norm_num) (by norm_num), isSlice_outerSquare hP hQ,
    viewY 1, hmem (by norm_num) (by norm_num), ?_,
    viewY (1 / 2), hmem (by norm_num) (by norm_num), isSlice_innerSquare hP hQ,
    viewY (1 / 5), hmem (by norm_num) (by norm_num), ?_, ?_⟩
  · refine isSlice_nestCup hP hQ (sr := .inl 4) (sl := .inl 2) (zm := 3 / 2) (.inl ⟨rfl, rfl, rfl⟩)
      ⟨by norm_num, by norm_num⟩ (by norm_num) (.inr (by norm_num)) ?_ ?_ ?_ fun q h1 h2 ↦ ?_
    · cases σ <;> simp [chainLo, chainHi, under, nestBottom, nestTop', squareHalf] <;> norm_num
    · cases σ <;> simp [rank]
    · cases σ <;> simp [rank]
    · rcases q with j | q
      · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
          simp [chainLo, squareHalf] at h1 ⊢
        all_goals linarith
      · obtain rfl | rfl | rfl | rfl := fin_four q <;>
          simp [chainHi, squareHalf] at h2 ⊢ <;> linarith
  · refine isSlice_nestCup hP hQ (sr := .inr 2) (sl := .inr 1) (zm := 3 / 8) (.inr ⟨rfl, rfl, rfl⟩)
      ⟨by norm_num, by norm_num⟩ (by norm_num) (.inl (by norm_num)) ?_ ?_ ?_ fun q h1 h2 ↦ ?_
    · cases σ <;> simp [leftOfInner, rightOfInner, chainLo, chainHi, under, nestBottom, nestTop',
        squareHalf] <;> norm_num
    · cases σ <;> simp [leftOfInner, rightOfInner, rank, innerAt]
    · cases σ <;> simp [leftOfInner, rightOfInner, rank, innerAt]
    · rcases q with j | q
      · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
          simp [leftOfInner, rightOfInner, chainLo, under, squareHalf] at h1 ⊢
        all_goals linarith
      · obtain rfl | rfl | rfl | rfl := fin_four q <;> simp
  · have hslab := isSlab_present (σ := σ) (k := k) (l := l) (p := p) (r := r) (zlo := 7 / 50)
      (zhi := 1 / 5) (L := leftOfInner σ ++ [.inr 3, .inr 2, .inr 1, .inr 0] ++ rightOfInner σ)
      (M := []) (R := []) ⟨le_rfl, by norm_num⟩
      (by cases σ <;> simp [leftOfInner, rightOfInner, chainLo, chainHi, under, nestBottom,
            nestTop', squareHalf] <;> norm_num)
      (by cases σ <;> simp [leftOfInner, rightOfInner, rank, innerAt])
      (by simp) fun q h1 h2 ↦ by
        rcases q with j | q
        · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
            simp [leftOfInner, rightOfInner, chainLo, under, squareHalf] at h1 ⊢
          all_goals linarith
        · obtain rfl | rfl | rfl | rfl := fin_four q <;> simp
    refine hP.isWordPicture_nil _ ?_ hslab.left_spans hslab.left_sorted
      (fun i y hy hi ↦ ?_) fun d hd q hy ↦ ?_
    · have hup : (present σ k l p [.inr 2, .inr 1]).map (fun x ↦ (nestBranch σ k l p r x).tip) =
          [(highestWeightModule r 0, true), (highestWeightModule r 0, false)] := by
        simp [present_cons_cons, tips_present_singleton, strandDegree, branchletDegree, arcAt,
          legDegree, strandColour, branchletColour, colour, strandRises, rises, innerAt]
      have hsplit : leftOfInner σ ++ [.inr 3, .inr 2, .inr 1, .inr 0] ++ rightOfInner σ =
          (leftOfInner σ ++ [.inr 3]) ++ [.inr 2, .inr 1] ++ (.inr 0 :: rightOfInner σ) := by simp
      rw [hsplit, present_append, present_append, List.map_append, List.map_append, hup]
      simp [tips, Slice.tgt, Generator.tgt, TangleEnd.flip]
    · simpa [present] using hslab.exhaustive i y hy hi
    · have h' := preHeight_mem hy
      rcases preHeight_coupons hQ hd q with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h.1, h'.2]

/-- The picture of the nesting on the left shows the slices in which the pants of `k` and `l` is
the inner one. -/
theorem isWordPicture_nestLeft {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} (hP : IsBranched P (nestBranch true k l p r))
    (hQ : P.coupons = {outerSquare true k l p r, innerSquare true k l p r}) :
    IsWordPicture P
      (nestLeftSlices r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p)
      ([(highestWeightModule r 0, false)] ++ lineEnds r (degreeIndices r [k + l + p]) ++
        [(highestWeightModule r 0, true)]) (-1) 1 := by
  convert isWordPicture_nest hP hQ _ using 2
  simp only [nestLeftSlices, leftOfInner, rightOfInner, cond_true, List.cons_append,
    List.nil_append, present_cons_cons, List.map_append, tips_present_singleton,
    lineEnds_degreeIndices]
  simp [strandDegree, branchletDegree, strandColour, branchletColour, strandRises, rises, arcAt,
    innerAt, legDegree, colour, outerDegrees, innerDegrees, TangleEnd.flip]
  exact ⟨rfl, rfl⟩

/-- The picture of the nesting on the right shows the slices in which the pants of `l` and `p` is
the inner one. -/
theorem isWordPicture_nestRight {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} (hP : IsBranched P (nestBranch false k l p r))
    (hQ : P.coupons = {outerSquare false k l p r, innerSquare false k l p r}) :
    IsWordPicture P
      (nestRightSlices r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p)
      ([(highestWeightModule r 0, false)] ++ lineEnds r (degreeIndices r [k + l + p]) ++
        [(highestWeightModule r 0, true)]) (-1) 1 := by
  convert isWordPicture_nest hP hQ _ using 2
  simp only [nestRightSlices, leftOfInner, rightOfInner, cond_false, List.cons_append,
    List.nil_append, present_cons_cons, List.map_append, tips_present_singleton,
    lineEnds_degreeIndices,
    fusionGenerator_congr (r := r) (congrArg (fun x ↦ degreeIndices r [x]) (add_assoc k l p)) rfl]
  simp [strandDegree, branchletDegree, strandColour, branchletColour, strandRises, rises, arcAt,
    innerAt, legDegree, colour, outerDegrees, innerDegrees, TangleEnd.flip]
  exact ⟨rfl, rfl⟩

end Canon.RoundPants
