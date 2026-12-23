import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.RowSlabs

/-!
# The slices of the model graph

Upwards: the lower coupons, the maxima of the points, in the zone of each hole off the pair a circle
and two maxima, in that of the pair a circle and the upper coupons, and above all of them nothing.

## Main results

* `Canon.JohnsonModel.isWordPicture_pointCaps`, `Canon.JohnsonModel.isWordPicture_handlesWord`
* `Canon.JohnsonModel.isWordPicture_pairWord`
* `Canon.JohnsonModel.isSlice_lower`, `Canon.JohnsonModel.isSlice_lowerMirror`
-/

noncomputable section

open Real Set

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)
open Skein (RibbonPicture IsSlice IsWordPicture flatCoupon)
open SlicedTangle (Slice)
open Layout (bottom)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Layout

variable (l : Layout) {i j k : ℕ}

/-- The height between the maximum of point `k` and that of the point before it. -/
def capLevel : ℕ → ℝ
  | 0 => 8 / 5
  | k + 1 => 3 / 2 - 1 / 2 * ((k : ℝ) + 3 / 2) / ((l.points : ℝ) + 1)

lemma capLevel_zero : l.capLevel 0 = bottom 0 := by
  simp [capLevel, bottom, holeAbscissa]
  norm_num

lemma capLevel_mem (hk : k ≤ l.points) : l.capLevel k ∈ Ioc (1 : ℝ) (8 / 5) := by
  cases k with
  | zero => exact ⟨by norm_num [capLevel], le_rfl⟩
  | succ k =>
    have h1 : (k : ℝ) + 1 ≤ l.points := by exact_mod_cast hk
    have h2 : ((k : ℝ) + 3 / 2) / ((l.points : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).2 (by linarith)
    have h3 : 0 < ((k : ℝ) + 3 / 2) / ((l.points : ℝ) + 1) := by positivity
    rw [capLevel, mul_div_assoc]
    exact ⟨by linarith, by linarith⟩

lemma pointTop_lt_capLevel (hkj : k ≤ j) : l.pointTop j < l.capLevel k := by
  cases k with
  | zero =>
    have : 0 ≤ 1 / 2 * ((j : ℝ) + 1) / ((l.points : ℝ) + 1) := by positivity
    simp only [capLevel, pointTop]
    linarith
  | succ k =>
    have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
    simp only [capLevel, pointTop]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) (by positivity)) _

lemma capLevel_lt_pointTop (hjk : j < k) : l.capLevel k < l.pointTop j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hjk)
  have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 hjk
  simp only [capLevel, pointTop]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) (by positivity)) _

lemma lt_endHeight (hij : i < j) (m : Bool) : holeAbscissa i + 2 < l.endHeight j m := by
  have := holeAbscissa_add_three_le hij
  unfold endHeight
  split_ifs with h
  · rw [h] at this
    linarith [(l.upperBottom_mem m).1]
  · linarith [(loopTop_mem j m).1]

lemma two_lt_endHeight (j : ℕ) (m : Bool) : 2 < l.endHeight j m := by
  unfold endHeight
  split_ifs
  · linarith [(l.upperBottom_mem m).1, three_le_holeAbscissa l.pair]
  · linarith [(loopTop_mem j m).1, three_le_holeAbscissa j]

lemma bottom_le_bottom (hij : i ≤ j) : bottom i ≤ bottom j := by
  rcases hij.lt_or_eq with h | rfl
  · have := holeAbscissa_add_three_le h
    simp only [bottom]
    linarith
  · rfl

end Layout

variable {C : Colouring l κ} {B : Boxes C Coupon} (hP : (pieces C B).IsValid)

variable (C) in
lemma tips_spine (s : List (Fin l.genus)) (k : ℕ) :
    (sideStrands false s k).map (fun x => (branch C x).tip) =
      C.legPairs s ++ (List.ofFn C.point).take k := by
  simp [tips_sideStrands, Function.comp_def]

variable (C) in
lemma tips_mirror (s : List (Fin l.genus)) (k : ℕ) :
    (sideStrands true s k).reverse.map (fun x => (branch C x).tip) =
      Colouring.mirrorEnds (C.legPairs s ++ (List.ofFn C.point).take k) := by
  simp [List.map_reverse, tips_sideStrands, Colouring.mirrorEnds]

lemma point_loopTop {i : Fin l.genus} (hne : i.1 ≠ l.pair) (m : Bool) :
    (branch C (.leg i false m)).point (Layout.loopTop i m) =
      (branch C (.leg i true m)).point (Layout.loopTop i m) := by
  simp [branch, Layout.legAbscissa, hne, sideParam]

lemma point_pointTop (j : Fin l.points) :
    (branch C (.point j false)).point (l.pointTop j) =
      (branch C (.point j true)).point (l.pointTop j) := by
  simp [branch, Layout.pointSide, archSide, sideParam]

/-! ### Below the circles -/

/-- The slice of the maximum of a point. -/
lemma isSlice_pointCap {k : ℕ} (hk : k < l.points) :
    IsSlice (RibbonPicture.ofGraph hP.toGraph)
      ⟨C.pointRow k, .cap (C.point ⟨k, hk⟩), Colouring.mirrorEnds (C.pointRow k)⟩
      (l.capLevel (k + 1)) (l.capLevel k) := by
  set H := holes l 0 (l.pair + 1)
  have hrow := pairwise_rowStrands (C := C) (pairwise_holes (l := l) (a := 0) (b := l.pair + 1))
    (k + 1)
  obtain ⟨ha, -⟩ := l.capLevel_mem (show k + 1 ≤ l.points from hk)
  obtain ⟨-, hb⟩ := l.capLevel_mem hk.le
  have hlt := l.capLevel_lt_pointTop (show k < k + 1 from Nat.lt_succ_self k)
  have hgt := l.pointTop_lt_capLevel (le_refl k)
  have hspan : ∀ m, ∀ y ∈ sideStrands m H k,
      (branch C y).lo ≤ l.capLevel (k + 1) ∧ l.capLevel k < (branch C y).hi := by
    intro m y hy
    rcases mem_sideStrands.1 hy with ⟨i, hi, u, rfl⟩ | ⟨j, hj, rfl⟩
    · have h := mem_holes.1 hi
      constructor
      · simp only [branch, Layout.startHeight, if_pos (show i.1 ≤ l.pair by omega)]
        linarith [(Layout.lowerTop_mem m).2]
      · simp only [branch]
        linarith [l.two_lt_endHeight i m]
    · constructor
      · simp only [branch]
        linarith [(Layout.lowerTop_mem m).2]
      · exact l.capLevel_lt_pointTop hj
  refine isSlice_rowCap hP (i := .point ⟨k, hk⟩ false) (j := .point ⟨k, hk⟩ true)
    (L := sideStrands false H k) (R := (sideStrands true H k).reverse)
    (tips_spine C H k) (tips_mirror C H k)
    (by simpa [rowStrands, sideStrands_succ _ _ hk, H] using hrow) ?_ ?_ ?_
    ⟨rfl, by simp only [branch]; linarith [(Layout.lowerTop_mem false).2]⟩
    ⟨rfl, by simp only [branch]; linarith [(Layout.lowerTop_mem true).2]⟩ ⟨hlt, hgt⟩ rfl
    (point_pointTop _)
  · simp only [List.mem_append, List.mem_reverse]
    rintro y (hy | hy) <;> exact hspan _ y hy
  · intro y h hh hy
    rcases branch_of_mem_low C (hh.2.trans hb) hy with ⟨i, u, m, rfl, hi⟩ | ⟨j, m, rfl, hj⟩
    · have : i ∈ H := mem_holes.2 ⟨Nat.zero_le _, by omega⟩
      cases m
      · exact .inl (mem_sideStrands.2 (.inl ⟨i, this, u, rfl⟩))
      · exact .inr (.inr (List.mem_reverse.2 (mem_sideStrands.2 (.inl ⟨i, this, u, rfl⟩))))
    · rcases lt_trichotomy j.1 k with e | e | e
      · cases m
        · exact .inl (mem_sideStrands.2 (.inr ⟨j, e, rfl⟩))
        · exact .inr (.inr (List.mem_reverse.2 (mem_sideStrands.2 (.inr ⟨j, e, rfl⟩))))
      · obtain rfl : j = ⟨k, hk⟩ := Fin.ext e
        cases m <;> simp
      · linarith [hh.1, l.pointTop_lt_capLevel (show k + 1 ≤ j.1 from e)]
  · intro d hd p hp
    have h3 := Layout.three_le_holeAbscissa l.pair
    rcases coupon_height hP hd p with h | h
    · linarith [hp.1, h.2]
    · linarith [hp.2, h.1, (l.upperBottom_mem false).1]

include hP in
/-- The maxima of the points, below what follows them. -/
theorem isWordPicture_pointCaps {w : List (Slice κ Coupon)} {top : ℝ} (htop : l.capLevel 0 < top)
    (hw : IsWordPicture (RibbonPicture.ofGraph hP.toGraph) w
      (Colouring.rowEnds (C.pointRow 0)) (l.capLevel 0) top) :
    ∀ k ≤ l.points, IsWordPicture (RibbonPicture.ofGraph hP.toGraph) (pointCaps C k ++ w)
      (Colouring.rowEnds (C.pointRow k)) (l.capLevel k) top
  | 0, _ => hw
  | k + 1, hk => by
    have hk' : k < l.points := hk
    rw [pointCaps, dif_pos hk', List.singleton_append, List.cons_append]
    refine ⟨l.capLevel k, ⟨(l.capLevel_lt_pointTop (Nat.lt_succ_self k)).trans
        (l.pointTop_lt_capLevel le_rfl), ?_⟩, isSlice_pointCap hP hk', ?_⟩
    · refine lt_of_le_of_lt ?_ htop
      exact (l.capLevel_mem hk'.le).2
    · simpa [Slice.tgt, SlicedTangle.Generator.tgt, Colouring.rowEnds] using
        isWordPicture_pointCaps htop hw k hk'.le

/-- The slice of the lower coupon. -/
lemma isSlice_lower :
    IsSlice (RibbonPicture.ofGraph hP.toGraph) ⟨[], .coupon B.lower, []⟩ (-2) (-(7 / 8)) := by
  set H := holes l 0 (l.pair + 1)
  have hT : ∀ y ∈ sideStrands false H l.points,
      (branch C y).lo = -1 + 1 / 10 ∧ -(7 / 8) < (branch C y).hi := by
    intro y hy
    rcases mem_sideStrands.1 hy with ⟨i, hi, u, rfl⟩ | ⟨j, -, rfl⟩
    · have h := mem_holes.1 hi
      constructor
      · simp only [branch, Layout.startHeight, if_pos (show i.1 ≤ l.pair by omega)]
        norm_num [Layout.lowerTop]
      · simp only [branch]
        linarith [l.two_lt_endHeight i false]
    · constructor
      · norm_num [branch, Layout.lowerTop]
      · simp only [branch]
        linarith [(Layout.pointTop_mem (l := l) j.2).1]
  refine isSlice_box hP 0 (o := !₂[-2, -1, 0]) (w := 5 / 2) (h := 1 / 10) rfl (box := B.lower) rfl
    (L := []) (R := []) (S := []) (T := sideStrands false H l.points) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl ?_ (by simp) (by simp)
    (fun y hy => by simpa using hT y hy) (by simp) (by simp) (by simp) (by simp)
    ((List.pairwise_append.1 (pairwise_rowStrands (C := C) pairwise_holes l.points)).1)
    ?_ ?_ (by simp) (by simp)
  · rw [tips_spine, C.lowerEnds_eq]
    rfl
  · intro y v hv hy
    refine .inr (.inl ?_)
    rw [List.nil_append]
    rcases branch_of_mem_low C (hv.2.trans (by norm_num)) hy with
      ⟨i, u, m, rfl, hi⟩ | ⟨j, m, rfl, -⟩
    · have hlo : l.startHeight i m ≤ v := hy.1
      rw [Layout.startHeight, if_pos hi] at hlo
      cases m
      · exact mem_sideStrands.2 (.inl ⟨i, mem_holes.2 ⟨Nat.zero_le _, by omega⟩, u, rfl⟩)
      · exfalso
        norm_num [Layout.lowerTop] at hlo
        linarith [hv.2]
    · have hlo : Layout.lowerTop m ≤ v := hy.1
      cases m
      · exact mem_sideStrands.2 (.inr ⟨j, j.2, rfl⟩)
      · exfalso
        norm_num [Layout.lowerTop] at hlo
        linarith [hv.2]
  · intro d hd p hp hv
    have := Layout.three_le_holeAbscissa l.pair
    have := (l.upperBottom_mem false).1
    have := (l.upperBottom_mem true).1
    rcases couponSquare_mem (l := l) d hp with ⟨rfl, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
    · exact hd rfl
    all_goals linarith [h.1, hv.2]

/-- The slice of the lower coupon of the mirror. -/
lemma isSlice_lowerMirror {a₀ : ℝ} (h₀ : -(3 / 4) < a₀) (h₁ : a₀ ≤ l.capLevel l.points) :
    IsSlice (RibbonPicture.ofGraph hP.toGraph) ⟨C.lowerEnds, .coupon B.lowerMirror, []⟩
      (-(7 / 8)) a₀ := by
  set H := holes l 0 (l.pair + 1)
  have h₂ := (l.capLevel_mem (le_refl l.points)).2
  have hhi : ∀ m, ∀ y ∈ sideStrands m H l.points,
      (branch C y).lo = Layout.lowerTop m ∧ a₀ < (branch C y).hi := by
    intro m y hy
    rcases mem_sideStrands.1 hy with ⟨i, hi, u, rfl⟩ | ⟨j, -, rfl⟩
    · have h := mem_holes.1 hi
      constructor
      · simp only [branch, Layout.startHeight, if_pos (show i.1 ≤ l.pair by omega)]
      · simp only [branch]
        linarith [l.two_lt_endHeight i m]
    · exact ⟨rfl, h₁.trans_lt (l.capLevel_lt_pointTop j.2)⟩
  obtain ⟨hL, hT, hLT⟩ :=
    List.pairwise_append.1 (pairwise_rowStrands (C := C) (pairwise_holes (a := 0)
      (b := l.pair + 1)) l.points)
  have := four_le_centre l
  refine isSlice_box hP 1 (o := !₂[2 * l.centre - 1 / 2, -(17 / 20), Layout.depth]) (w := 5 / 2)
    (h := 1 / 10) rfl (box := B.lowerMirror) rfl (L := sideStrands false H l.points) (R := [])
    (S := []) (T := (sideStrands true H l.points).reverse) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num; linarith) ?_ rfl rfl ?_ (fun y hy => ?_) (by simp)
    (fun y hy => ?_) (by simpa using hL) (fun y hy z hz => hLT y hy z (by simpa using hz))
    (by simp) (by simp) hT ?_ ?_ ?_ (by simp)
  · rw [tips_spine, C.lowerEnds_eq]
    rfl
  · rw [tips_mirror, C.lowerEnds_eq]
    rfl
  · rw [List.append_nil] at hy
    obtain ⟨h3, h4⟩ := hhi _ y hy
    exact ⟨by rw [h3]; norm_num [Layout.lowerTop], h4⟩
  · obtain ⟨h3, h4⟩ := hhi _ y (List.mem_reverse.1 hy)
    exact ⟨by rw [h3]; norm_num [Layout.lowerTop], h4⟩
  · intro y v hv hy
    rcases branch_of_mem_low C (hv.2.trans (h₁.trans h₂)) hy with
      ⟨i, u, m, rfl, hi⟩ | ⟨j, m, rfl, -⟩
    · have hx : Strand.leg i u m ∈ sideStrands m H l.points :=
        mem_sideStrands.2 (.inl ⟨i, mem_holes.2 ⟨Nat.zero_le _, by omega⟩, u, rfl⟩)
      cases m
      · exact .inl hx
      · exact .inr (.inl (by simpa using hx))
    · have hx : Strand.point j m ∈ sideStrands m H l.points :=
        mem_sideStrands.2 (.inr ⟨j, j.2, rfl⟩)
      cases m
      · exact .inl hx
      · exact .inr (.inl (by simpa using hx))
  · intro d hd p hp hv
    have := Layout.three_le_holeAbscissa l.pair
    have := (l.upperBottom_mem false).1
    have := (l.upperBottom_mem true).1
    rcases couponSquare_mem (l := l) d hp with ⟨rfl, h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
    · norm_num [Layout.lowerTop] at h
      linarith [h.2, hv.1]
    · exact hd rfl
    all_goals linarith [h.1, hv.2]
  · intro y hy v hv
    simp only [Matrix.cons_val] at hv
    obtain ⟨h3, h4⟩ := hhi _ y hy
    have := (fold_le_centre (C := C) hy (h := v) ⟨by rw [h3]; norm_num [Layout.lowerTop]; linarith
      [hv.1],
      by linarith [hv.2]⟩).1
    simp only [fold, cond_false] at this
    simp
    linarith

/-! ### The zone of a hole off the pair -/

variable {i : Fin l.genus}

lemma isCircleTop_hole (hne : i.1 ≠ l.pair) : IsCircleTop i (holeAbscissa i + 101 / 100) :=
  ⟨by linarith [Layout.sqrt_two_mem.2], by linarith, fun m => by
    simp only [Layout.endHeight, if_neg hne]
    linarith [(Layout.loopTop_mem i m).1]⟩

lemma isCircleTop_pair : IsCircleTop ⟨l.pair, l.pair_lt⟩ (holeAbscissa l.pair + 13 / 10) :=
  ⟨show holeAbscissa l.pair + _ + _ < _ by linarith [Layout.sqrt_two_mem.2], le_rfl, fun m => by
    simp only [Layout.endHeight, if_pos]
    linarith [(l.upperBottom_mem m).1]⟩

variable (C) in
/-- Above the circle of a hole off the pair are its loops and the legs of higher holes. -/
lemma branch_of_mem_loopZone (hne : i.1 ≠ l.pair) {x : Strand l} {h : ℝ}
    (hh : h ∈ Icc (holeAbscissa i + 101 / 100) (holeAbscissa i + 8 / 5))
    (hx : h ∈ Icc (branch C x).lo (branch C x).hi) :
    ∃ j s m, x = .leg j s m ∧
      (j = i ∧ h ≤ Layout.loopTop i m ∨ j ∈ holes l (i + 1) (l.zoneTop i)) := by
  rcases branch_of_mem_zone C (i := i.1) ⟨by linarith [hh.1], hh.2⟩ hx with
    ⟨j, s, m, rfl, hij, hside, -⟩ | ⟨b, j, rfl, hj⟩
  · refine ⟨j, s, m, rfl, ?_⟩
    rcases hij.lt_or_eq with h' | h'
    · refine .inr (mem_holes.2 ⟨h', ?_⟩)
      unfold Layout.zoneTop
      split_ifs with h''
      · rcases hside h'' with e | ⟨e, -⟩
        · omega
        · exact absurd e hne
      · exact j.2
    · obtain rfl : j = i := Fin.ext h'.symm
      refine .inl ⟨rfl, ?_⟩
      simpa [branch, Layout.endHeight, hne] using hx.2
  · obtain rfl : j = i := Fin.ext hj
    have := hx.2
    simp only [branch] at this
    linarith [Layout.sqrt_two_mem.2, hh.1]

lemma higher_span (hne : i.1 ≠ l.pair) {m : Bool} {y : Strand l}
    (hy : y ∈ sideStrands m (holes l (i + 1) (l.zoneTop i)) 0) :
    (branch C y).lo ≤ bottom i ∧ holeAbscissa i + 8 / 5 < (branch C y).hi := by
  rcases mem_sideStrands.1 hy with ⟨j, hj, u, rfl⟩ | ⟨j, hj, -⟩
  · obtain ⟨h1, h2⟩ := mem_holes.1 hj
    refine ⟨(zone_span C (isCircleTop_hole hne) (Finset.mem_Ico.2 ⟨by omega, h2⟩) u m).1, ?_⟩
    simp only [branch]
    linarith [l.lt_endHeight (show i.1 < j.1 by omega) m]
  · exact absurd hj (Nat.not_lt_zero _)

lemma loop_span (hne : i.1 ≠ l.pair) (s m : Bool) :
    (branch C (.leg i s m)).lo ≤ bottom i ∧ (branch C (.leg i s m)).hi = Layout.loopTop i m :=
  ⟨(zone_span C (isCircleTop_hole hne) (Finset.mem_Ico.2 ⟨le_rfl, (lt_zoneTop i).1⟩) s m).1, by
    simp [branch, Layout.endHeight, hne]⟩

include hP in
/-- The circle and the maxima of a hole off the pair, below what follows them. -/
theorem isWordPicture_handleWord (hne : i.1 ≠ l.pair) {w : List (Slice κ Coupon)}
    {s : List (TangleEnd κ)} {top : ℝ} (htop : bottom (i + 1) < top)
    (hw : IsWordPicture (RibbonPicture.ofGraph hP.toGraph) w
      (Colouring.rowEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)))) (bottom (i + 1)) top) :
    IsWordPicture (RibbonPicture.ofGraph hP.toGraph)
      (handleWord C i (C.legPairs (holes l (i + 1) (l.zoneTop i))) ++ w) s (bottom i) top := by
  set P := sideStrands false (holes l (i + 1) (l.zoneTop i)) 0
  set Q := (sideStrands true (holes l (i + 1) (l.zoneTop i)) 0).reverse
  have hrow : (P ++ [Strand.leg i false false, .leg i true false] ++
      ([Strand.leg i true true, .leg i false true] ++ Q)).Pairwise (Before C) := by
    simpa [rowStrands, sideStrands_zone, P, Q] using pairwise_rowStrands (C := C)
      (pairwise_holes (l := l) (a := i.1) (b := l.zoneTop i)) 0
  have hQ : ∀ {a b : ℝ}, holeAbscissa i + 101 / 100 ≤ a → b ≤ holeAbscissa i + 8 / 5 →
      ∀ c ∈ (RibbonPicture.ofGraph hP.toGraph).coupons, ∀ p, c.1 p 1 ∉ Icc a b := by
    intro a b ha hb d hd p hp
    have := Layout.three_le_holeAbscissa i
    rcases coupon_height hP hd p with h | h
    · linarith [hp.1, h.2]
    · rcases lt_or_gt_of_ne hne with e | e <;> have := Layout.holeAbscissa_add_three_le e
      · linarith [hp.2, h.1, (l.upperBottom_mem false).1]
      · linarith [hp.1, h.2, (l.upperTop_mem true).2]
  have hb' : bottom i ≤ holeAbscissa i + 101 / 100 := by simp only [bottom]; linarith
  rw [Layout.bottom_succ] at htop hw
  rw [handleWord, List.append_assoc]
  refine isWordPicture_circleWord hP (isCircleTop_hole hne) (by linarith)
    ⟨holeAbscissa i + 103 / 100, ⟨by linarith, by linarith⟩, ?_,
      holeAbscissa i + 8 / 5, ⟨by linarith, htop⟩, ?_, ?_⟩
  · refine isSlice_rowCap hP (L := P) (R := [.leg i true true, .leg i false true] ++ Q)
      (i := .leg i false false) (j := .leg i true false) ?_ ?_ hrow ?_ ?_
      (hQ le_rfl (by linarith)) ⟨rfl, (loop_span hne _ _).1.trans hb'⟩ ⟨?_,
        (loop_span hne _ _).1.trans hb'⟩ ?_
      ((loop_span hne _ _).2.trans (loop_span hne _ _).2.symm) ?_
    · simp [P, tips_spine]
    · rw [List.map_append, tips_mirror]
      simp [branch, Colouring.legEnd, hne, Colouring.mirrorEnds]
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse, P,
        Q]
      rintro y (hy | (rfl | rfl) | hy)
      · exact ⟨(higher_span hne hy).1.trans hb', by linarith [(higher_span (C := C) hne hy).2]⟩
      iterate 2
        refine ⟨(loop_span hne _ _).1.trans hb', ?_⟩
        rw [(loop_span hne _ _).2]
        norm_num [Layout.loopTop]
      · exact ⟨(higher_span hne hy).1.trans hb', by linarith [(higher_span (C := C) hne hy).2]⟩
    · intro y h hh hy
      obtain ⟨j, u, m, rfl, ⟨rfl, -⟩ | hj⟩ := branch_of_mem_loopZone C hne
        ⟨hh.1, hh.2.trans (by linarith)⟩ hy
      · cases u <;> cases m <;> simp
      · cases m <;>
          simp only [P, Q, List.mem_append, List.mem_reverse, mem_sideStrands] <;>
          [exact .inl (.inl ⟨j, hj, u, rfl⟩); exact .inr (.inr (.inr (.inl ⟨j, hj, u, rfl⟩)))]
    · simp [branch, Colouring.legEnd, hne]
    · rw [(loop_span hne _ _).2]
      constructor <;> norm_num [Layout.loopTop]
    · rw [(loop_span hne _ _).2]
      exact point_loopTop hne false
  · refine isSlice_rowCap hP (L := P) (R := Q) (i := .leg i true true) (j := .leg i false true)
      ?_ ?_ ?_ ?_ ?_ (hQ (by linarith) le_rfl) ⟨?_, (loop_span hne _ _).1.trans (by linarith)⟩
      ⟨?_, (loop_span hne _ _).1.trans (by linarith)⟩ ?_
      ((loop_span hne _ _).2.trans (loop_span hne _ _).2.symm) ?_
    · simp [P, tips_spine]
    · exact (tips_mirror C _ 0).trans (by simp)
    · rw [List.append_assoc]
      exact hrow.sublist ((List.sublist_append_left P _).append (List.Sublist.refl _))
    · simp only [List.mem_append, List.mem_reverse, P, Q]
      rintro y (hy | hy) <;>
        exact ⟨(higher_span hne hy).1.trans (by linarith), (higher_span hne hy).2⟩
    · intro y h hh hy
      obtain ⟨j, u, m, rfl, ⟨rfl, hle⟩ | hj⟩ := branch_of_mem_loopZone C hne
        ⟨by linarith [hh.1], hh.2⟩ hy
      · cases m
        · norm_num [Layout.loopTop] at hle
          linarith [hh.1]
        · cases u <;> simp
      · cases m <;>
          simp only [P, Q, List.mem_reverse, mem_sideStrands] <;>
          [exact .inl (.inl ⟨j, hj, u, rfl⟩); exact .inr (.inr (.inl ⟨j, hj, u, rfl⟩))]
    · simp [branch, Colouring.legEnd, hne]
    · simp [branch, Colouring.legEnd]
    · rw [(loop_span hne _ _).2]
      constructor <;> norm_num [Layout.loopTop]
    · rw [(loop_span hne _ _).2]
      exact (point_loopTop hne true).symm
  · simpa [Slice.tgt, SlicedTangle.Generator.tgt, Colouring.rowEnds] using hw

include hP in
/-- The handles of neighbouring holes, below what follows them. -/
theorem isWordPicture_handlesWord {a top : ℕ} {t : ℝ} : ∀ {b : ℕ}, a ≤ b → b ≤ l.genus →
    (∀ i, a ≤ i → i < b → i ≠ l.pair ∧ l.zoneTop i = top) → bottom b < t →
    ∀ {w : List (Slice κ Coupon)}, IsWordPicture (RibbonPicture.ofGraph hP.toGraph) w
      (Colouring.rowEnds (C.legPairs (holes l b top))) (bottom b) t →
    IsWordPicture (RibbonPicture.ofGraph hP.toGraph) (handlesWord C a top b ++ w)
      (Colouring.rowEnds (C.legPairs (holes l a top))) (bottom a) t
  | 0, hab, _, _, _, w, hw => by
    obtain rfl : a = 0 := by omega
    exact hw
  | b + 1, hab, hb, hne, ht, w, hw => by
    rcases hab.eq_or_lt with rfl | hab
    · rw [handlesWord, dif_neg (by omega)]
      exact hw
    · have hb' : b < l.genus := by omega
      obtain ⟨h1, rfl⟩ := hne b (by omega) (Nat.lt_succ_self b)
      rw [handlesWord, dif_pos ⟨by omega, hb'⟩, List.append_assoc]
      refine isWordPicture_handlesWord (by omega) (by omega)
        (fun i hi hi' => hne i hi (by omega))
        (lt_of_le_of_lt (Layout.bottom_le_bottom (Nat.le_succ b)) ht) ?_
      exact isWordPicture_handleWord hP (i := ⟨b, hb'⟩) h1 ht hw

end Canon.JohnsonModel

end
