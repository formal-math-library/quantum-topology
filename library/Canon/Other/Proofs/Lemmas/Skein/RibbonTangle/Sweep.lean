import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepCoupon
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepExtremum

/-!
# Drawings of generic tangles

A tangle in the cube with flat coupons, framed to the left and with generic projection is the
drawing of a sliced diagram: levels between its extrema, double points and coupons cut it into
slices. The ends of such a diagram are those of the ribbons on the bottom and on the top face.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- The heights at which the events of the tangle begin. -/
def eventHeights (G : Tangle κ Coupon) : Set ℝ :=
  {y | IsCriticalHeight G y} ∪ {y | IsDoubleHeight G y} ∪ range fun c => G.coupon c (0, 0) 1

/-- Finitely many events happen. -/
lemma finite_eventHeights (hgen : IsGenericProjection G) : (eventHeights G).Finite := by
  have h1 : {y | IsCriticalHeight G y}.Finite :=
    (hgen.finite_critical.image fun a => G.curve a.1 a.2 1).subset
      fun _ ⟨a, ha, e⟩ => ⟨a, ha, e⟩
  have h2 : {y | IsDoubleHeight G y}.Finite :=
    (hgen.finite_double.image fun p => G.curve p.1.1 p.1.2 1).subset
      fun _ ⟨a, b, h, e⟩ => ⟨(a, b), h, e⟩
  exact (h1.union h2).union (finite_range _)

/-- The heights of the two horizontal faces are quiet. -/
lemma isQuiet_face (hG : IsBoxed G δ) {y : ℝ} (hy : |y| = 1) : IsQuiet G y := by
  have hend : ∀ a : G.Strand × ℝ, a.2 ∈ paramSet G a.1 → G.curve a.1 a.2 1 = y →
      G.curve a.1 a.2 2 = 0 ∧ speed G a.1 a.2 1 ≠ 0 := by
    rintro ⟨i | i, t⟩ ht he
    · have := (hG.loop_mem i t).2
      change |G.curve (Sum.inl i) t 1| < _ at this
      rw [he, hy] at this
      linarith [hG.pos]
    · refine (hG.collar i t ht ?_).imp_right And.left
      change _ ≤ |G.curve (Sum.inr i) t 1|
      rw [he, hy]
      linarith [hG.pos]
  refine ⟨fun ⟨a, ha, e⟩ => (hend a ha.1 e).2 ha.2, ?_, fun c hc => ?_⟩
  · rintro ⟨a, b, ⟨ha, hb, hne, h0, h1⟩, e⟩
    obtain ⟨he, ht⟩ := curve_injOn G ha hb (by
      ext j
      fin_cases j
      exacts [h0, h1, (hend a ha e).1.trans (hend b hb (h1.symm.trans e)).1.symm])
    exact hne (Prod.ext he ht)
  · have h0 := (abs_lt.1 (hG.coupon_mem c (0, 0) ⟨le_rfl, zero_le_one⟩).2).1
    have h1 := (abs_lt.1 (hG.coupon_mem c (0, 1)
      ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩).2).2
    linarith [hG.pos, abs_lt.2 (show -1 < y ∧ y < 1 from
      ⟨by linarith [hc.1, hG.pos], by linarith [hc.2, hG.pos]⟩)]

/-- The events lie below the top face. -/
lemma eventHeights_lt_one (hG : IsBoxed G δ) {y : ℝ} (hy : y ∈ eventHeights G) : y < 1 := by
  obtain ⟨hc, hd, -⟩ := isQuiet_face hG (y := 1) abs_one
  rcases hy with (h | h) | ⟨c, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := id h
    exact (hG.curve_mem a.1 (paramSet_subset G _ ha.1)).2.2.1.lt_of_ne fun e => hc (e ▸ h)
  · obtain ⟨a, b, hab, rfl⟩ := id h
    exact (hG.curve_mem a.1 (paramSet_subset G _ hab.1)).2.2.1.lt_of_ne fun e => hd (e ▸ h)
  · exact (abs_lt.1 ((hG.coupon_mem c (0, 0) ⟨le_rfl, zero_le_one⟩).1 1)).2

/-- A height above a quiet height is quiet if no event begins in between and it is in no band
that began there. -/
lemma isQuiet_of_gt {a y : ℝ} (ha : IsQuiet G a) (hay : a ≤ y)
    (hy : y ∈ eventHeights G → y = a)
    (hb : ∀ c, G.coupon c (0, 0) 1 ∈ Ioc a y → y ∉ couponBand G c) : IsQuiet G y := by
  rcases hay.eq_or_lt with rfl | hlt
  · exact ha
  refine ⟨fun h => hlt.ne' (hy (.inl (.inl h))), fun h => hlt.ne' (hy (.inl (.inr h))),
    fun c hc => hb c ⟨lt_of_not_ge fun h => ha.2.2 c ?_, hc.1⟩ hc⟩
  exact ⟨h, hlt.le.trans hc.2⟩

/-- A band lies below the top face. -/
lemma band_lt_one (hG : IsBoxed G δ) (c : Fin G.numCoupons) : G.coupon c (0, 1) 1 < 1 :=
  (abs_lt.1 ((hG.coupon_mem c (0, 1) ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩).1 1)).2

/-- The word of slices shows the tangle between two heights, in slabs that meet at quiet
heights. -/
def IsQuietWordPicture (G : Tangle κ Coupon) :
    List (SlicedTangle.Slice κ Coupon) → List (TangleEnd κ) → ℝ → ℝ → Prop
  | [], s, a, b => IsVertical ((RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc a b}) s a b
  | x :: w, _, a, b => ∃ c ∈ Ioo a b, IsQuiet G c ∧ IsSlice (RibbonPicture.ofGraph G) x a c ∧
      IsQuietWordPicture G w x.tgt c b

/-- Slabs that meet at quiet heights show the word. -/
lemma IsQuietWordPicture.isWordPicture : ∀ {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} {a b : ℝ}, IsQuietWordPicture G w s a b →
      IsWordPicture (RibbonPicture.ofGraph G) w s a b
  | [], _, _, _, h => h
  | _ :: _, _, _, _, ⟨c, hc, _, hx, hw⟩ => ⟨c, hc, hx, hw.isWordPicture⟩

/-- A slab of quiet heights shows vertical strands, with one list of ends on its two faces. -/
lemma exists_vertical_of_quiet (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hleft : IsLeftFramed G) (hfin : {a | IsCriticalPoint G a}.Finite) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hq : ∀ y ∈ Icc a b, IsQuiet G y) :
    ∃ s : List (TangleEnd κ),
      IsVertical ((RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc a b}) s a b ∧
        HasEnds (RibbonPicture.ofGraph G) (levelSet G a) s ∧
        HasEnds (RibbonPicture.ofGraph G) (levelSet G b) s := by
  classical
  have := Piece.finite hfin
  have := Fintype.ofFinite (Piece G)
  set S : Finset (Piece G) := Finset.univ.filter fun r => r.lo ≤ a ∧ b ≤ r.hi
  have hS : ∀ r, r ∈ S ↔ r.lo ≤ a ∧ b ≤ r.hi := fun r => by simp [S]
  have hI : ∀ r ∈ S, Icc a b ⊆ Icc r.lo r.hi := fun r hr =>
    Icc_subset_Icc ((hS r).1 hr).1 ((hS r).1 hr).2
  have hall : ∀ z ∈ (RibbonPicture.ofGraph G).ribbonSet, z 1 ∈ Icc a b →
      ∃ r ∈ S, r.point (z 1) = z := fun z hz hy => by
    obtain ⟨r, hr, e⟩ := exists_piece_of_mem hfin hz
    exact ⟨r, (hS r).2 (r.spans hG hflat ha hb (fun y hy => ⟨(hq y hy).1, (hq y hy).2.2⟩)
      (hr.1.trans hy.2) (hy.1.trans hr.2)), e⟩
  have hlevel : ∀ y ∈ Icc a b, levelSet G y = (fun r : Piece G => r.point y) '' ↑S := fun y hy =>
    Set.ext fun z => ⟨fun ⟨hz, e⟩ => by
      obtain ⟨r, hr, e'⟩ := hall z hz (e ▸ hy)
      exact ⟨r, hr, e ▸ e'⟩, by
      rintro ⟨r, hr, rfl⟩
      exact ⟨r.point_mem (hI r hr hy), r.point_one (hI r hr hy)⟩⟩
  obtain ⟨s, hv, hsrc, htgt⟩ := exists_vertical hleft hab S (fun r hr => (hS r).1 hr)
    (fun r hr r' hr' hne y hy =>
      r.proj_ne hne (hI r hr hy) (hI r' hr' hy) (hq y hy).1 (hq y hy).2.1)
    (hq a (left_mem_Icc.2 hab.le)).1 (hq b (right_mem_Icc.2 hab.le)).1
  refine ⟨s, hv _ (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 ?_),
    hlevel a (left_mem_Icc.2 hab.le) ▸ hsrc, hlevel b (right_mem_Icc.2 hab.le) ▸ htgt⟩
  · constructor
    · rintro ⟨hz, hy⟩
      obtain ⟨r, hr, e⟩ := hall z hz hy
      exact ⟨r, hr, ⟨max_le hy.1 (hI r hr hy).1, le_min hy.2 (hI r hr hy).2⟩, e⟩
    · rintro ⟨r, hr, hz, e⟩
      have hy : z 1 ∈ Icc a b := ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩
      exact ⟨e ▸ r.point_mem (hI r hr hy), hy⟩
  · rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    exact (hq _ hp).2.2 c (coupon_height_mem hflat c p.2)

/-- Above a quiet height a word of slices shows the tangle. -/
lemma exists_word (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hleft : IsLeftFramed G)
    (hgen : IsGenericProjection G) : ∀ n (a : ℝ), a ∈ Ico (-1 : ℝ) 1 → IsQuiet G a →
    (eventHeights G ∩ Ioi a).ncard ≤ n →
    ∃ (w : List (SlicedTangle.Slice κ Coupon)) (s u : List (TangleEnd κ)),
      SlicedTangle.IsPath s w u ∧ IsQuietWordPicture G w s a 1 ∧
        HasEnds (RibbonPicture.ofGraph G) (levelSet G a) s ∧
        HasEnds (RibbonPicture.ofGraph G) (levelSet G 1) u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha hqa hn
  have hfinE := (finite_eventHeights hgen).subset (inter_subset_left (t := Ioi a))
  rcases (eventHeights G ∩ Ioi a).eq_empty_or_nonempty with he | he
  · have hq : ∀ y ∈ Icc a 1, IsQuiet G y := fun y hy =>
      isQuiet_of_gt hqa hy.1
        (fun h => hy.1.eq_or_lt.elim Eq.symm fun hlt => absurd (he ▸ ⟨h, hlt⟩ : y ∈ (∅ : Set ℝ))
          (notMem_empty y))
        fun c hc => absurd (he ▸ ⟨.inr ⟨c, rfl⟩, hc.1⟩ : G.coupon c (0, 0) 1 ∈ (∅ : Set ℝ))
          (notMem_empty _)
    obtain ⟨s, hv, hsrc, htgt⟩ :=
      exists_vertical_of_quiet hG hflat hleft hgen.finite_critical ha.1 ha.2 le_rfl hq
    exact ⟨[], s, s, rfl, hv, hsrc, htgt⟩
  obtain ⟨m, ⟨hmE, hma⟩, hmin⟩ := Set.exists_min_image _ id hfinE he
  have hma' : a < m := hma
  have hbot : ∀ c, G.coupon c (0, 0) 1 > a → m ≤ G.coupon c (0, 0) 1 := fun c hc =>
    hmin _ ⟨.inr ⟨c, rfl⟩, hc⟩
  obtain ⟨t, ht1, hmt, htb, hslab⟩ : ∃ t, t < 1 ∧ m ≤ t ∧
      (∀ c, ∀ y, t < y → y ∈ couponBand G c → t < G.coupon c (0, 0) 1) ∧
      ∀ b, t < b → b ≤ 1 → (∀ y ∈ Ioc t b, IsQuiet G y) → IsSlabSlice G a b := by
    have hlow : ∀ y ∈ Ico a m, IsQuiet G y := fun y hy => isQuiet_of_gt hqa hy.1
      (fun h => hy.1.eq_or_lt.elim Eq.symm fun hlt =>
        absurd hy.2 (hmin y ⟨h, hlt⟩).not_gt)
      fun c hc => absurd ((hbot c hc.1).trans hc.2) hy.2.not_ge
    by_cases hc : ∃ c, m ∈ couponBand G c
    · obtain ⟨c, hc⟩ := hc
      have hm : G.coupon c (0, 0) 1 = m := le_antisymm hc.1
        (hbot c (lt_of_not_ge fun h => hqa.2.2 c ⟨h, hma'.le.trans hc.2⟩))
      refine ⟨G.coupon c (0, 1) 1, band_lt_one hG c, hc.2, fun c' y hy hy' => ?_,
        fun b hb hb1 hq => ?_⟩
      · by_contra hle
        push Not at hle
        rcases eq_or_ne c' c with rfl | hne
        · exact hy.not_ge hy'.2
        · have hac : a < G.coupon c' (0, 0) 1 := lt_of_not_ge fun h =>
            hqa.2.2 c' ⟨h, by linarith [hy'.2, hc.2]⟩
          refine disjoint_left.1 (hgen.band_disjoint hne) ⟨le_rfl, hy'.1.trans hy'.2⟩ ⟨?_, hle⟩
          rw [hm]
          exact hbot c' hac
      · refine isSlabSlice_coupon hG hflat hleft hgen ha.1 hb1 c
          (fun y hy => ⟨hma'.trans_le (hm ▸ hy.1), hy.2.trans_lt hb⟩) fun y hy hyb => ?_
        by_cases hlt : y < m
        · exact hlow y ⟨hy.1, hlt⟩
        · exact hq y ⟨lt_of_not_ge fun h => hyb ⟨hm.trans_le (not_lt.1 hlt), h⟩, hy.2⟩
    · push Not at hc
      refine ⟨m, eventHeights_lt_one hG hmE, le_rfl, fun c y hy hy' => ?_, fun b hb hb1 hq => ?_⟩
      · by_contra hle
        push Not at hle
        exact hc c ⟨hle, hy.le.trans hy'.2⟩
      · have hq' : ∀ y ∈ Icc a b, y ≠ m → IsQuiet G y := fun y hy hne => by
          rcases lt_or_gt_of_ne hne with h | h
          exacts [hlow y ⟨hy.1, h⟩, hq y ⟨h, hy.2⟩]
        rcases hmE with (h | h) | ⟨c, rfl⟩
        · exact isSlabSlice_extremum hG hflat hleft hgen ha.1 hb1 ⟨hma', hb⟩ h hq'
        · exact isSlabSlice_crossing hG hflat hleft hgen ha.1 hb1 ⟨hma', hb⟩ h hq'
        · obtain ⟨o, r, h, -, hh, hf⟩ := hflat c
          refine absurd ⟨le_rfl, ?_⟩ (hc c)
          have := coupon_height_mem hflat c
            (show (0, 1) ∈ Icc (0 : ℝ × ℝ) 1 from ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩)
          exact this.1
  obtain ⟨b, hb, hb1, hfree⟩ : ∃ b, t < b ∧ b < 1 ∧ ∀ y ∈ eventHeights G, t < y → b < y := by
    rcases (eventHeights G ∩ Ioi t).eq_empty_or_nonempty with he' | he'
    · obtain ⟨b, h1, h2⟩ := exists_between ht1
      exact ⟨b, h1, h2, fun y hy hty => absurd (he' ▸ ⟨hy, hty⟩ : y ∈ (∅ : Set ℝ))
        (notMem_empty y)⟩
    · obtain ⟨m', ⟨hmE', hm'⟩, hmin'⟩ := Set.exists_min_image _ id
        ((finite_eventHeights hgen).subset (inter_subset_left (t := Ioi t))) he'
      obtain ⟨b, h1, h2⟩ := exists_between (show t < m' from hm')
      exact ⟨b, h1, h2.trans (eventHeights_lt_one hG hmE'),
        fun y hy hty => h2.trans_le (hmin' y ⟨hy, hty⟩)⟩
  have hq : ∀ y ∈ Ioc t b, IsQuiet G y := fun y hy =>
    ⟨fun h => (hfree y (.inl (.inl h)) hy.1).not_ge hy.2,
      fun h => (hfree y (.inl (.inr h)) hy.1).not_ge hy.2,
      fun c hc => (hfree _ (.inr ⟨c, rfl⟩) (htb c y hy.1 hc)).not_ge (hc.1.trans hy.2)⟩
  obtain ⟨x, hx, hsrc, htgt⟩ := hslab b hb hb1.le hq
  have hlt : (eventHeights G ∩ Ioi b).ncard < n := by
    refine lt_of_lt_of_le (Set.ncard_lt_ncard ⟨?_, fun h => ?_⟩ hfinE) hn
    · exact fun y hy => ⟨hy.1, hma'.trans ((hmt.trans_lt hb).trans hy.2)⟩
    · exact lt_irrefl m ((hmt.trans_lt hb).trans (h ⟨hmE, hma⟩).2)
  obtain ⟨w, s, u, hw, hpic, hs, hu⟩ := ih _ hlt b ⟨by linarith [ha.1], hb1⟩
    (hq b ⟨hb, le_rfl⟩) le_rfl
  obtain rfl := hs.unique htgt
  exact ⟨x :: w, x.src, u, ⟨rfl, hw⟩, ⟨b, ⟨hma'.trans_le (hmt.trans hb.le), hb1⟩,
    hq b ⟨hb, le_rfl⟩, hx, hpic⟩, hsrc, hu⟩

/-- The points of a tangle in the cube are off its four sides. -/
lemma points_mem (hG : IsBoxed G δ) : ∀ z ∈ (RibbonPicture.ofGraph G).points,
    |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := by
  rintro z (hz | hz)
  · obtain ⟨e, t, ht, rfl⟩ := (mem_ribbonSet_iff G).1 hz
    obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem e (paramSet_subset G e ht)
    exact ⟨h0, abs_le.2 ⟨h1, h1'⟩, h2⟩
  · obtain ⟨_, ⟨c, rfl⟩, p, rfl⟩ := mem_iUnion₂.1 hz
    exact ⟨(hG.coupon_mem c p p.2).1 0, ((hG.coupon_mem c p p.2).1 1).le,
      (hG.coupon_mem c p p.2).1 2⟩

/-- A tangle in the cube with flat coupons, framed to the left and with generic projection is the
drawing of a diagram with the ends of its bottom and of its top face. -/
theorem exists_isDrawing (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hleft : IsLeftFramed G)
    (hgen : IsGenericProjection G) :
    ∃ (s t : List (TangleEnd κ)) (d : SlicedTangle κ Coupon s t),
      IsDrawing (RibbonPicture.ofGraph G) d ∧
        HasEnds (RibbonPicture.ofGraph G) (levelSet G (-1)) s ∧
        HasEnds (RibbonPicture.ofGraph G) (levelSet G 1) t := by
  obtain ⟨w, s, t, hw, hpic, hs, ht⟩ := exists_word hG hflat hleft hgen _ (-1) ⟨le_rfl, by norm_num⟩
    (isQuiet_face hG (by simp)) le_rfl
  exact ⟨s, t, ⟨w, hw⟩, ⟨points_mem hG, hpic.isWordPicture, RibbonPicture.isOfArcs_ofGraph G⟩,
    hs, ht⟩

end Canon.Skein.RibbonTangle

end
