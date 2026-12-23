import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepSlices

/-!
# The slice at a stationary height

A slab around one stationary height is a slice with a minimum or a maximum.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ a b : ℝ}

/-- A slab around one stationary height is a minimum or a maximum. -/
lemma isSlabSlice_extremum (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hleft : IsLeftFramed G)
    (hgen : IsGenericProjection G) (ha : -1 ≤ a) (hb : b ≤ 1) {m : ℝ} (hm : m ∈ Ioo a b)
    (hcrit : IsCriticalHeight G m) (hq : ∀ y ∈ Icc a b, y ≠ m → IsQuiet G y) :
    IsSlabSlice G a b := by
  classical
  have hfin := hgen.finite_critical
  have := Piece.finite hfin
  have := Fintype.ofFinite (Piece G)
  have hab : a < b := hm.1.trans hm.2
  have hmI : m ∈ Icc a b := Ioo_subset_Icc_self hm
  obtain ⟨x, hx, hxm⟩ := hcrit
  obtain ⟨p₀, q₀, hpq, hside, hpt, hflip, honly⟩ :=
    exists_extremum_pieces hG hflat hgen hx hxm
  have hqa := hq a (left_mem_Icc.2 hab.le) hm.1.ne
  have hqb := hq b (right_mem_Icc.2 hab.le) hm.2.ne'
  have hend : ∀ (r : Piece G) (y : ℝ), (y = r.lo ∨ y = r.hi) → y ∈ Icc a b →
      (y = 1 ∨ y = -1) ∨ (y = m ∧ (r = p₀ ∨ r = q₀)) := by
    intro r y hy hI
    by_cases hym : y = m
    · exact .inr ⟨hym, honly r (hym ▸ hy)⟩
    obtain ⟨h1, -, h3⟩ := hq y hI hym
    rcases r.end_height hG hflat hy with h | h | ⟨c, h⟩
    exacts [.inl (eq_or_eq_neg_of_abs_eq h), absurd h h1, absurd h (h3 c)]
  have hspan : ∀ r : Piece G, r ≠ p₀ → r ≠ q₀ → r.lo ≤ b → a ≤ r.hi →
      r.lo ≤ a ∧ b ≤ r.hi := by
    intro r hp hq h1 h2
    have hr := r.range_mem hG
    constructor
    · by_contra hlt
      push Not at hlt
      rcases hend r r.lo (.inl rfl) ⟨hlt.le, h1⟩ with (h | h) | ⟨-, h | h⟩
      exacts [by linarith [r.lo_lt_hi, hr.2], by linarith, hp h, hq h]
    · by_contra hlt
      push Not at hlt
      rcases hend r r.hi (.inr rfl) ⟨h2, hlt.le⟩ with (h | h) | ⟨-, h | h⟩
      exacts [by linarith, by linarith [r.lo_lt_hi, hr.1], hp h, hq h]
  obtain ⟨u, w, hJ, huw, hpI, hqI, hcase⟩ : ∃ u w : ℝ, Icc u w ⊆ Icc a b ∧ m ∈ Icc u w ∧
      (max a p₀.lo = u ∧ min b p₀.hi = w) ∧ (max a q₀.lo = u ∧ min b q₀.hi = w) ∧
      ((u = m ∧ w = b ∧ ∀ r, r = p₀ ∨ r = q₀ → r.lo = m ∧ b ≤ r.hi) ∨
        (u = a ∧ w = m ∧ ∀ r, r = p₀ ∨ r = q₀ → r.lo ≤ a ∧ r.hi = m)) := by
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have htop : ∀ r : Piece G, r.lo = m → b ≤ r.hi := fun r hr => by
        by_contra hlt
        push Not at hlt
        have := r.lo_lt_hi
        rcases hend r r.hi (.inr rfl) ⟨by linarith [hm.1], hlt.le⟩ with (h | h) | ⟨h, -⟩ <;>
          linarith [hm.1, ha, hb]
      refine ⟨m, b, Icc_subset_Icc hm.1.le le_rfl, ⟨le_rfl, hm.2.le⟩, ?_, ?_,
        .inl ⟨rfl, rfl, fun r hr => ?_⟩⟩
      · rw [h1]; exact ⟨max_eq_right hm.1.le, min_eq_left (htop _ h1)⟩
      · rw [h2]; exact ⟨max_eq_right hm.1.le, min_eq_left (htop _ h2)⟩
      · rcases hr with rfl | rfl
        exacts [⟨h1, htop _ h1⟩, ⟨h2, htop _ h2⟩]
    · have hbot : ∀ r : Piece G, r.hi = m → r.lo ≤ a := fun r hr => by
        by_contra hlt
        push Not at hlt
        have := r.lo_lt_hi
        rcases hend r r.lo (.inl rfl) ⟨hlt.le, by linarith [hm.2]⟩ with (h | h) | ⟨h, -⟩ <;>
          linarith [hm.2, ha, hb]
      refine ⟨a, m, Icc_subset_Icc le_rfl hm.2.le, ⟨hm.1.le, le_rfl⟩, ?_, ?_,
        .inr ⟨rfl, rfl, fun r hr => ?_⟩⟩
      · rw [h1]; exact ⟨max_eq_left (hbot _ h1), min_eq_right hm.2.le⟩
      · rw [h2]; exact ⟨max_eq_left (hbot _ h2), min_eq_right hm.2.le⟩
      · rcases hr with rfl | rfl
        exacts [⟨hbot _ h1, h1⟩, ⟨hbot _ h2, h2⟩]
  have hne : ∀ p q : Piece G, p ≠ q → ∀ y ∈ Icc a b, y ≠ m → y ∈ Icc p.lo p.hi →
      y ∈ Icc q.lo q.hi → p.point y 0 ≠ q.point y 0 := fun p q h y hy hym h1 h2 =>
    p.proj_ne h h1 h2 (hq y hy hym).1 (hq y hy hym).2.1
  have hJp : Icc u w ⊆ Icc p₀.lo p₀.hi :=
    Icc_subset_Icc (hpI.1 ▸ le_max_right _ _) (hpI.2 ▸ min_le_right _ _)
  have hJq : Icc u w ⊆ Icc q₀.lo q₀.hi :=
    Icc_subset_Icc (hqI.1 ▸ le_max_right _ _) (hqI.2 ▸ min_le_right _ _)
  obtain ⟨f, hf, hfm⟩ : ∃ f ∈ Icc u w, f ≠ m := by
    rcases hcase with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨w, ⟨huw.1.trans huw.2, le_rfl⟩, h2 ▸ hm.2.ne'⟩
    · exact ⟨u, ⟨le_rfl, huw.1.trans huw.2⟩, h1 ▸ hm.1.ne⟩
  obtain ⟨X, Y, hXY, hXY', hYX, hXm, hlt⟩ : ∃ X Y : Piece G, X ≠ Y ∧
      ((X = p₀ ∧ Y = q₀) ∨ (X = q₀ ∧ Y = p₀)) ∧ Y.ending = X.ending.flip ∧
      X.point m = Y.point m ∧ X.point f 0 < Y.point f 0 := by
    rcases lt_or_gt_of_ne (hne p₀ q₀ hpq f (hJ hf) hfm (hJp hf) (hJq hf)) with h | h
    · exact ⟨p₀, q₀, hpq, .inl ⟨rfl, rfl⟩, hflip, hpt, h⟩
    · exact ⟨q₀, p₀, hpq.symm, .inr ⟨rfl, rfl⟩, by
        rw [hflip]; exact Prod.ext rfl (Bool.not_not _).symm, hpt.symm, h⟩
  have hXI : max a X.lo = u ∧ min b X.hi = w := by
    rcases hXY' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hpI, hqI]
  have hYI : max a Y.lo = u ∧ min b Y.hi = w := by
    rcases hXY' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hqI, hpI]
  have hJX : Icc u w ⊆ Icc X.lo X.hi :=
    Icc_subset_Icc (hXI.1 ▸ le_max_right _ _) (hXI.2 ▸ min_le_right _ _)
  have hJY : Icc u w ⊆ Icc Y.lo Y.hi :=
    Icc_subset_Icc (hYI.1 ▸ le_max_right _ _) (hYI.2 ▸ min_le_right _ _)
  have hlts : ∀ y ∈ Icc u w, y ≠ m → X.point y 0 < Y.point y 0 := by
    intro y hy hym
    have hside' : Icc (min y f) (max y f) ⊆ Icc u w :=
      Icc_subset_Icc (le_min hy.1 hf.1) (max_le hy.2 hf.2)
    refine X.lt_of_ne Y (hside'.trans hJX) (hside'.trans hJY) (fun z hz => ?_)
      ⟨min_le_right _ _, le_max_right _ _⟩ hlt ⟨min_le_left _ _, le_max_left _ _⟩
    refine hne X Y hXY z (hJ (hside' hz)) ?_ (hJX (hside' hz)) (hJY (hside' hz))
    rintro rfl
    rcases hcase with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · have h3 := lt_min ((h1 ▸ hy.1).lt_of_ne hym.symm) ((h1 ▸ hf.1).lt_of_ne hfm.symm)
      linarith [hz.1]
    · have h3 := max_lt ((h2 ▸ hy.2).lt_of_ne hym) ((h2 ▸ hf.2).lt_of_ne hfm)
      linarith [hz.2]
  set S : Finset (Piece G) :=
    Finset.univ.filter fun r => r.lo ≤ a ∧ b ≤ r.hi ∧ r ≠ p₀ ∧ r ≠ q₀
  have hS : ∀ r, r ∈ S ↔ r.lo ≤ a ∧ b ≤ r.hi ∧ r ≠ p₀ ∧ r ≠ q₀ := fun r => by simp [S]
  have hM : ∀ Z ∈ ({X, Y} : Set (Piece G)), Z = p₀ ∨ Z = q₀ := by
    intro Z hZ
    rcases hXY' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hZ ⊢ <;> tauto
  have hall : ∀ r : Piece G, r.lo ≤ b → a ≤ r.hi → r ∈ S ∨ r ∈ ({X, Y} : Set (Piece G)) := by
    intro r h1 h2
    by_cases h : r = p₀ ∨ r = q₀
    · refine .inr ?_
      rcases hXY' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with rfl | rfl <;> simp
    · push Not at h
      obtain ⟨r1, r2⟩ := hspan r h.1 h.2 h1 h2
      exact .inl ((hS r).2 ⟨r1, r2, h.1, h.2⟩)
  have hJZ : ∀ Z ∈ ({X, Y} : Set (Piece G)), max a Z.lo = u ∧ min b Z.hi = w ∧
      Z.point m = X.point m := by
    intro Z hZ
    rcases hZ with rfl | hZ
    · exact ⟨hXI.1, hXI.2, rfl⟩
    · rw [mem_singleton_iff] at hZ
      subst hZ
      exact ⟨hYI.1, hYI.2, hXm.symm⟩
  have hkey : ∀ r ∈ S, ∀ Z ∈ ({X, Y} : Set (Piece G)), ∀ y ∈ Icc u w,
      r.point y 0 ≠ Z.point y 0 := by
    intro r hr Z hZ y hy
    obtain ⟨r1, r2, rp, rq⟩ := (hS r).1 hr
    obtain ⟨z1, z2, z3⟩ := hJZ Z hZ
    have hry : y ∈ Icc r.lo r.hi := ⟨r1.trans (hJ hy).1, (hJ hy).2.trans r2⟩
    have hZy : y ∈ Icc Z.lo Z.hi :=
      ⟨(le_max_right a _).trans (z1 ▸ hy.1), (z2 ▸ hy.2).trans (min_le_right b _)⟩
    have hrZ : r ≠ Z := fun h => (hM Z hZ).elim (fun h' => rp (h.trans h'))
      fun h' => rq (h.trans h')
    rcases eq_or_ne y m with rfl | hym
    · intro e
      by_cases hpe : r.point y = Z.point y
      · exact (honly r ((r.point_eq_imp hrZ hry hZy hpe).2)).elim rp rq
      · obtain ⟨t, t', hd, ht, -, -, -⟩ := r.exists_double Z hry hZy hpe e
        refine hgen.critical_ne_double x _ _ hx hd ?_
        show _ = G.curve r.strand t 1
        rw [ht, r.point_one hry, hxm]
    · exact hne r Z hrZ y (hJ hy) hym hry hZy
  set x₀ : ℝ := X.point m 0
  set L := S.filter fun r => r.point m 0 < x₀
  set R := S.filter fun r => x₀ < r.point m 0
  have hmu : m ∈ Icc u w := huw
  have hLR : ∀ r, r ∈ S → r ∈ L ∨ r ∈ R := fun r hr => by
    rcases lt_or_gt_of_ne (hkey r hr X (by simp) m hmu) with h | h
    exacts [.inl (Finset.mem_filter.2 ⟨hr, h⟩), .inr (Finset.mem_filter.2 ⟨hr, h⟩)]
  have hinS : ∀ r, r ∈ L ∨ r ∈ R → r ∈ S := fun r hr =>
    hr.elim (fun h => (Finset.mem_filter.1 h).1) fun h => (Finset.mem_filter.1 h).1
  have hrI : ∀ r ∈ S, Icc a b ⊆ Icc r.lo r.hi := fun r hr =>
    Icc_subset_Icc ((hS r).1 hr).1 ((hS r).1 hr).2.1
  have hne2 : ∀ r r' : Piece G, r ∈ S → r' ∈ S → r ≠ r' → ∀ y ∈ Icc a b,
      r.point y 0 ≠ r'.point y 0 := by
    intro r r' hr hr' h y hy
    rcases eq_or_ne y m with rfl | hym
    · intro e
      by_cases hpe : r.point y = r'.point y
      · obtain ⟨-, -, rp, rq⟩ := (hS r).1 hr
        exact (honly r ((r.point_eq_imp h (hrI r hr hy) (hrI r' hr' hy) hpe).2)).elim rp rq
      · obtain ⟨t, t', hd, ht, -, -, -⟩ := r.exists_double r' (hrI r hr hy) (hrI r' hr' hy) hpe e
        refine hgen.critical_ne_double x _ _ hx hd ?_
        show _ = G.curve r.strand t 1
        rw [ht, r.point_one (hrI r hr hy), hxm]
    · exact hne r r' h y hy hym (hrI r hr hy) (hrI r' hr' hy)
  have hband : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p 1 ∉ Icc a b := fun c p hp hy => by
    have hc := coupon_height_mem hflat c hp
    by_cases h : G.coupon c p 1 = m
    · exact hgen.critical_notMem_band x c hx (by rw [hxm, ← h]; exact hc)
    · exact (hq _ hy h).2.2 c hc
  have hJZI : ∀ Z ∈ ({X, Y} : Set (Piece G)), Icc u w ⊆ Icc Z.lo Z.hi := fun Z hZ =>
    Icc_subset_Icc ((le_max_right a _).trans (hJZ Z hZ).1.le)
      ((hJZ Z hZ).2.1.ge.trans (min_le_right b _))
  have hzJ : ∀ z ∈ pieceSet ({X, Y} : Set (Piece G)) a b, ∃ Z ∈ ({X, Y} : Set (Piece G)),
      z 1 ∈ Icc u w ∧ Z.point (z 1) = z := by
    rintro z ⟨Z, hZ, hzy, e⟩
    rw [(hJZ Z hZ).1, (hJZ Z hZ).2.1] at hzy
    exact ⟨Z, hZ, hzy, e⟩
  have hsets : ∀ U, ((RibbonPicture.ofGraph G).ribbonSet ∩ U =
        pieceSet ({X, Y} : Set (Piece G)) a b) →
      IsStrands ((RibbonPicture.ofGraph G).restrict U) ![X.ending, X.ending.flip]
        (fun _ => u) (fun _ => w) ![X.point, Y.point] := by
    intro U hU
    refine ⟨Fin.forall_fin_two.2 ⟨X.continuousOn_point.mono hJX, Y.continuousOn_point.mono hJY⟩,
      Fin.forall_fin_two.2 ⟨fun y hy => X.point_one (hJX hy), fun y hy => Y.point_one (hJY hy)⟩,
      ?_, fun d hd => ⟨isFramedLeft_of_mem_ribbons G hleft hd.1, Fin.forall_fin_two.2
        ⟨fun y hy e => X.label_of_mem_Ioo hd.1 ⟨(hJX ⟨le_rfl, hmu.1.trans hmu.2⟩).1.trans_lt hy.1,
            hy.2.trans_le (hJX ⟨hmu.1.trans hmu.2, le_rfl⟩).2⟩ e,
          fun y hy e => hYX ▸ Y.label_of_mem_Ioo hd.1
            ⟨(hJY ⟨le_rfl, hmu.1.trans hmu.2⟩).1.trans_lt hy.1,
              hy.2.trans_le (hJY ⟨hmu.1.trans hmu.2, le_rfl⟩).2⟩ e⟩⟩⟩
    rw [restrict_ribbonSet, hU]
    ext z
    simp only [mem_iUnion, Fin.exists_fin_two, mem_image, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro hz
      obtain ⟨Z, hZ, hy, e⟩ := hzJ z hz
      rcases hZ with rfl | hZ
      · exact .inl ⟨z 1, hy, e⟩
      · rw [mem_singleton_iff] at hZ
        subst hZ
        exact .inr ⟨z 1, hy, e⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨X, by simp, by rw [X.point_one (hJX hy), hXI.1, hXI.2]; exact hy,
          by rw [X.point_one (hJX hy)]⟩
      · exact ⟨Y, by simp, by rw [Y.point_one (hJY hy), hYI.1, hYI.2]; exact hy,
          by rw [Y.point_one (hJY hy)]⟩
  have hnone : ∀ y, y ∉ Icc u w →
      HasEnds (RibbonPicture.ofGraph G) {z ∈ pieceSet ({X, Y} : Set (Piece G)) a b | z 1 = y}
        [] := by
    intro y hy
    have h0 : ∀ z, z ∈ pieceSet ({X, Y} : Set (Piece G)) a b → z 1 ≠ y := fun z hz e =>
      let ⟨_, _, hzy, _⟩ := hzJ z hz
      hy (e ▸ hzy)
    exact ⟨[], rfl, List.Pairwise.nil, fun z => ⟨fun h => absurd h.2 (h0 z h.1), by simp⟩,
      fun z h => absurd h.2 (h0 z h.1), by simp⟩
  have main : ∀ g : SlicedTangle.Generator κ Coupon,
      (∀ U : Set Space, (RibbonPicture.ofGraph G).ribbonSet ∩ U =
          pieceSet ({X, Y} : Set (Piece G)) a b →
        ((RibbonPicture.ofGraph G).restrict U).coupons = ∅ →
        IsElementary ((RibbonPicture.ofGraph G).restrict U) a b g) →
      HasEnds (RibbonPicture.ofGraph G) {z ∈ pieceSet ({X, Y} : Set (Piece G)) a b | z 1 = a}
        g.src →
      HasEnds (RibbonPicture.ofGraph G) {z ∈ pieceSet ({X, Y} : Set (Piece G)) a b | z 1 = b}
        g.tgt → IsSlabSlice G a b := by
    intro g hel hs ht
    refine exists_slice hG hleft hfin hab hqa.1 hqb.1 L R {X, Y} ∅ g
      (fun r hr => ⟨((hS r).1 (hinS r hr)).1, ((hS r).1 (hinS r hr)).2.1⟩)
      (fun r h1 h2 => (hall r h1 h2).elim (fun h => (hLR r h).imp_right .inl)
        fun h => .inr (.inr h))
      (fun r r' hr hr' => hne2 r r' (hinS r hr) (hinS r' hr')) ?_ (by simp)
      (fun c _ => hband c) ?_ ?_ (fun U hU hc => hel U hU (by simpa using hc)) hs ht
    · intro r hr r' hr' y hy
      obtain ⟨hrS, h1⟩ := Finset.mem_filter.1 hr
      obtain ⟨hrS', h2⟩ := Finset.mem_filter.1 hr'
      exact r.lt_of_ne r' (hrI r hrS) (hrI r' hrS')
        (hne2 r r' hrS hrS' (by rintro rfl; exact lt_asymm h1 h2)) hmI (h1.trans h2) hy
    · intro r hr z hz
      obtain ⟨hrS, h1⟩ := Finset.mem_filter.1 hr
      rcases hz with hz | hz
      · obtain ⟨Z, hZ, hzy, e⟩ := hzJ z hz
        have := r.lt_of_ne Z (hJ.trans (hrI r hrS)) (hJZI Z hZ) (hkey r hrS Z hZ) hmu
          (by rw [(hJZ Z hZ).2.2]; exact h1) hzy
        rwa [e] at this
      · simp at hz
    · intro r hr z hz
      obtain ⟨hrS, h1⟩ := Finset.mem_filter.1 hr
      rcases hz with hz | hz
      · obtain ⟨Z, hZ, hzy, e⟩ := hzJ z hz
        have := Z.lt_of_ne r (hJZI Z hZ) (hJ.trans (hrI r hrS))
          (fun v hv => (hkey r hrS Z hZ v hv).symm) hmu
          (by rw [(hJZ Z hZ).2.2]; exact h1) hzy
        rwa [e] at this
      · simp at hz
  rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · have hby : w ∈ Icc u w := ⟨hmu.2, le_rfl⟩
    refine main (.cup X.ending) (fun U hU hc => ⟨hc, ![X.point, Y.point], u, hm,
      hsets U hU, hXm, fun t ht => hlts t ⟨ht.1.le, ht.2⟩ ht.1.ne'⟩)
      (hnone a fun h => absurd h.1 (not_le.2 hm.1)) ?_
    show HasEnds _ _ [X.ending, X.ending.flip]
    rw [← hYX]
    exact hasEnds_pair X Y (right_mem_Icc.2 hab.le) (hJX hby) (hJY hby) hqb.1
      (hlts _ hby hm.2.ne')
  · have hay : u ∈ Icc u w := ⟨le_rfl, hmu.1⟩
    refine main (.cap X.ending) (fun U hU hc => ⟨hc, ![X.point, Y.point], w, hm,
      hsets U hU, hXm, fun t ht => hlts t ⟨ht.1, ht.2.le⟩ ht.2.ne⟩) ?_
      (hnone b fun h => absurd h.2 (not_le.2 hm.2))
    show HasEnds _ _ [X.ending, X.ending.flip]
    rw [← hYX]
    exact hasEnds_pair X Y (left_mem_Icc.2 hab.le) (hJX hay) (hJY hay) hqa.1
      (hlts _ hay hm.1.ne)

end Canon.Skein.RibbonTangle

end
