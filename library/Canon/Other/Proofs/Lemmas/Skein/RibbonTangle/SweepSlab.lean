import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepEvents
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepLevels

/-!
# A slab of a tangle as one slice

In a slab in which some pieces form an elementary tangle and all others run through it on its
left or on its right, the picture of the tangle is a slice, and it has the ends of the slice on
the bottom and on the top of the slab.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The picture of a tangle on a horizontal line. -/
def levelSet (G : Tangle κ Coupon) (y : ℝ) : Set Space :=
  {w ∈ (RibbonPicture.ofGraph G).ribbonSet | w 1 = y}

/-- The part of a slab that pieces cover. -/
def pieceSet (S : Set (Piece G)) (a b : ℝ) : Set Space :=
  {z | ∃ r ∈ S, z 1 ∈ Icc (max a r.lo) (min b r.hi) ∧ r.point (z 1) = z}

/-- The projection to the plane of the drawing. -/
def planeProj (z : Space) : ℝ × ℝ := (z 0, z 1)

/-- A point of the ribbons is the point of a piece at its height. -/
lemma exists_piece_of_mem (hfin : {a | IsCriticalPoint G a}.Finite) {z : Space}
    (hz : z ∈ (RibbonPicture.ofGraph G).ribbonSet) :
    ∃ r : Piece G, z 1 ∈ Icc r.lo r.hi ∧ r.point (z 1) = z := by
  rw [Piece.ribbonSet_eq hfin] at hz
  obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 hz
  rw [r.point_one hy]
  exact ⟨r, hy, rfl⟩

/-- Where the height is not stationary the decorated points of a piece have its end. -/
lemma Piece.isEnd_of_not_critical (p : Piece G) {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d ∈ (RibbonPicture.ofGraph G).ribbons) {y : ℝ} (hy : y ∈ Icc p.lo p.hi)
    (hc : ¬IsCriticalHeight G y) (hz : d.framed.proj = p.point y) : IsEnd d p.ending := by
  refine p.label hd hy hz (p.sign_speed_of_ne_zero (p.param_mem hy) fun h => hc ?_)
  obtain ⟨t, ht, -, hcv, hsp, -⟩ :=
    exists_paramSet G p.strand (p.mem_domain (p.param_mem hy))
  refine ⟨(p.strand, t), ⟨ht, ?_⟩, ?_⟩
  · show speed G p.strand t 1 = 0
    rw [hsp]
    exact h
  · show G.curve p.strand t 1 = y
    rw [hcv]
    exact p.height_param hy

/-- The least continuous bound from the left of finitely many functions and a constant. -/
lemma exists_upper_bound {ι : Type*} (L : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ} (c₀ : ℝ)
    (hc : ∀ i ∈ L, ContinuousOn (f i) (Icc a b)) :
    ∃ l : ℝ → ℝ, ContinuousOn l (Icc a b) ∧ (∀ i ∈ L, ∀ y, f i y ≤ l y) ∧
      ∀ y v, c₀ < v → (∀ i ∈ L, f i y < v) → l y < v := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨fun _ => c₀, continuousOn_const, by simp, fun _ _ h _ => h⟩
  | insert i L hi ih =>
    obtain ⟨l, hl, h1, h2⟩ := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    refine ⟨fun y => max (f i y) (l y), continuous_max.comp_continuousOn
      ((hc i (Finset.mem_insert_self i L)).prodMk hl), fun j hj y => ?_, fun y v hv h => max_lt
        (h i (Finset.mem_insert_self i L))
        (h2 y v hv fun j hj => h j (Finset.mem_insert_of_mem hj))⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [le_max_left _ _, (h1 j hj y).trans (le_max_right _ _)]

/-- Pieces that run through a slab in one order, listed from left to right, are vertical strands
there. -/
lemma exists_vertical (hleft : IsLeftFramed G) {a b : ℝ} (hab : a < b) (S : Finset (Piece G))
    (hspan : ∀ r ∈ S, r.lo ≤ a ∧ b ≤ r.hi)
    (hne : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → ∀ y ∈ Icc a b, r.point y 0 ≠ r'.point y 0)
    (hca : ¬IsCriticalHeight G a) (hcb : ¬IsCriticalHeight G b) :
    ∃ s : List (TangleEnd κ),
      (∀ U : Set Space, (RibbonPicture.ofGraph G).ribbonSet ∩ U =
          pieceSet (↑S : Set (Piece G)) a b →
        ((RibbonPicture.ofGraph G).restrict U).coupons = ∅ →
        IsVertical ((RibbonPicture.ofGraph G).restrict U) s a b) ∧
      HasEnds (RibbonPicture.ofGraph G) ((fun r : Piece G => r.point a) '' ↑S) s ∧
      HasEnds (RibbonPicture.ofGraph G) ((fun r : Piece G => r.point b) '' ↑S) s := by
  have hI : ∀ r ∈ S, Icc a b ⊆ Icc r.lo r.hi := fun r hr =>
    Icc_subset_Icc (hspan r hr).1 (hspan r hr).2
  have hsa := left_mem_Icc.2 hab.le
  obtain ⟨l, hl, hmem⟩ := exists_increasing S (fun r : Piece G => r.point a 0) fun r hr r' hr' e =>
    by_contra fun h => hne r hr r' hr' h a hsa e
  have hord : l.Pairwise fun r r' => ∀ y ∈ Icc a b, r.point y 0 < r'.point y 0 :=
    hl.imp_of_mem fun {r r'} hr hr' h y hy => by
      have hr := (hmem r).1 hr
      have hr' := (hmem r').1 hr'
      have hne' : r ≠ r' := fun e => lt_irrefl _ (e ▸ h)
      have hc : ∀ q ∈ S, ContinuousOn (fun y => q.point y 0) (Icc a b) := fun q hq =>
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          (q.continuousOn_point.mono (hI q hq))
      exact lt_of_forall_ne (hc r hr) (hc r' hr') (hne r hr r' hr' hne') hsa h hy
  have hS : ∀ y ∈ Icc a b, ¬IsCriticalHeight G y →
      HasEnds (RibbonPicture.ofGraph G) ((fun r : Piece G => r.point y) '' ↑S)
        (l.map fun r => r.ending) := fun y hy hcy => by
    rw [show (l.map fun r => r.ending) = (l.map fun r => (r.ending, r.point)).map Prod.fst by
      simp [Function.comp_def]]
    refine hasEnds_of_list (y := y) _ (fun w => ?_) ?_ (fun f hf d hd hz => ?_) ?_
    · simp [hmem]
    · rintro _ ⟨r, hr, rfl⟩
      exact r.point_mem (hI r hr hy)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
      exact r.isEnd_of_not_critical hd (hI r ((hmem r).1 hr) hy) hcy hz
    · exact List.pairwise_map.2 (hord.imp fun h => h y hy)
  refine ⟨l.map fun r => r.ending, fun U hU hc => ?_, hS a hsa hca,
    hS b (right_mem_Icc.2 hab.le) hcb⟩
  rw [show (l.map fun r => r.ending) = (l.map fun r => (r.ending, r.point)).map Prod.fst by
    simp [Function.comp_def]]
  refine isVertical_of_list _ hc (fun f hf => ?_) (fun f hf y hy => ?_) ?_ (fun d hd => ?_)
    (fun f hf d hd y hy hz => ?_) (List.pairwise_map.2 hord)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    exact r.continuousOn_point.mono (hI r ((hmem r).1 hr))
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    exact r.point_one (hI r ((hmem r).1 hr) hy)
  · rw [restrict_ribbonSet, hU]
    ext z
    simp only [mem_iUnion, exists_prop, List.mem_map, exists_exists_and_eq_and, hmem, mem_image]
    constructor
    · rintro ⟨r, hr, hz, e⟩
      exact ⟨r, hr, z 1, ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩, e⟩
    · rintro ⟨r, hr, y, hy, rfl⟩
      refine ⟨r, hr, ?_, by rw [r.point_one (hI r hr hy)]⟩
      rw [r.point_one (hI r hr hy)]
      exact ⟨max_le hy.1 (hI r hr hy).1, le_min hy.2 (hI r hr hy).2⟩
  · exact isFramedLeft_of_mem_ribbons G hleft hd.1
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    exact r.label_of_mem_Ioo hd.1
      ⟨(hspan r ((hmem r).1 hr)).1.trans_lt hy.1, hy.2.trans_le (hspan r ((hmem r).1 hr)).2⟩ hz

/-- A slab with an elementary tangle between pieces that run through is a slice. -/
lemma exists_slice {δ : ℝ} (hG : IsBoxed G δ) (hleft : IsLeftFramed G)
    (hfin : {a | IsCriticalPoint G a}.Finite) {a b : ℝ} (hab : a < b)
    (hca : ¬IsCriticalHeight G a) (hcb : ¬IsCriticalHeight G b)
    (L R : Finset (Piece G)) (M : Set (Piece G)) (C : Set (Fin G.numCoupons))
    (g : SlicedTangle.Generator κ Coupon)
    (hspan : ∀ r, r ∈ L ∨ r ∈ R → r.lo ≤ a ∧ b ≤ r.hi)
    (hall : ∀ r : Piece G, r.lo ≤ b → a ≤ r.hi → r ∈ L ∨ r ∈ R ∨ r ∈ M)
    (hne : ∀ r r' : Piece G, r ∈ L ∨ r ∈ R → r' ∈ L ∨ r' ∈ R → r ≠ r' →
      ∀ y ∈ Icc a b, r.point y 0 ≠ r'.point y 0)
    (hLR : ∀ r ∈ L, ∀ r' ∈ R, ∀ y ∈ Icc a b, r.point y 0 < r'.point y 0)
    (hC : ∀ c ∈ C, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p 1 ∈ Icc a b)
    (hC' : ∀ c ∉ C, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p 1 ∉ Icc a b)
    (hKL : ∀ r ∈ L, ∀ z ∈ pieceSet M a b ∪ ⋃ c ∈ C, G.coupon c '' Icc (0 : ℝ × ℝ) 1,
      r.point (z 1) 0 < z 0)
    (hKR : ∀ r ∈ R, ∀ z ∈ pieceSet M a b ∪ ⋃ c ∈ C, G.coupon c '' Icc (0 : ℝ × ℝ) 1,
      z 0 < r.point (z 1) 0)
    (helem : ∀ U : Set Space, (RibbonPicture.ofGraph G).ribbonSet ∩ U = pieceSet M a b →
      ((RibbonPicture.ofGraph G).restrict U).coupons =
        (fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => G.coupon c p), G.label c)) '' C →
      IsElementary ((RibbonPicture.ofGraph G).restrict U) a b g)
    (hsrc : HasEnds (RibbonPicture.ofGraph G) {z ∈ pieceSet M a b | z 1 = a} g.src)
    (htgt : HasEnds (RibbonPicture.ofGraph G) {z ∈ pieceSet M a b | z 1 = b} g.tgt) :
    ∃ x : SlicedTangle.Slice κ Coupon, IsSlice (RibbonPicture.ofGraph G) x a b ∧
      HasEnds (RibbonPicture.ofGraph G) (levelSet G a) x.src ∧
      HasEnds (RibbonPicture.ofGraph G) (levelSet G b) x.tgt := by
  classical
  set P := RibbonPicture.ofGraph G
  obtain ⟨sL, hvL, haL, hbL⟩ := exists_vertical hleft hab L (fun r hr => hspan r (.inl hr))
    (fun r hr r' hr' h => hne r r' (.inl hr) (.inl hr') h) hca hcb
  obtain ⟨sR, hvR, haR, hbR⟩ := exists_vertical hleft hab R (fun r hr => hspan r (.inr hr))
    (fun r hr r' hr' h => hne r r' (.inr hr) (.inr hr') h) hca hcb
  have hI : ∀ r, r ∈ L ∨ r ∈ R → Icc a b ⊆ Icc r.lo r.hi := fun r hr =>
    Icc_subset_Icc (hspan r hr).1 (hspan r hr).2
  have hc0 : ∀ r, r ∈ L ∨ r ∈ R → ContinuousOn (fun y => r.point y 0) (Icc a b) := fun r hr =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      (r.continuousOn_point.mono (hI r hr))
  have hx : ∀ r, r ∈ L ∨ r ∈ R → ∀ y ∈ Icc a b, |r.point y 0| < 1 := fun r hr y hy =>
    (hG.curve_mem r.strand (r.mem_domain (r.param_mem (hI r hr hy)))).1
  obtain ⟨l, hlc, hlge, hllt⟩ := exists_upper_bound L (fun r y => r.point y 0) (-1)
    fun r hr => hc0 r (.inl hr)
  obtain ⟨u, huc, huge, hult⟩ := exists_upper_bound R (fun r y => -r.point y 0) (-1)
    fun r hr => (hc0 r (.inr hr)).neg
  set K : Set Space := pieceSet M a b ∪ ⋃ c ∈ C, G.coupon c '' Icc (0 : ℝ × ℝ) 1
  have hKy : ∀ z ∈ K, z 1 ∈ Icc a b := by
    rintro z (⟨r, -, hz, -⟩ | hz)
    · exact ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩
    · obtain ⟨c, hc, p, hp, rfl⟩ := mem_iUnion₂.1 hz
      exact hC c hc p hp
  have hKbox : ∀ z ∈ K, |z 0| < 1 := by
    rintro z (⟨r, -, hz, e⟩ | hz)
    · rw [← e]
      exact (hG.curve_mem r.strand (r.mem_domain (r.param_mem
        ⟨(le_max_right _ _).trans hz.1, hz.2.trans (min_le_right _ _)⟩))).1
    · obtain ⟨c, hc, p, hp, rfl⟩ := mem_iUnion₂.1 hz
      exact (hG.coupon_mem c p hp).1 0
  have hKc : IsCompact K := by
    refine IsCompact.union ?_ ((Set.toFinite C).isCompact_biUnion fun c _ =>
      (isCompact_Icc).image (G.smooth_coupon c).continuous)
    have := Piece.finite hfin
    have e : pieceSet M a b = ⋃ r ∈ M, r.point '' Icc (max a r.lo) (min b r.hi) := by
      ext z
      simp only [mem_iUnion, mem_image, exists_prop]
      constructor
      · rintro ⟨r, hr, hz, e⟩
        exact ⟨r, hr, _, hz, e⟩
      · rintro ⟨r, hr, y, hy, rfl⟩
        have h1 : r.point y 1 = y := r.point_one
          ⟨(le_max_right _ _).trans hy.1, hy.2.trans (min_le_right _ _)⟩
        exact ⟨r, hr, by rw [h1]; exact hy, by rw [h1]⟩
    rw [e]
    exact (Set.toFinite M).isCompact_biUnion fun r _ => isCompact_Icc.image_of_continuousOn
      (r.continuousOn_point.mono (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)))
  have hlu : ∀ y ∈ Icc a b, l y < -u y := fun y hy => by
    have h1 : ∀ r ∈ R, l y < r.point y 0 := fun r hr =>
      hllt y _ (abs_lt.1 (hx r (.inr hr) y hy)).1 fun q hq => hLR q hq r hr y hy
    have hl1 : l y < 1 := hllt y _ (by norm_num) fun q hq => (abs_lt.1 (hx q (.inl hq) y hy)).2
    have := hult y (-l y) (by linarith) fun r hr => neg_lt_neg (h1 r hr)
    linarith
  obtain ⟨p, q, hp, hq, hpq, hK⟩ := exists_walls (K := planeProj '' K)
    (hKc.image (by unfold planeProj; fun_prop)) hlc huc.neg hlu (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨hKy z hz, ?_, ?_⟩
      · exact hllt _ _ (abs_lt.1 (hKbox z hz)).1 fun r hr => hKL r hr z hz
      · have := hult (z 1) (-z 0) (by linarith [(abs_lt.1 (hKbox z hz)).2])
          fun r hr => neg_lt_neg (hKR r hr z hz)
        show z 0 < -u (z 1)
        linarith)
  have sideL : ∀ r ∈ L, ∀ y ∈ Icc a b, r.point y 0 < p y := fun r hr y hy =>
    (hlge r hr y).trans_lt (hpq y hy).1
  have sideR : ∀ r ∈ R, ∀ y ∈ Icc a b, q y < r.point y 0 := fun r hr y hy =>
    lt_of_lt_of_le (hpq y hy).2.2 (by show -u y ≤ _; linarith [huge r hr y])
  have sideM : ∀ z ∈ K, p (z 1) < z 0 ∧ z 0 < q (z 1) := fun z hz =>
    hK (planeProj z) ⟨z, hz, rfl⟩
  have split : ∀ z ∈ P.ribbonSet, z 1 ∈ Icc a b →
      (∃ r ∈ L, r.point (z 1) = z) ∨ z ∈ pieceSet M a b ∨ ∃ r ∈ R, r.point (z 1) = z := by
    intro z hz hy
    obtain ⟨r, hr, e⟩ := exists_piece_of_mem hfin hz
    rcases hall r (hr.1.trans hy.2) (hy.1.trans hr.2) with h | h | h
    exacts [.inl ⟨r, h, e⟩, .inr (.inr ⟨r, h, e⟩),
      .inr (.inl ⟨r, h, ⟨max_le hy.1 hr.1, le_min hy.2 hr.2⟩, e⟩)]
  have hspanmem : ∀ r, r ∈ L ∨ r ∈ R → ∀ y ∈ Icc a b, r.point y ∈ P.ribbonSet ∧ r.point y 1 = y :=
    fun r hr y hy => ⟨r.point_mem (hI r hr hy), r.point_one (hI r hr hy)⟩
  have hMmem : ∀ z ∈ pieceSet M a b, z ∈ P.ribbonSet := by
    rintro z ⟨r, -, hz, e⟩
    rw [← e]
    exact r.point_mem ⟨(le_max_right _ _).trans hz.1, hz.2.trans (min_le_right _ _)⟩
  have hcoupon : ∀ c ∈ P.coupons, ∀ w, c.1 w 1 ∈ Icc a b → c.1 w ∈ K := by
    rintro _ ⟨c, rfl⟩ w hw
    exact .inr (mem_iUnion₂.2 ⟨c, by_contra fun h => hC' c h w w.2 hw, w, w.2, rfl⟩)
  refine ⟨⟨sL, g, sR⟩, ⟨p, q, hp, hq, fun y hy => (hpq y hy).2.1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro z (hz | hz) hy
    · rcases split z hz hy with ⟨r, hr, e⟩ | h | ⟨r, hr, e⟩
      · have := sideL r hr _ hy
        rw [e] at this
        exact ⟨this.ne, (this.trans (hpq _ hy).2.1).ne⟩
      · exact ⟨(sideM z (.inl h)).1.ne', (sideM z (.inl h)).2.ne⟩
      · have := sideR r hr _ hy
        rw [e] at this
        exact ⟨((hpq _ hy).2.1.trans this).ne', this.ne'⟩
    · obtain ⟨c, hc, w, rfl⟩ := mem_iUnion₂.1 hz
      have := sideM _ (hcoupon c hc w hy)
      exact ⟨this.1.ne', this.2.ne⟩
  · refine hvL _ (Set.ext fun z => ⟨?_, ?_⟩) (Set.eq_empty_iff_forall_notMem.2 ?_)
    · rintro ⟨hz, hy, hlt⟩
      rcases split z hz hy with ⟨r, hr, e⟩ | h | ⟨r, hr, e⟩
      · exact ⟨r, hr, ⟨max_le hy.1 (hI r (.inl hr) hy).1, le_min hy.2 (hI r (.inl hr) hy).2⟩, e⟩
      · exact absurd hlt (sideM z (.inl h)).1.not_gt
      · have := sideR r hr _ hy
        rw [e] at this
        exact absurd hlt ((hpq _ hy).2.1.trans this).not_gt
    · rintro ⟨r, hr, hz, e⟩
      have hy : z 1 ∈ Icc a b := ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩
      refine ⟨e ▸ (hspanmem r (.inl hr) _ hy).1, hy, ?_⟩
      have := sideL r hr _ hy
      rwa [e] at this
    · rintro c ⟨hc, w, hwy, hwx⟩
      exact absurd hwx (sideM _ (hcoupon c hc w hwy)).1.not_gt
  · refine helem _ (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨hz, hy, hpz, hzq⟩
      rcases split z hz hy with ⟨r, hr, e⟩ | h | ⟨r, hr, e⟩
      · have := sideL r hr _ hy
        rw [e] at this
        exact absurd hpz this.not_gt
      · exact h
      · have := sideR r hr _ hy
        rw [e] at this
        exact absurd hzq this.not_gt
    · exact fun h => ⟨hMmem z h, hKy z (.inl h), sideM z (.inl h)⟩
    · rintro ⟨⟨c, rfl⟩, w, hwy, -⟩
      exact ⟨c, by_contra fun h => hC' c h w w.2 hwy, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      exact ⟨⟨c, rfl⟩, ⟨0, h0⟩, hC c hc 0 h0,
        sideM _ (.inr (mem_iUnion₂.2 ⟨c, hc, 0, h0, rfl⟩))⟩
  · refine hvR _ (Set.ext fun z => ⟨?_, ?_⟩) (Set.eq_empty_iff_forall_notMem.2 ?_)
    · rintro ⟨hz, hy, hlt⟩
      rcases split z hz hy with ⟨r, hr, e⟩ | h | ⟨r, hr, e⟩
      · have := sideL r hr _ hy
        rw [e] at this
        exact absurd hlt (this.trans (hpq _ hy).2.1).not_gt
      · exact absurd hlt (sideM z (.inl h)).2.not_gt
      · exact ⟨r, hr, ⟨max_le hy.1 (hI r (.inr hr) hy).1, le_min hy.2 (hI r (.inr hr) hy).2⟩, e⟩
    · rintro ⟨r, hr, hz, e⟩
      have hy : z 1 ∈ Icc a b := ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩
      refine ⟨e ▸ (hspanmem r (.inr hr) _ hy).1, hy, ?_⟩
      have := sideR r hr _ hy
      rwa [e] at this
    · rintro c ⟨hc, w, hwy, hwx⟩
      exact absurd hwx (sideM _ (hcoupon c hc w hwy)).2.not_gt
  all_goals
    first
      | (show HasEnds P (levelSet G a) (sL ++ (g.src ++ sR)))
      | (show HasEnds P (levelSet G b) (sL ++ (g.tgt ++ sR)))
  · have hy := left_mem_Icc.2 hab.le
    have hset : levelSet G a = (fun r : Piece G => r.point a) '' ↑L ∪
        ({z ∈ pieceSet M a b | z 1 = a} ∪ (fun r : Piece G => r.point a) '' ↑R) := by
      ext z
      constructor
      · rintro ⟨hz, rfl⟩
        rcases split z hz hy with ⟨r, hr, e⟩ | h | ⟨r, hr, e⟩
        exacts [.inl ⟨r, hr, e⟩, .inr (.inl ⟨h, rfl⟩), .inr (.inr ⟨r, hr, e⟩)]
      · rintro (⟨r, hr, rfl⟩ | ⟨h, e⟩ | ⟨r, hr, rfl⟩)
        exacts [hspanmem r (.inl hr) a hy, ⟨hMmem z h, e⟩, hspanmem r (.inr hr) a hy]
    rw [hset]
    refine haL.append (hsrc.append haR ?_) ?_
    · rintro z ⟨h, hz1⟩ _ ⟨r, hr, rfl⟩
      rw [← hz1]
      exact hKR r hr z (.inl h)
    · rintro _ ⟨r, hr, rfl⟩ z (⟨h, hz1⟩ | ⟨r', hr', rfl⟩)
      · rw [← hz1]
        exact hKL r hr z (.inl h)
      · exact hLR r hr r' hr' a hy
  · have hy := right_mem_Icc.2 hab.le
    have hset : levelSet G b = (fun r : Piece G => r.point b) '' ↑L ∪
        ({z ∈ pieceSet M a b | z 1 = b} ∪ (fun r : Piece G => r.point b) '' ↑R) := by
      ext z
      constructor
      · rintro ⟨hz, rfl⟩
        rcases split z hz hy with ⟨r, hr, e⟩ | h | ⟨r, hr, e⟩
        exacts [.inl ⟨r, hr, e⟩, .inr (.inl ⟨h, rfl⟩), .inr (.inr ⟨r, hr, e⟩)]
      · rintro (⟨r, hr, rfl⟩ | ⟨h, e⟩ | ⟨r, hr, rfl⟩)
        exacts [hspanmem r (.inl hr) b hy, ⟨hMmem z h, e⟩, hspanmem r (.inr hr) b hy]
    rw [hset]
    refine hbL.append (htgt.append hbR ?_) ?_
    · rintro z ⟨h, hz1⟩ _ ⟨r, hr, rfl⟩
      rw [← hz1]
      exact hKR r hr z (.inl h)
    · rintro _ ⟨r, hr, rfl⟩ z (⟨h, hz1⟩ | ⟨r', hr', rfl⟩)
      · rw [← hz1]
        exact hKL r hr z (.inl h)
      · exact hLR r hr r' hr' b hy

end Canon.Skein.RibbonTangle

end
