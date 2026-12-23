import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepSlices

/-!
# The slice at a coupon

A slab around the band of one coupon is a slice with this coupon: the pieces that end at its
places run to the two faces of the slab, and all others pass it on its left or on its right.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ a b : ℝ}

/-- Pieces in order over a height give their ends in this order. -/
lemma hasEnds_get {y : ℝ} (s : List (TangleEnd κ)) (Q : Fin s.length → Piece G)
    (hend : ∀ i, (Q i).ending = s.get i) (hy : ∀ i, y ∈ Icc (Q i).lo (Q i).hi)
    (hc : ¬IsCriticalHeight G y)
    (hord : ∀ i i', i < i' → (Q i).point y 0 < (Q i').point y 0) :
    HasEnds (RibbonPicture.ofGraph G) (range fun i => (Q i).point y) s := by
  have h := hasEnds_of_list (P := RibbonPicture.ofGraph G) (A := range fun i => (Q i).point y)
    (y := y) (List.ofFn fun i => (s.get i, (Q i).point)) (fun z => ?_) ?_ (fun f hf d hd e => ?_)
    (List.pairwise_ofFn.2 fun i i' h => hord i i' h)
  · rwa [show (List.ofFn fun i => (s.get i, (Q i).point)).map Prod.fst = s by
      simp [List.map_ofFn, Function.comp_def]] at h
  · simp [List.mem_ofFn]
  · rintro _ ⟨i, rfl⟩
    exact (Q i).point_mem (hy i)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact hend i ▸ (Q i).isEnd_of_not_critical hd (hy i) hc e

/-- The points of a flat coupon lie in its column, and in those of its ends in their order. -/
lemma flatCoupon_port_mem {w h : ℝ} (hw : 0 < w) (o : Space) (l : CouponLabel κ Coupon)
    (j : l.Port) : flatCoupon o w h (l.portPoint j) 0 ∈ Icc (o 0) (o 0 + w) := by
  obtain ⟨⟨h0, -⟩, h1, -⟩ := CouponLabel.portPoint_mem l j
  rw [RibbonExamples.flatCoupon_apply]
  simp only [Matrix.cons_val_zero]
  change (0 : ℝ) ≤ _ at h0
  change _ ≤ (1 : ℝ) at h1
  constructor <;> nlinarith

/-- The places of one side of a flat coupon are ordered as their numbers. -/
lemma flatCoupon_port_lt {w h : ℝ} (hw : 0 < w) (o : Space) {n : ℕ} {i i' : Fin n} (hi : i < i')
    (y : ℝ) : flatCoupon o w h (((i : ℕ) + 1 : ℝ) / (n + 1), y) 0 <
      flatCoupon o w h (((i' : ℕ) + 1 : ℝ) / (n + 1), y) 0 := by
  have hii : ((i : ℕ) : ℝ) < (i' : ℕ) := by exact_mod_cast hi
  simp only [RibbonExamples.flatCoupon_apply, Matrix.cons_val_zero]
  gcongr

/-- A slab around the band of one coupon is a coupon with its strands. -/
lemma isSlabSlice_coupon (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hleft : IsLeftFramed G)
    (hgen : IsGenericProjection G) (ha : -1 ≤ a) (hb : b ≤ 1) (c : Fin G.numCoupons)
    (hband : couponBand G c ⊆ Ioo a b)
    (hq : ∀ y ∈ Icc a b, y ∉ couponBand G c → IsQuiet G y) : IsSlabSlice G a b := by
  classical
  obtain ⟨o, w, h, hw, hh, hf⟩ := hflat c
  have hfin := hgen.finite_critical
  have := Piece.finite hfin
  have := Fintype.ofFinite (Piece G)
  obtain ⟨P, hinj, hend, hbot, htop, honly⟩ :=
    exists_port_pieces hG hflat hgen c hw hh hf
  have hB := couponBand_eq hf
  have hao : a < o 1 := (hband (hB ▸ left_mem_Icc.2 (le_add_of_nonneg_right hh.le))).1
  have hob : o 1 + h < b := (hband (hB ▸ right_mem_Icc.2 (le_add_of_nonneg_right hh.le))).2
  have hab : a < b := by linarith
  have hBI : couponBand G c ⊆ Icc a b := hband.trans Ioo_subset_Icc_self
  have hnc : ∀ y ∈ Icc a b, ¬IsCriticalHeight G y ∧ ¬IsDoubleHeight G y := fun y hy => by
    by_cases hyb : y ∈ couponBand G c
    · exact ⟨fun ⟨x, hx, e⟩ => hgen.critical_notMem_band x c hx (e ▸ hyb),
        fun ⟨x, x', hx, e⟩ => hgen.double_notMem_band x x' c hx (e ▸ hyb)⟩
    · exact ⟨(hq y hy hyb).1, (hq y hy hyb).2.1⟩
  have hends : ∀ (r : Piece G) (y : ℝ), (y = r.lo ∨ y = r.hi) → y ∈ Icc a b →
      (y = 1 ∨ y = -1) ∨ (y ∈ couponBand G c ∧ ∃ j, P j = r) := fun r y hy hI => by
    by_cases hyb : y ∈ couponBand G c
    · exact .inr ⟨hyb, honly r y hy hyb⟩
    rcases r.end_height hG hflat hy with h' | h' | ⟨c', h'⟩
    exacts [.inl (eq_or_eq_neg_of_abs_eq h'), absurd h' (hnc y hI).1,
      absurd h' ((hq y hI hyb).2.2 c')]
  have hlo : ∀ i, (P (.inl i)).lo ≤ a := fun i => by
    by_contra hlt
    push Not at hlt
    have h1 := (P (.inl i)).lo_lt_hi
    rw [(hbot i).1] at h1
    rcases hends _ _ (.inl rfl) ⟨hlt.le, by linarith⟩ with (h' | h') | ⟨h', -⟩
    · linarith
    · linarith
    · rw [hB] at h'
      linarith [h'.1]
  have hhi : ∀ i, b ≤ (P (.inr i)).hi := fun i => by
    by_contra hlt
    push Not at hlt
    have h1 := (P (.inr i)).lo_lt_hi
    rw [(htop i).1] at h1
    rcases hends _ _ (.inr rfl) ⟨by linarith, hlt.le⟩ with (h' | h') | ⟨h', -⟩
    · linarith
    · linarith
    · rw [hB] at h'
      linarith [h'.2]
  have hsub : ∀ j, Icc (max a (P j).lo) (min b (P j).hi) ⊆ Icc a b ∩ Icc (P j).lo (P j).hi :=
    fun j => subset_inter (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
      (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _))
  have hJl : ∀ i, max a (P (.inl i)).lo = a ∧ min b (P (.inl i)).hi = o 1 := fun i =>
    ⟨max_eq_left (hlo i), by rw [(hbot i).1, min_eq_right (by linarith)]⟩
  have hJr : ∀ i, max a (P (.inr i)).lo = o 1 + h ∧ min b (P (.inr i)).hi = b := fun i =>
    ⟨by rw [(htop i).1, max_eq_right (by linarith)], min_eq_left (hhi i)⟩
  set S : Finset (Piece G) := Finset.univ.filter fun r => r.lo ≤ a ∧ b ≤ r.hi
  have hS : ∀ r, r ∈ S ↔ r.lo ≤ a ∧ b ≤ r.hi := fun r => by simp [S]
  have hrI : ∀ r ∈ S, Icc a b ⊆ Icc r.lo r.hi := fun r hr =>
    Icc_subset_Icc ((hS r).1 hr).1 ((hS r).1 hr).2
  have hSP : ∀ r ∈ S, ∀ j, r ≠ P j := fun r hr j e => by
    subst e
    obtain ⟨h1, h2⟩ := (hS _).1 hr
    rcases j with i | i
    · rw [(hbot i).1] at h2
      linarith
    · rw [(htop i).1] at h1
      linarith
  have hne : ∀ p q : Piece G, p ≠ q → ∀ y ∈ Icc a b, y ∈ Icc p.lo p.hi → y ∈ Icc q.lo q.hi →
      p.point y 0 ≠ q.point y 0 := fun p q hpq y hy h1 h2 =>
    p.proj_ne hpq h1 h2 (hnc y hy).1 (hnc y hy).2
  have hBo : Icc (o 1) (o 1 + h) ⊆ Icc a b := hB ▸ hBI
  have ho : o 1 ∈ Icc (o 1) (o 1 + h) := left_mem_Icc.2 (le_add_of_nonneg_right hh.le)
  have hcol : ∀ r ∈ S, ∀ y ∈ couponBand G c,
      r.point y 0 ∉ Icc (o 0) (o 0 + w) := fun r hr y hy => by
    rw [← couponColumn_eq hf]
    exact r.notMem_column hgen
      ⟨((hS r).1 hr).1.trans_lt (hband hy).1, (hband hy).2.trans_le ((hS r).1 hr).2⟩ hy
  set L := S.filter fun r => r.point (o 1) 0 < o 0
  set R := S.filter fun r => o 0 + w < r.point (o 1) 0
  have hLR : ∀ r ∈ S, r ∈ L ∨ r ∈ R := fun r hr => by
    have := hcol r hr (o 1) (hB ▸ ho)
    rw [mem_Icc, not_and_or, not_le, not_le] at this
    exact this.imp (fun h' => Finset.mem_filter.2 ⟨hr, h'⟩)
      fun h' => Finset.mem_filter.2 ⟨hr, h'⟩
  have hinS : ∀ r, r ∈ L ∨ r ∈ R → r ∈ S := fun r hr =>
    hr.elim (fun h' => (Finset.mem_filter.1 h').1) fun h' => (Finset.mem_filter.1 h').1
  have hside : ∀ r ∈ S, ∀ y ∈ Icc (o 1) (o 1 + h),
      (r ∈ L → r.point y 0 < o 0) ∧ (r ∈ R → o 0 + w < r.point y 0) := fun r hr y hy => by
    have hc0 : ContinuousOn (fun y => r.point y 0) (Icc (o 1) (o 1 + h)) :=
      (r.continuousOn_point_coord 0).mono (hBo.trans (hrI r hr))
    refine ⟨fun h' => lt_of_forall_ne hc0 continuousOn_const (fun v hv e => ?_) ho
      (Finset.mem_filter.1 h').2 hy, fun h' => lt_of_forall_ne continuousOn_const hc0
      (fun v hv e => ?_) ho (Finset.mem_filter.1 h').2 hy⟩
    · exact hcol r hr v (hB ▸ hv) ⟨e.ge, e.le.trans (by linarith)⟩
    · exact hcol r hr v (hB ▸ hv) ⟨e ▸ (by linarith), e.ge⟩
  have hanchor : ∀ j, ∃ y ∈ Icc (max a (P j).lo) (min b (P j).hi),
      y ∈ Icc (o 1) (o 1 + h) ∧ (P j).point y 0 ∈ Icc (o 0) (o 0 + w) := by
    rintro (i | i)
    · refine ⟨o 1, ?_, ho, ?_⟩
      · rw [(hJl i).1, (hJl i).2]; exact ⟨hao.le, le_rfl⟩
      · rw [(hbot i).2]; exact flatCoupon_port_mem hw o _ _
    · refine ⟨o 1 + h, ?_, right_mem_Icc.2 (le_add_of_nonneg_right hh.le), ?_⟩
      · rw [(hJr i).1, (hJr i).2]; exact ⟨le_rfl, hob.le⟩
      · rw [(htop i).2]; exact flatCoupon_port_mem hw o _ _
  have hordl : ∀ i i', i < i' → ∀ y ∈ Icc a (o 1),
      (P (.inl i)).point y 0 < (P (.inl i')).point y 0 := fun i i' hii y hy => by
    have hJ : ∀ k, Icc a (o 1) ⊆ Icc (P (.inl k)).lo (P (.inl k)).hi := fun k =>
      Icc_subset_Icc (hlo k) (hbot k).1.ge
    refine (P (.inl i)).lt_of_ne _ (hJ i) (hJ i') (fun v hv => ?_) (right_mem_Icc.2 hao.le) ?_ hy
    · exact hne _ _ (fun e => hii.ne (Sum.inl_injective (hinj e))) v
        ⟨hv.1, hv.2.trans (hBo ho).2⟩ (hJ i hv) (hJ i' hv)
    · rw [(hbot i).2, (hbot i').2]
      exact flatCoupon_port_lt hw o hii 0
  have hordr : ∀ i i', i < i' → ∀ y ∈ Icc (o 1 + h) b,
      (P (.inr i)).point y 0 < (P (.inr i')).point y 0 := fun i i' hii y hy => by
    have hJ : ∀ k, Icc (o 1 + h) b ⊆ Icc (P (.inr k)).lo (P (.inr k)).hi := fun k =>
      Icc_subset_Icc (htop k).1.le (hhi k)
    refine (P (.inr i)).lt_of_ne _ (hJ i) (hJ i') (fun v hv => ?_) (left_mem_Icc.2 hob.le) ?_ hy
    · exact hne _ _ (fun e => hii.ne (Sum.inr_injective (hinj e))) v
        ⟨by linarith [hv.1], hv.2⟩ (hJ i hv) (hJ i' hv)
    · rw [(htop i).2, (htop i').2]
      exact flatCoupon_port_lt hw o hii 1
  have hflatmem : ∀ z ∈ ⋃ c' ∈ ({c} : Set (Fin G.numCoupons)),
      G.coupon c' '' Icc (0 : ℝ × ℝ) 1, z 1 ∈ Icc (o 1) (o 1 + h) ∧
        z 0 ∈ Icc (o 0) (o 0 + w) := by
    intro z hz
    obtain ⟨_, rfl, p, hp, rfl⟩ := mem_iUnion₂.1 hz
    refine ⟨hB ▸ coupon_height_mem hflat _ hp, ?_⟩
    rw [hf p hp, RibbonExamples.flatCoupon_apply]
    obtain ⟨⟨h1, -⟩, h3, -⟩ := hp
    change (0 : ℝ) ≤ _ at h1
    change _ ≤ (1 : ℝ) at h3
    simp only [Matrix.cons_val_zero]
    constructor <;> nlinarith
  have hcoord : ∀ z ∈ pieceSet (range P) a b, ∃ j, z 1 ∈ Icc (max a (P j).lo) (min b (P j).hi) ∧
      (P j).point (z 1) = z := by
    rintro z ⟨-, ⟨j, rfl⟩, hz, e⟩
    exact ⟨j, hz, e⟩
  have hmem : ∀ j, ∀ y ∈ Icc (max a (P j).lo) (min b (P j).hi),
      (P j).point y ∈ pieceSet (range P) a b := fun j y hy =>
    ⟨P j, mem_range_self j, by rw [(P j).point_one (hsub j hy).2]; exact hy,
      by rw [(P j).point_one (hsub j hy).2]⟩
  refine exists_slice hG hleft hfin hab (hnc a (left_mem_Icc.2 hab.le)).1
    (hnc b (right_mem_Icc.2 hab.le)).1 L R (range P) {c} (.coupon (G.label c).box)
    (fun r hr => (hS r).1 (hinS r hr)) (fun r h1 h2 => ?_)
    (fun r r' hr hr' hne' y hy =>
      hne r r' hne' y hy (hrI r (hinS r hr) hy) (hrI r' (hinS r' hr') hy))
    (fun r hr r' hr' y hy => ?_) ?_ (fun c' hc' p hp hy => ?_) (fun r hr z hz => ?_)
    (fun r hr z hz => ?_) (fun U hU hC => ?_) ?_ ?_
  · by_cases hr : r ∈ range P
    · exact .inr (.inr hr)
    refine (hLR r ((hS r).2 ⟨?_, ?_⟩)).imp_right .inl
    · by_contra hlt
      push Not at hlt
      rcases hends r _ (.inl rfl) ⟨hlt.le, h1⟩ with (h' | h') | ⟨-, h'⟩
      exacts [by linarith [r.lo_lt_hi, (r.range_mem hG).2], by linarith, hr h']
    · by_contra hlt
      push Not at hlt
      rcases hends r _ (.inr rfl) ⟨h2, hlt.le⟩ with (h' | h') | ⟨-, h'⟩
      exacts [by linarith, by linarith [r.lo_lt_hi, (r.range_mem hG).1], hr h']
  · obtain ⟨hrS, h1⟩ := Finset.mem_filter.1 hr
    obtain ⟨hrS', h2⟩ := Finset.mem_filter.1 hr'
    exact r.lt_of_ne r' (hrI r hrS) (hrI r' hrS')
      (fun v hv => hne r r' (by rintro rfl; linarith) v hv (hrI r hrS hv) (hrI r' hrS' hv))
      (hBo ho) (by linarith) hy
  · intro c' hc' p hp
    rw [mem_singleton_iff.1 hc']
    exact hBI (coupon_height_mem hflat c hp)
  · have hyc := coupon_height_mem hflat c' hp
    by_cases hyb : G.coupon c' p 1 ∈ couponBand G c
    · exact disjoint_left.1 (hgen.band_disjoint (fun e => hc' e)) hyc hyb
    · exact (hq _ hy hyb).2.2 c' hyc
  · have hrS := hinS r (.inl hr)
    rcases hz with hz | hz
    · obtain ⟨j, hj, e⟩ := hcoord z hz
      obtain ⟨y₀, hy₀, hy₀B, hy₀x⟩ := hanchor j
      have := r.lt_of_ne (P j) ((hsub j).trans inter_subset_left |>.trans (hrI r hrS))
        ((hsub j).trans inter_subset_right)
        (fun v hv => hne r _ (hSP r hrS j) v (hsub j hv).1 (hrI r hrS (hsub j hv).1) (hsub j hv).2)
        hy₀ (((hside r hrS y₀ hy₀B).1 hr).trans_le hy₀x.1) hj
      rwa [e] at this
    · obtain ⟨h1, h2⟩ := hflatmem z hz
      exact ((hside r hrS _ h1).1 hr).trans_le h2.1
  · have hrS := hinS r (.inr hr)
    rcases hz with hz | hz
    · obtain ⟨j, hj, e⟩ := hcoord z hz
      obtain ⟨y₀, hy₀, hy₀B, hy₀x⟩ := hanchor j
      have := (P j).lt_of_ne r ((hsub j).trans inter_subset_right)
        ((hsub j).trans inter_subset_left |>.trans (hrI r hrS))
        (fun v hv => hne _ r (hSP r hrS j).symm v (hsub j hv).1 (hsub j hv).2
          (hrI r hrS (hsub j hv).1))
        hy₀ (hy₀x.2.trans_lt ((hside r hrS y₀ hy₀B).2 hr)) hj
      rwa [e] at this
    · obtain ⟨h1, h2⟩ := hflatmem z hz
      exact h2.2.trans_lt ((hside r hrS _ h1).2 hr)
  · refine ⟨o, w, h, Fin.append (fun i => (P (.inl i)).point) fun i => (P (.inr i)).point, hw, hh,
      hao, hob, ?_, ⟨?_, ?_, ?_, fun d hd => ⟨isFramedLeft_of_mem_ribbons G hleft hd.1, ?_⟩⟩,
      fun i => ?_, fun i => ?_, fun i i' hii y hy => ?_, fun i i' hii y hy => ?_⟩
    · rw [hC, image_singleton]
      have e : (fun p : Icc (0 : ℝ × ℝ) 1 => G.coupon c p) =
          fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon o w h p := funext fun p => hf p p.2
      rw [e]
    · refine fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact (P (.inl i)).continuousOn_point.mono (Icc_subset_Icc (hlo i) (hbot i).1.ge)
      · exact (P (.inr i)).continuousOn_point.mono (Icc_subset_Icc (htop i).1.le (hhi i))
    · refine fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
        simp only [Fin.append_left, Fin.append_right] <;> intro y hy
      · exact (P (.inl i)).point_one (Icc_subset_Icc (hlo i) (hbot i).1.ge hy)
      · exact (P (.inr i)).point_one (Icc_subset_Icc (htop i).1.le (hhi i) hy)
    · rw [restrict_ribbonSet, hU]
      ext z
      rw [mem_iUnion]
      constructor
      · intro hz
        obtain ⟨j, hj, e⟩ := hcoord z hz
        rcases j with i | i
        · refine ⟨Fin.castAdd _ i, ?_⟩
          simp only [Fin.append_left]
          rw [(hJl i).1, (hJl i).2] at hj
          exact ⟨z 1, hj, e⟩
        · refine ⟨Fin.natAdd _ i, ?_⟩
          simp only [Fin.append_right]
          rw [(hJr i).1, (hJr i).2] at hj
          exact ⟨z 1, hj, e⟩
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
          simp only [Fin.append_left, Fin.append_right] <;> rintro ⟨y, hy, rfl⟩
        · exact hmem _ y (by rwa [(hJl i).1, (hJl i).2])
        · exact hmem _ y (by rwa [(hJr i).1, (hJr i).2])
    · refine fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
        simp only [Fin.append_left, Fin.append_right] <;> intro y hy e
      · have := (P (.inl i)).label_of_mem_Ioo hd.1
          ⟨(hlo i).trans_lt hy.1, (hbot i).1.symm ▸ hy.2⟩ e
        rwa [hend] at this
      · have := (P (.inr i)).label_of_mem_Ioo hd.1
          ⟨(htop i).1.symm ▸ hy.1, hy.2.trans_le (hhi i)⟩ e
        rwa [hend] at this
    · simp only [Fin.append_left]
      exact (hbot i).2
    · simp only [Fin.append_right]
      exact (htop i).2
    · simp only [Fin.append_left]
      exact hordl i i' hii y hy
    · simp only [Fin.append_right]
      exact hordr i i' hii y hy
  · have he : {z ∈ pieceSet (range P) a b | z 1 = a} = range fun i => (P (.inl i)).point a := by
      ext z
      constructor
      · rintro ⟨hz, hza⟩
        obtain ⟨j, hj, e⟩ := hcoord z hz
        rw [hza] at hj e
        rcases j with i | i
        · exact ⟨i, e⟩
        · rw [(hJr i).1] at hj
          linarith [hj.1]
      · rintro ⟨i, rfl⟩
        exact ⟨hmem _ a (by rw [(hJl i).1, (hJl i).2]; exact ⟨le_rfl, hao.le⟩),
          (P (.inl i)).point_one ⟨hlo i, (hbot i).1.symm ▸ hao.le⟩⟩
    rw [he]
    exact hasEnds_get _ _ (fun i => hend _) (fun i => ⟨hlo i, (hbot i).1.symm ▸ hao.le⟩)
      (hnc a (left_mem_Icc.2 hab.le)).1 fun i i' hii => hordl i i' hii a ⟨le_rfl, hao.le⟩
  · have he : {z ∈ pieceSet (range P) a b | z 1 = b} = range fun i => (P (.inr i)).point b := by
      ext z
      constructor
      · rintro ⟨hz, hzb⟩
        obtain ⟨j, hj, e⟩ := hcoord z hz
        rw [hzb] at hj e
        rcases j with i | i
        · rw [(hJl i).2] at hj
          linarith [hj.2]
        · exact ⟨i, e⟩
      · rintro ⟨i, rfl⟩
        exact ⟨hmem _ b (by rw [(hJr i).1, (hJr i).2]; exact ⟨hob.le, le_rfl⟩),
          (P (.inr i)).point_one ⟨(htop i).1.symm ▸ hob.le, hhi i⟩⟩
    rw [he]
    exact hasEnds_get _ _ (fun i => hend _) (fun i => ⟨(htop i).1.symm ▸ hob.le, hhi i⟩)
      (hnc b (right_mem_Icc.2 hab.le)).1 fun i i' hii => hordr i i' hii b ⟨hob.le, le_rfl⟩

end Canon.Skein.RibbonTangle

end
