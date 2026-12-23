import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepSlab

/-!
# The slices at the events of a generic tangle

A slab around a stationary height, around the height of a double point or around the band of a
coupon, quiet elsewhere, is a slice with a minimum or a maximum, a crossing, or a coupon.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ a b : ℝ}

/-- A height without stationary points, double points and coupons. -/
def IsQuiet (G : Tangle κ Coupon) (y : ℝ) : Prop :=
  ¬IsCriticalHeight G y ∧ ¬IsDoubleHeight G y ∧ ∀ c, y ∉ couponBand G c

/-- The slab from `a` to `b` shows one slice, and has its ends at its two faces. -/
def IsSlabSlice (G : Tangle κ Coupon) (a b : ℝ) : Prop :=
  ∃ x : SlicedTangle.Slice κ Coupon, IsSlice (RibbonPicture.ofGraph G) x a b ∧
    HasEnds (RibbonPicture.ofGraph G) (levelSet G a) x.src ∧
    HasEnds (RibbonPicture.ofGraph G) (levelSet G b) x.tgt

/-- The heights of a coupon lie in its band. -/
lemma coupon_height_mem (hflat : HasFlatCoupons G) (c : Fin G.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : G.coupon c p 1 ∈ couponBand G c := by
  obtain ⟨o, r, h, -, hh, hf⟩ := hflat c
  rw [couponBand_eq hf, hf p hp, RibbonExamples.flatCoupon_apply]
  obtain ⟨⟨-, h2⟩, -, h4⟩ := hp
  simp only [Prod.snd_zero, Prod.snd_one] at h2 h4
  refine ⟨?_, ?_⟩ <;> simp <;> nlinarith

/-- The first coordinate along a piece is continuous. -/
lemma Piece.continuousOn_point_coord (p : Piece G) (j : Fin 3) :
    ContinuousOn (fun y => p.point y j) (Icc p.lo p.hi) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn p.continuousOn_point

/-- Pieces are in one order over an interval over which their projections do not meet. -/
lemma Piece.lt_of_ne (p q : Piece G) {u w y₀ y : ℝ} (hp : Icc u w ⊆ Icc p.lo p.hi)
    (hq : Icc u w ⊆ Icc q.lo q.hi) (hne : ∀ y ∈ Icc u w, p.point y 0 ≠ q.point y 0)
    (h₀ : y₀ ∈ Icc u w) (hlt : p.point y₀ 0 < q.point y₀ 0) (hy : y ∈ Icc u w) :
    p.point y 0 < q.point y 0 :=
  lt_of_forall_ne ((p.continuousOn_point_coord 0).mono hp) ((q.continuousOn_point_coord 0).mono hq)
    hne h₀ hlt hy

/-- The position along a piece as a function of the height has the quotient of the speeds as its
derivative. -/
lemma Piece.hasDerivAt_point (p : Piece G) {y : ℝ} (hy : y ∈ Ioo p.lo p.hi) :
    HasDerivAt (fun v => p.point v 0)
      (speed G p.strand (p.param y) 0 / speed G p.strand (p.param y) 1) y := by
  have hu := p.param_mem_Ioo hy
  have hc : ContinuousAt p.param y :=
    p.continuousOn_param.continuousAt (Icc_mem_nhds hy.1 hy.2)
  have hinv : HasDerivAt p.param (speed G p.strand (p.param y) 1)⁻¹ y :=
    HasDerivAt.of_local_left_inverse hc (p.hasDerivAt_height hu) (p.speed_ne_zero hu)
      (Filter.eventually_of_mem (Icc_mem_nhds hy.1 hy.2) fun v hv => p.height_param hv)
  have hx : HasDerivAt (fun t => G.curve p.strand t 0) (speed G p.strand (p.param y) 0)
      (p.param y) :=
    ((hasDerivWithinAt_coord G p.strand 0 (p.mem_domain (Ioo_subset_Icc_self hu))).mono
      fun _ => p.mem_domain).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  rw [div_eq_mul_inv]
  exact hx.comp y hinv

/-- Two pieces over one point of the plane at their parameters give a double point. -/
lemma Piece.exists_double (p q : Piece G) {y : ℝ} (hp : y ∈ Icc p.lo p.hi)
    (hq : y ∈ Icc q.lo q.hi) (hne : p.point y ≠ q.point y) (h : p.point y 0 = q.point y 0) :
    ∃ t t', IsDoublePoint G (p.strand, t) (q.strand, t') ∧
      G.curve p.strand t = p.point y ∧ G.curve q.strand t' = q.point y ∧
      speed G p.strand t = speed G p.strand (p.param y) ∧
      speed G q.strand t' = speed G q.strand (q.param y) := by
  obtain ⟨t, ht, -, hct, hst, -⟩ :=
    exists_paramSet G p.strand (p.mem_domain (p.param_mem hp))
  obtain ⟨t', ht', -, hct', hst', -⟩ :=
    exists_paramSet G q.strand (q.mem_domain (q.param_mem hq))
  refine ⟨t, t', ⟨ht, ht', fun hab => hne ?_, ?_, ?_⟩, hct, hct', hst, hst'⟩
  · simp only [Prod.mk.injEq] at hab
    rw [Piece.point, Piece.point, ← hct, ← hct', hab.1, hab.2]
  · rw [hct, hct']; exact h
  · rw [hct, hct']
    exact (p.height_param hp).trans (q.height_param hq).symm

/-- Two pieces at a height, the left one first, give two ends. -/
lemma hasEnds_pair (X Y : Piece G) {y : ℝ} (hy : y ∈ Icc a b) (hX : y ∈ Icc X.lo X.hi)
    (hY : y ∈ Icc Y.lo Y.hi) (hc : ¬IsCriticalHeight G y) (hlt : X.point y 0 < Y.point y 0) :
    HasEnds (RibbonPicture.ofGraph G) {z ∈ pieceSet ({X, Y} : Set (Piece G)) a b | z 1 = y}
      [X.ending, Y.ending] := by
  refine ⟨[(X.ending, X.point y), (Y.ending, Y.point y)], rfl, by simpa using hlt, fun w => ?_,
    ?_, ?_⟩
  · constructor
    · rintro ⟨⟨Z, hZ, -, e⟩, hw⟩
      rw [hw] at e
      rcases hZ with rfl | hZ
      · simp [e]
      · rw [mem_singleton_iff] at hZ
        subst hZ
        simp [e]
    · intro hw
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨⟨X, by simp, by rw [X.point_one hX]; exact ⟨max_le hy.1 hX.1, le_min hy.2 hX.2⟩,
          by rw [X.point_one hX]⟩, X.point_one hX⟩
      · exact ⟨⟨Y, by simp, by rw [Y.point_one hY]; exact ⟨max_le hy.1 hY.1, le_min hy.2 hY.2⟩,
          by rw [Y.point_one hY]⟩, Y.point_one hY⟩
  · rintro w ⟨⟨Z, -, hzy, e⟩, -⟩
    rw [← e]
    exact Z.point_mem ⟨(le_max_right _ _).trans hzy.1, hzy.2.trans (min_le_right _ _)⟩
  · intro p hp d hd e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [X.isEnd_of_not_critical hd hX hc e, Y.isEnd_of_not_critical hd hY hc e]

/-- A slab around one double point is a crossing. -/
lemma isSlabSlice_crossing (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hleft : IsLeftFramed G)
    (hgen : IsGenericProjection G) (ha : -1 ≤ a) (hb : b ≤ 1) {m : ℝ} (hm : m ∈ Ioo a b)
    (hdbl : IsDoubleHeight G m) (hq : ∀ y ∈ Icc a b, y ≠ m → IsQuiet G y) :
    IsSlabSlice G a b := by
  classical
  have hfin := hgen.finite_critical
  have := Piece.finite hfin
  have := Fintype.ofFinite (Piece G)
  obtain ⟨α, β, hαβ, hαm⟩ := hdbl
  have hβm : G.curve β.1 β.2 1 = m := by rw [← hαβ.2.2.2.2]; exact hαm
  have hmc : ¬IsCriticalHeight G m := fun ⟨x, hx, hxm⟩ =>
    hgen.critical_ne_double x α β hx hαβ (hxm.trans hαm.symm)
  have hmb : ∀ c, m ∉ couponBand G c := fun c => hαm ▸ hgen.double_notMem_band α β c hαβ
  have hnc : ∀ y ∈ Icc a b, ¬IsCriticalHeight G y ∧ ∀ c, y ∉ couponBand G c := fun y hy => by
    rcases eq_or_ne y m with rfl | h
    exacts [⟨hmc, hmb⟩, ⟨(hq y hy h).1, (hq y hy h).2.2⟩]
  have hspan : ∀ r : Piece G, r.lo ≤ b → a ≤ r.hi → r.lo ≤ a ∧ b ≤ r.hi := fun r h1 h2 =>
    r.spans hG hflat ha hb hnc h1 h2
  have hI : ∀ r : Piece G, r.lo ≤ a → b ≤ r.hi → Icc a b ⊆ Icc r.lo r.hi := fun r h1 h2 =>
    Icc_subset_Icc h1 h2
  have hmI : m ∈ Icc a b := Ioo_subset_Icc_self hm
  have hne' : ∀ p q : Piece G, p ≠ q → p.lo ≤ a → b ≤ p.hi → q.lo ≤ a → b ≤ q.hi →
      ∀ y ∈ Icc a b, y ≠ m → p.point y 0 ≠ q.point y 0 := fun p q h h1 h2 h3 h4 y hy hym =>
    p.proj_ne h (hI p h1 h2 hy) (hI q h3 h4 hy) (hq y hy hym).1 (hq y hy hym).2.1
  obtain ⟨A, hAm, hA⟩ := exists_piece_of_mem hfin
    ((mem_ribbonSet_iff G).2 ⟨α.1, α.2, hαβ.1, rfl⟩)
  obtain ⟨B, hBm, hB⟩ := exists_piece_of_mem hfin
    ((mem_ribbonSet_iff G).2 ⟨β.1, β.2, hαβ.2.1, rfl⟩)
  rw [hαm] at hAm hA
  rw [hβm] at hBm hB
  obtain ⟨hA1, hA2⟩ := hspan A (hAm.1.trans hmI.2) (hmI.1.trans hAm.2)
  obtain ⟨hB1, hB2⟩ := hspan B (hBm.1.trans hmI.2) (hmI.1.trans hBm.2)
  have hαne : ∀ x y : G.Strand × ℝ, IsDoublePoint G x y →
      G.curve x.1 x.2 ≠ G.curve y.1 y.2 := fun x y h e => h.2.2.1 (by
    obtain ⟨h1, h2⟩ := curve_injOn G h.1 h.2.1 e
    exact Prod.ext h1 h2)
  have hpts : A.point m ≠ B.point m := by rw [hA, hB]; exact hαne α β hαβ
  have hAB : A ≠ B := fun h => hpts (by rw [h])
  have hx : A.point m 0 = B.point m 0 := by rw [hA, hB]; exact hαβ.2.2.2.1
  have hpair : ∀ r r' : Piece G, r.lo ≤ a → b ≤ r.hi → r'.lo ≤ a → b ≤ r'.hi → r ≠ r' →
      r.point m 0 = r'.point m 0 → r = A ∨ r = B := by
    intro r r' h1 h2 h3 h4 hrr e
    have hne : r.point m ≠ r'.point m := fun h => hmc
      (r.point_eq_imp hrr (hI r h1 h2 hmI) (hI r' h3 h4 hmI) h).1
    obtain ⟨t, t', hd, ht, -, -, -⟩ :=
      r.exists_double r' (hI r h1 h2 hmI) (hI r' h3 h4 hmI) hne e
    have hh : G.curve r.strand t 1 = G.curve α.1 α.2 1 := by
      rw [ht, r.point_one (hI r h1 h2 hmI), hαm]
    by_contra hno
    push Not at hno
    rcases hgen.double_ne _ _ α β hd hαβ hh with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hmc (r.point_eq_imp hno.1 (hI r h1 h2 hmI) hAm (by rw [← ht, hA, ← e1])).1
    · exact hmc (r.point_eq_imp hno.2 (hI r h1 h2 hmI) hBm (by rw [← ht, hB, ← e1])).1
  have honly : ∀ r : Piece G, r.lo ≤ a → b ≤ r.hi → r ≠ A → r ≠ B →
      r.point m 0 ≠ A.point m 0 := fun r h1 h2 hrA hrB e =>
    (hpair r A h1 h2 hA1 hA2 hrA e).elim hrA hrB
  set f : ℝ → ℝ := fun y => A.point y 0 - B.point y 0
  have hAo : m ∈ Ioo A.lo A.hi := ⟨hA1.trans_lt hm.1, hm.2.trans_le hA2⟩
  have hBo : m ∈ Ioo B.lo B.hi := ⟨hB1.trans_lt hm.1, hm.2.trans_le hB2⟩
  set D : ℝ := speed G A.strand (A.param m) 0 / speed G A.strand (A.param m) 1 -
    speed G B.strand (B.param m) 0 / speed G B.strand (B.param m) 1
  have hf : HasDerivAt f D m := (A.hasDerivAt_point hAo).sub (B.hasDerivAt_point hBo)
  have hD : D ≠ 0 := fun h => by
    obtain ⟨t, t', hd, -, -, hs, hs'⟩ := A.exists_double B hAm hBm hpts hx
    refine hgen.transversal _ _ hd ?_
    show speed G A.strand t 0 * speed G B.strand t' 1 -
      speed G A.strand t 1 * speed G B.strand t' 0 = 0
    rw [hs, hs']
    have h1 := A.speed_ne_zero (A.param_mem_Ioo hAo)
    have h2 := B.speed_ne_zero (B.param_mem_Ioo hBo)
    have h3 := sub_eq_zero.1 h
    rw [div_eq_div_iff h1 h2] at h3
    linarith
  have hsl := hasDerivAt_iff_tendsto_slope.1 hf
  have hfm : f m = 0 := sub_eq_zero.2 hx
  have hsign : ∀ᶠ y in 𝓝[≠] m, 0 < D * ((y - m) * f y) := by
    have hev : ∀ᶠ y in 𝓝[≠] m, 0 < D * slope f m y :=
      (hsl.const_mul D).eventually_const_lt (mul_self_pos.2 hD)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hym
    rw [slope_def_field, hfm, sub_zero] at hy
    have h2 : 0 < (y - m) ^ 2 := by
      have := sub_ne_zero.2 (show y ≠ m from hym)
      positivity
    have := mul_pos hy h2
    rwa [show D * (f y / (y - m)) * (y - m) ^ 2 = D * ((y - m) * f y) by
      field_simp [sub_ne_zero.2 (show y ≠ m from hym)]] at this
  obtain ⟨yl, hyl, hylD⟩ : ∃ y ∈ Ioo a m, 0 < D * ((y - m) * f y) := by
    have := (hsign.filter_mono (nhdsWithin_mono m fun y (hy : y ∈ Iio m) => ne_of_lt hy)).and
      (Ioo_mem_nhdsLT hm.1)
    obtain ⟨y, h1, h2⟩ := this.exists
    exact ⟨y, h2, h1⟩
  obtain ⟨yr, hyr, hyrD⟩ : ∃ y ∈ Ioo m b, 0 < D * ((y - m) * f y) := by
    have := (hsign.filter_mono (nhdsWithin_mono m fun y (hy : y ∈ Ioi m) => ne_of_gt hy)).and
      (Ioo_mem_nhdsGT hm.2)
    obtain ⟨y, h1, h2⟩ := this.exists
    exact ⟨y, h2, h1⟩
  have hopp : f yl * f yr < 0 := by
    have h := mul_pos hylD hyrD
    have h2 : (yl - m) * (yr - m) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.2 hyl.2) (sub_pos.2 hyr.1)
    have hDD : 0 < D * D := mul_self_pos.2 hD
    nlinarith [mul_neg_of_pos_of_neg hDD h2]
  obtain ⟨X, Y, hX1, hX2, hY1, hY2, hXY, hXm, hlow, hhigh, hXpt, honly',
      hXYAB⟩ :
      ∃ X Y : Piece G, X.lo ≤ a ∧ b ≤ X.hi ∧ Y.lo ≤ a ∧ b ≤ Y.hi ∧ X ≠ Y ∧
        X.point m 0 = Y.point m 0 ∧ (∀ y ∈ Ico a m, X.point y 0 < Y.point y 0) ∧
        (∀ y ∈ Ioc m b, Y.point y 0 < X.point y 0) ∧ X.point m ≠ Y.point m ∧
        (∀ r : Piece G, r.lo ≤ a → b ≤ r.hi → r ≠ X → r ≠ Y → r.point m 0 ≠ X.point m 0) ∧
        ∀ r : Piece G, r ≠ X → r ≠ Y → r ≠ A ∧ r ≠ B := by
    have hsides : ∀ P Q : Piece G, P ≠ Q → P.lo ≤ a → b ≤ P.hi → Q.lo ≤ a → b ≤ Q.hi →
        P.point yl 0 < Q.point yl 0 → Q.point yr 0 < P.point yr 0 →
        (∀ y ∈ Ico a m, P.point y 0 < Q.point y 0) ∧
          ∀ y ∈ Ioc m b, Q.point y 0 < P.point y 0 := by
      intro P Q hPQ hP1 hP2 hQ1 hQ2 hl hr
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have hsub : Icc a (max y yl) ⊆ Icc a b :=
          Icc_subset_Icc le_rfl (max_le (hy.2.le.trans hmI.2) (hyl.2.le.trans hmI.2))
        exact P.lt_of_ne Q (hsub.trans (hI P hP1 hP2)) (hsub.trans (hI Q hQ1 hQ2))
          (fun z hz => hne' P Q hPQ hP1 hP2 hQ1 hQ2 z (hsub hz)
            (hz.2.trans_lt (max_lt hy.2 hyl.2)).ne)
          ⟨hyl.1.le, le_max_right _ _⟩ hl ⟨hy.1, le_max_left _ _⟩
      · have hsub : Icc (min y yr) b ⊆ Icc a b :=
          Icc_subset_Icc (le_min (hmI.1.trans hy.1.le) (hmI.1.trans hyr.1.le)) le_rfl
        exact Q.lt_of_ne P (hsub.trans (hI Q hQ1 hQ2)) (hsub.trans (hI P hP1 hP2))
          (fun z hz => hne' Q P hPQ.symm hQ1 hQ2 hP1 hP2 z (hsub hz)
            ((lt_min hy.1 hyr.1).trans_le hz.1).ne')
          ⟨min_le_right _ _, hyr.2.le⟩ hr ⟨min_le_left _ _, hy.2⟩
    rcases lt_or_ge (f yl) 0 with h | h
    · have hr : 0 < f yr := by nlinarith
      obtain ⟨h1, h2⟩ := hsides A B hAB hA1 hA2 hB1 hB2 (sub_neg.1 h) (sub_pos.1 hr)
      exact ⟨A, B, hA1, hA2, hB1, hB2, hAB, hx, h1, h2, hpts, honly, fun r h3 h4 => ⟨h3, h4⟩⟩
    · have hl : 0 < f yl := h.lt_of_ne fun e => by rw [← e] at hopp; simp at hopp
      have hr : f yr < 0 := by nlinarith
      obtain ⟨h1, h2⟩ := hsides B A hAB.symm hB1 hB2 hA1 hA2 (sub_pos.1 hl) (sub_neg.1 hr)
      exact ⟨B, A, hB1, hB2, hA1, hA2, hAB.symm, hx.symm, h1, h2, hpts.symm,
        fun r r1 r2 r3 r4 => hx ▸ honly r r1 r2 r4 r3, fun r h3 h4 => ⟨h4, h3⟩⟩
  set S : Finset (Piece G) :=
    Finset.univ.filter fun r => r.lo ≤ a ∧ b ≤ r.hi ∧ r ≠ X ∧ r ≠ Y
  have hS : ∀ r, r ∈ S ↔ r.lo ≤ a ∧ b ≤ r.hi ∧ r ≠ X ∧ r ≠ Y := fun r => by simp [S]
  have hall : ∀ r : Piece G, r.lo ≤ b → a ≤ r.hi →
      r ∈ S ∨ r ∈ ({X, Y} : Set (Piece G)) := by
    intro r h1 h2
    obtain ⟨r1, r2⟩ := hspan r h1 h2
    by_cases h : r = X ∨ r = Y
    · exact .inr (by simpa using h)
    · push Not at h
      exact .inl ((hS r).2 ⟨r1, r2, h.1, h.2⟩)
  have hkey : ∀ r ∈ S, ∀ Z ∈ ({X, Y} : Set (Piece G)), ∀ y ∈ Icc a b,
      r.point y 0 ≠ Z.point y 0 := by
    intro r hr Z hZ y hy
    obtain ⟨r1, r2, rX, rY⟩ := (hS r).1 hr
    rcases eq_or_ne y m with rfl | hym
    · have := honly' r r1 r2 rX rY
      rcases hZ with rfl | hZ
      · exact this
      · rw [mem_singleton_iff] at hZ
        subst hZ
        rw [← hXm]
        exact this
    · rcases hZ with rfl | hZ
      · exact hne' r Z rX r1 r2 hX1 hX2 y hy hym
      · rw [mem_singleton_iff] at hZ
        subst hZ
        exact hne' r Z rY r1 r2 hY1 hY2 y hy hym
  have hZI : ∀ Z ∈ ({X, Y} : Set (Piece G)), Z.lo ≤ a ∧ b ≤ Z.hi ∧
      Z.point m 0 = X.point m 0 := by
    intro Z hZ
    rcases hZ with rfl | hZ
    · exact ⟨hX1, hX2, rfl⟩
    · rw [mem_singleton_iff] at hZ
      subst hZ
      exact ⟨hY1, hY2, hXm.symm⟩
  set L := S.filter fun r => r.point m 0 < X.point m 0
  set R := S.filter fun r => X.point m 0 < r.point m 0
  have hLR : ∀ r, r ∈ S → r ∈ L ∨ r ∈ R := fun r hr => by
    obtain ⟨r1, r2, rX, rY⟩ := (hS r).1 hr
    rcases lt_or_gt_of_ne (honly' r r1 r2 rX rY) with h | h
    exacts [.inl (Finset.mem_filter.2 ⟨hr, h⟩), .inr (Finset.mem_filter.2 ⟨hr, h⟩)]
  have hsideL : ∀ r ∈ L, ∀ Z ∈ ({X, Y} : Set (Piece G)), ∀ y ∈ Icc a b,
      r.point y 0 < Z.point y 0 := by
    intro r hr Z hZ y hy
    obtain ⟨hrS, hlt⟩ := Finset.mem_filter.1 hr
    obtain ⟨r1, r2, -⟩ := (hS r).1 hrS
    obtain ⟨z1, z2, z3⟩ := hZI Z hZ
    exact r.lt_of_ne Z (hI r r1 r2) (hI Z z1 z2) (hkey r hrS Z hZ) hmI (z3 ▸ hlt) hy
  have hsideR : ∀ r ∈ R, ∀ Z ∈ ({X, Y} : Set (Piece G)), ∀ y ∈ Icc a b,
      Z.point y 0 < r.point y 0 := by
    intro r hr Z hZ y hy
    obtain ⟨hrS, hlt⟩ := Finset.mem_filter.1 hr
    obtain ⟨r1, r2, -⟩ := (hS r).1 hrS
    obtain ⟨z1, z2, z3⟩ := hZI Z hZ
    exact Z.lt_of_ne r (hI Z z1 z2) (hI r r1 r2) (fun v hv => (hkey r hrS Z hZ v hv).symm) hmI
      (z3 ▸ hlt) hy
  have hband : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p 1 ∉ Icc a b := fun c p hp hy =>
    (hnc _ hy).2 c (coupon_height_mem hflat c hp)
  have hinS : ∀ r, r ∈ L ∨ r ∈ R → r ∈ S := fun r hr =>
    hr.elim (fun h => (Finset.mem_filter.1 h).1) fun h => (Finset.mem_filter.1 h).1
  have hZpoint : ∀ Z ∈ ({X, Y} : Set (Piece G)), ∀ y ∈ Icc a b,
      Z.point y ∈ pieceSet ({X, Y} : Set (Piece G)) a b := fun Z hZ y hy => by
    obtain ⟨z1, z2, -⟩ := hZI Z hZ
    have h1 := Z.point_one (hI Z z1 z2 hy)
    exact ⟨Z, hZ, by rw [h1]; exact ⟨max_le hy.1 (z1.trans hy.1), le_min hy.2 (hy.2.trans z2)⟩,
      by rw [h1]⟩
  refine exists_slice hG hleft hfin (hm.1.trans hm.2)
    (hnc a (left_mem_Icc.2 (hm.1.trans hm.2).le)).1
    (hnc b (right_mem_Icc.2 (hm.1.trans hm.2).le)).1 L R {X, Y} ∅
    (SlicedTangle.Generator.crossing X.ending Y.ending (decide (Y.point m 2 < X.point m 2)))
    (fun r hr => ⟨((hS r).1 (hinS r hr)).1, ((hS r).1 (hinS r hr)).2.1⟩)
    (fun r h1 h2 => (hall r h1 h2).elim (fun h => (hLR r h).imp_right .inl) fun h => .inr (.inr h))
    ?_ ?_ (by simp) (fun c _ => hband c) ?_ ?_ ?_ ?_ ?_
  · intro r r' hr hr' hne y hy
    obtain ⟨r1, r2, -⟩ := (hS r).1 (hinS r hr)
    obtain ⟨s1, s2, -⟩ := (hS r').1 (hinS r' hr')
    rcases eq_or_ne y m with rfl | hym
    · intro e
      obtain ⟨-, -, rX, rY⟩ := (hS r).1 (hinS r hr)
      exact (hpair r r' r1 r2 s1 s2 hne e).elim (hXYAB r rX rY).1 (hXYAB r rX rY).2
    · exact hne' r r' hne r1 r2 s1 s2 y hy hym
  · intro r hr r' hr' y hy
    obtain ⟨hrS, hlt⟩ := Finset.mem_filter.1 hr
    obtain ⟨hrS', hlt'⟩ := Finset.mem_filter.1 hr'
    exact (hsideL r hr X (by simp) y hy).trans (hsideR r' hr' X (by simp) y hy)
  · intro r hr z hz
    rcases hz with ⟨Z, hZ, hzy, e⟩ | hz
    · have := hsideL r hr Z hZ (z 1)
        ⟨(le_max_left _ _).trans hzy.1, hzy.2.trans (min_le_left _ _)⟩
      rwa [e] at this
    · simp at hz
  · intro r hr z hz
    rcases hz with ⟨Z, hZ, hzy, e⟩ | hz
    · have := hsideR r hr Z hZ (z 1)
        ⟨(le_max_left _ _).trans hzy.1, hzy.2.trans (min_le_left _ _)⟩
      rwa [e] at this
    · simp at hz
  · intro U hU hc
    refine ⟨by rw [hc]; simp, ![X.point, Y.point], m, hm,
      ⟨Fin.forall_fin_two.2 ⟨X.continuousOn_point.mono (hI X hX1 hX2),
        Y.continuousOn_point.mono (hI Y hY1 hY2)⟩,
      Fin.forall_fin_two.2 ⟨fun y hy => X.point_one (hI X hX1 hX2 hy),
        fun y hy => Y.point_one (hI Y hY1 hY2 hy)⟩, ?_, fun d hd => ?_⟩, hlow, hhigh, hXm, ?_⟩
    · rw [restrict_ribbonSet, hU]
      ext z
      simp only [mem_iUnion, Fin.exists_fin_two, mem_image, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · rintro ⟨Z, hZ, hzy, e⟩
        have hy : z 1 ∈ Icc a b := ⟨(le_max_left _ _).trans hzy.1, hzy.2.trans (min_le_left _ _)⟩
        rcases hZ with rfl | hZ
        · exact .inl ⟨z 1, hy, e⟩
        · rw [mem_singleton_iff] at hZ
          subst hZ
          exact .inr ⟨z 1, hy, e⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        exacts [hZpoint X (by simp) y hy, hZpoint Y (by simp) y hy]
    · refine ⟨isFramedLeft_of_mem_ribbons G hleft hd.1, Fin.forall_fin_two.2
        ⟨fun y hy e => ?_, fun y hy e => ?_⟩⟩
      exacts [X.label_of_mem_Ioo hd.1 ⟨hX1.trans_lt hy.1, hy.2.trans_le hX2⟩ e,
        Y.label_of_mem_Ioo hd.1 ⟨hY1.trans_lt hy.1, hy.2.trans_le hY2⟩ e]
    · have hz : X.point m 2 ≠ Y.point m 2 := fun h => hXpt (by
        ext j
        fin_cases j
        exacts [hXm, (X.point_one (hI X hX1 hX2 hmI)).trans (Y.point_one (hI Y hY1 hY2 hmI)).symm,
          h])
      rcases lt_or_gt_of_ne hz with h | h
      · rw [decide_eq_false h.not_gt]
        exact h
      · rw [decide_eq_true h]
        exact h
  · have hy := left_mem_Icc.2 (hm.1.trans hm.2).le
    exact hasEnds_pair X Y hy (hI X hX1 hX2 hy) (hI Y hY1 hY2 hy) (hnc a hy).1
      (hlow a ⟨le_rfl, hm.1⟩)
  · have hy := right_mem_Icc.2 (hm.1.trans hm.2).le
    rw [pair_comm]
    exact hasEnds_pair Y X hy (hI Y hY1 hY2 hy) (hI X hX1 hX2 hy) (hnc b hy).1
      (hhigh b ⟨hm.2, le_rfl⟩)

end Canon.Skein.RibbonTangle

end
