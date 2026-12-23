import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlanarEnds
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepEnds

/-!
# Squeezing the surroundings of coupons

When no strand runs over the middle of a coupon, squeezes inside thin boxes that meet only the
planar ends of their own coupons make all coupons sit in clear rectangles. When the rest of the
projection is generic, squeezes of heights inside these rectangles make the whole projection
generic.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- A point with a velocity that fits an end at the coupon `c`: at its depth, not level, parallel
to the plane of the drawing and inside the width. -/
def IsEndJet (G : Tangle κ Coupon) (c : Fin G.numCoupons) (x v : Space) : Prop :=
  x 2 = couponCentre G c 2 ∧ v 1 ≠ 0 ∧ v 2 = 0 ∧
    |x 0 - couponCentre G c 0| < halfSides G c 0

/-- Near a coupon the strands are its own planar ends. -/
lemma HasFlatCoupons.eventually_isEndJet (hflat : HasFlatCoupons G) (hplane : HasPlanarEnds G)
    (c : Fin G.numCoupons) {x : Space} (hx : x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1) :
    ∀ᶠ y in 𝓝 x, ∀ e, ∀ t ∈ G.domain e, G.curve e t = y →
      IsEndJet G c (G.curve e t) (speed G e t) := by
  refine eventually_forall_strand fun e t ht he => ?_
  obtain ⟨i, b, p, rfl, rfl, hp⟩ := exists_endpoint_of_mem_coupon G ht (he ▸ hx)
  obtain ⟨hz, hw, hv, -⟩ := hflat.end_data hp
  obtain ⟨η, hη, hη'⟩ := hplane i b fun ⟨k, hk⟩ => by rw [hp] at hk; exact Sum.inl_ne_inr hk
  have hc := (contDiffOn_curve G (Sum.inr i)).continuousOn _ ht
  have hs := (continuousOn_speed G (Sum.inr i)) _ ht
  have e0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto _).comp hc
  have e1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto _).comp hs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hη),
    e0.eventually ((isOpen_lt (f := fun y : ℝ => |y - couponCentre G c 0|) (by fun_prop)
      continuous_const).mem_nhds hw), e1.eventually (isOpen_ne.mem_nhds hv)] with u hu hub hu0 hu1
  rw [Metric.mem_ball, Real.dist_eq] at hub
  refine ⟨(hη' u hu hub).trans hz, hu1, ?_, hu0⟩
  rw [speed_eq_derivWithin]
  have h : HasDerivWithinAt (fun w => G.curve (Sum.inr i) w 2)
      (derivWithin (G.curve (Sum.inr i)) (G.domain (Sum.inr i)) u 2) (G.domain (Sum.inr i)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt u
      (((contDiffOn_curve G (Sum.inr i)).differentiableOn (by simp) u hu).hasDerivWithinAt)
  have hconst : (fun w => G.curve (Sum.inr i) w 2) =ᶠ[𝓝[G.domain (Sum.inr i)] u]
      fun _ => couponCentre G c 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (f := fun w : ℝ => |w - ((b : ℕ) : ℝ)|) (by fun_prop) continuous_const).mem_nhds
        hub)] with w hw hwb
    exact (hη' w hw hwb).trans hz
  exact (uniqueDiffOn_domain G _ u hu).eq_deriv _ (h.congr_of_eventuallyEq_of_mem hconst.symm hu)
    (hasDerivWithinAt_const u _ _)

/-- Strands off the middles of the coupons are off squares about them. -/
lemma eventually_avoid (havoid : ∀ e, ∀ t ∈ G.domain e, ∀ c,
    ¬(G.curve e t 0 = couponCentre G c 0 ∧ G.curve e t 1 = couponCentre G c 1)) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ e, ∀ t ∈ G.domain e, ∀ c,
      ¬(|G.curve e t 0 - couponCentre G c 0| ≤ σ ∧ |G.curve e t 1 - couponCentre G c 1| ≤ σ) := by
  have key : ∀ e c, ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ t ∈ window G e, t ∈ window G e →
      ¬(|G.curve e t 0 - couponCentre G c 0| ≤ σ ∧ |G.curve e t 1 - couponCentre G c 1| ≤ σ) :=
    fun e c => (isCompact_window G e).eventually_forall_of_forall_eventually
      (P := fun σ t => t ∈ window G e → ¬(|G.curve e t 0 - couponCentre G c 0| ≤ σ ∧
        |G.curve e t 1 - couponCentre G c 1| ≤ σ)) fun t ht => by
      have htd := window_subset_domain G e ht
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, (i = 0 ∨ i = 1) ∧
          0 < |G.curve e t i - couponCentre G c i| := by
        by_contra h
        push Not at h
        exact havoid e t htd c ⟨sub_eq_zero.1 (abs_nonpos_iff.1 (h 0 (Or.inl rfl))),
          sub_eq_zero.1 (abs_nonpos_iff.1 (h 1 (Or.inr rfl)))⟩
      obtain ⟨hi, hpos⟩ := hi
      set d := |G.curve e t i - couponCentre G c i|
      have hcont : ContinuousWithinAt (fun u => |G.curve e u i - couponCentre G c i|)
          (G.domain e) t :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (contDiffOn_curve G e).continuousOn).sub continuousOn_const).abs) t htd
      obtain ⟨O, hO, htO, hOd⟩ := mem_nhdsWithin.1
        (hcont (isOpen_Ioi.mem_nhds (show d / 2 < d by linarith)))
      filter_upwards [(continuous_fst.tendsto ((0 : ℝ), t)).eventually
        (isOpen_Iio.mem_nhds (show (0 : ℝ) < d / 2 by linarith)),
        (continuous_snd.tendsto ((0 : ℝ), t)).eventually (hO.mem_nhds htO)]
        with z hz hz' hzw hle
      have := hOd ⟨hz', window_subset_domain G e hzw⟩
      simp only [mem_preimage, mem_Ioi] at this hz
      rcases hi with rfl | rfl
      · linarith [hle.1]
      · linarith [hle.2]
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun e => eventually_all.2 (key e))]
    with σ hσ e t ht c
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
  have := hσ e c _ (unit_subset_window G e hk') (unit_subset_window G e hk')
  rwa [apply_sub_shift (periodic_curve G) hk] at this

/-- A bound times a small positive number is small. -/
lemma eventually_mul_lt (K : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * K < d :=
  nhdsWithin_le_nhds ((isOpen_lt (f := fun l : ℝ => l * K) (by fun_prop) continuous_const).mem_nhds
    (show (0 : ℝ) * K < d by simpa using hd))

/-- Small shifts of the coupons bring their middles to different columns. -/
lemma exists_distinctColumns (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hplane : HasPlanarEnds G) (hsep : HasSeparatedCentres G)
    (havoid : ∀ e, ∀ t ∈ G.domain e, ∀ c,
      ¬(G.curve e t 0 = couponCentre G c 0 ∧ G.curve e t 1 = couponCentre G c 1)) :
    ∃ S : Tangle κ Coupon, RelIsotopic G S ∧ IsBoxed S δ ∧ HasFlatCoupons S ∧ HasPlanarEnds S ∧
      HasSeparatedCentres S ∧ (∀ e, ∀ t ∈ S.domain e, ∀ c,
        ¬(S.curve e t 0 = couponCentre S c 0 ∧ S.curve e t 1 = couponCentre S c 1)) ∧
      (Pairwise fun c c' => couponCentre S c 0 ≠ couponCentre S c' 0) ∧
      (IsLeftFramed G → IsLeftFramed S) := by
  obtain ⟨r, ⟨hbd, hbV, hjet⟩, hr⟩ := ((hflat.eventually_boxes hG
    fun c _ hx => hflat.eventually_isEndJet hplane c hx).and self_mem_nhdsWithin).exists
  obtain ⟨σ, hσ, hσ0⟩ := ((eventually_avoid havoid).and self_mem_nhdsWithin).exists
  obtain ⟨ε, ⟨hεd, hεK⟩, hε⟩ := (((eventually_all.2 fun c : Fin G.numCoupons =>
    eventually_all.2 fun c' : Fin G.numCoupons =>
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≠ c' → couponCentre G c 0 - ε ^ ((c : ℕ) + 1) * (r / 4) ≠
          couponCentre G c' 0 - ε ^ ((c' : ℕ) + 1) * (r / 4) from by
        rcases eq_or_ne c c' with rfl | hne
        · exact Eventually.of_forall fun _ h => absurd rfl h
        · exact (eventually_sub_pow_ne (ne_of_gt (div_pos hr four_pos)) (Nat.succ_ne_zero _)
            (fun h => hne (Fin.ext (Nat.succ_injective h)))).mono fun _ h _ => h)).and
    (eventually_all.2 fun c => eventually_mul_lt (halfSides G c 0 + 2 * r) (half_pos hσ0))).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have ht : ∀ c : Fin G.numCoupons, 0 ≤ ε ^ ((c : ℕ) + 1) ∧ ε ^ ((c : ℕ) + 1) < 1 := fun c =>
    ⟨pow_nonneg hε.1.le _, pow_lt_one₀ hε.1.le hε.2 (Nat.succ_ne_zero _)⟩
  obtain ⟨h, hh, hhp, hlin, hmove⟩ := exists_shift hflat hr hbd (show (0 : Fin 3) ≠ 2 by decide) ht
  have hh' : IsIsotopicToIdIn (𝓡 3) (betweenCollars δ) h := hh.mono (iUnion_subset hbV)
  have hmid : ∀ c, couponCentre G c ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1 := fun c =>
    (hflat.mem_coupon_iff c).2 fun i => by simpa using hflat.halfSides_nonneg c i
  have hmove' : ∀ x i, |h x i - x i| ≤ σ / 2 := fun x i => by
    by_cases hx : ∃ c, x ∈ couponBox G c r
    · obtain ⟨c, hc⟩ := hx
      refine (hmove c x hc i).trans (le_trans ?_ (hεK c).le)
      refine mul_le_mul_of_nonneg_right (pow_le_of_le_one hε.1.le hε.2.le (Nat.succ_ne_zero _)) ?_
      linarith [hflat.halfSides_nonneg c 0, show (0 : ℝ) < r from hr]
    · rw [hh.apply_of_notMem (by simpa using hx), sub_self, abs_zero]
      exact (half_pos hσ0).le
  have hy : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, h (G.coupon c q) 1 = G.coupon c q 1 := fun c q hq => by
    rw [hlin c _ ⟨q, hq, rfl⟩]
    simp
  have hI : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨moved G hh', hG.relIsotopic_moved hh', hG.moved hh', hflat.moved hh' fun c =>
    ⟨_, _, fun i => by split_ifs <;> linarith [(ht c).2], hlin c⟩, hplane.moved hh' hhp.depth,
    fun c c' hne => ?_, fun e t hte c hec => ?_, fun c c' hne he => ?_,
    fun hleft => hleft.moved hh' hhp fun e t hte => ?_⟩
  · obtain ⟨s1, s2, s3⟩ := hsep hne
    exact ⟨fun he => s1 ((hy c _ hI).symm.trans (he.trans (hy c' _ hI))),
      fun he => s2 ((hy c _ hI).symm.trans (he.trans
        (hy c' _ ⟨le_rfl, by norm_num, by norm_num⟩))),
      fun he => s3 ((hy c _ hI).symm.trans (he.trans
        (hy c' _ ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩)))⟩
  · rw [curve_moved (G := G) hh' e t, couponCentre_moved (G := G) hh' c] at hec
    have hk : ∀ i, h (G.curve e t) i = h (couponCentre G c) i →
        |G.curve e t i - couponCentre G c i| ≤ σ := fun i hi => by
      have h1 := abs_le.1 (hmove' (G.curve e t) i)
      have h2 := abs_le.1 (hmove' (couponCentre G c) i)
      rw [abs_le]
      constructor <;> linarith
    exact hσ e t hte c ⟨hk 0 hec.1, hk 1 hec.2⟩
  · refine hεd c c' hne ?_
    have : h (couponCentre G c) 0 = h (couponCentre G c') 0 := he
    rw [hlin c _ (hmid c), hlin c' _ (hmid c')] at this
    simpa using this
  · by_cases hx : ∃ c, G.curve e t ∈ couponBox G c r
    · obtain ⟨c, hc⟩ := hx
      exact Or.inl (hjet c _ hc e t hte rfl).2.2.1
    · exact Or.inr (hh.eventually_eq_self (by simpa using hx))

/-- Coupons with planar ends, at different heights and with no strand over their middles, are
brought into clear rectangles. -/
theorem exists_isClear (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hplane : HasPlanarEnds G)
    (hsep : HasSeparatedCentres G) (havoid : ∀ e, ∀ t ∈ G.domain e, ∀ c,
      ¬(G.curve e t 0 = couponCentre G c 0 ∧ G.curve e t 1 = couponCentre G c 1)) :
    ∃ G' δ' ρ τ, RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧ HasPlanarEnds G' ∧
      HasSeparatedCentres G' ∧ IsClear G' ρ τ ∧ (IsLeftFramed G → IsLeftFramed G') := by
  obtain ⟨S, hrel, hS, hSflat, hSplane, hSsep, hSavoid, hcol, hleft⟩ :=
    exists_distinctColumns hG hflat hplane hsep havoid
  set C := fun c => couponCentre S c
  set H := fun c => halfSides S c
  -- boxes that meet only the planar ends, with no other middle next to the sides
  obtain ⟨r, ⟨⟨hbd, hbV, hjet⟩, hside⟩, hr⟩ := (((hSflat.eventually_boxes hS
    fun c _ hx => hSflat.eventually_isEndJet hSplane c hx).and
      (eventually_all.2 fun c => eventually_all.2 fun c' =>
        (show ∀ᶠ r in 𝓝[>] (0 : ℝ), c ≠ c' →
            |C c' 1 - C c 1| < H c 1 ∨ H c 1 + 2 * r < |C c' 1 - C c 1| from by
          rcases lt_trichotomy |C c' 1 - C c 1| (H c 1) with hlt | he | hgt
          · exact Eventually.of_forall fun _ _ => Or.inl hlt
          · refine Eventually.of_forall fun _ hne => absurd he fun he => ?_
            obtain ⟨-, s2, s3⟩ := hSsep (Ne.symm hne)
            rcases (abs_eq (hSflat.halfSides_nonneg c 1)).1 he with h | h
            · refine s3 ?_
              rw [hSflat.coupon_apply c (p := ((0 : ℝ), (1 : ℝ)))
                ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩]
              simp [C] at h ⊢
              linarith
            · refine s2 ?_
              rw [hSflat.coupon_apply c (p := ((0 : ℝ), (0 : ℝ)))
                  ⟨le_rfl, by norm_num, by norm_num⟩]
              simp [C] at h ⊢
              linarith
          · filter_upwards [eventually_mul_lt 2 (show 0 < |C c' 1 - C c 1| - H c 1 by linarith)]
              with r hr _
            exact Or.inr (by linarith)))).and self_mem_nhdsWithin).exists
  obtain ⟨σ, hσ, hσ0⟩ := ((eventually_avoid hSavoid).and self_mem_nhdsWithin).exists
  -- the factor of the squeeze
  obtain ⟨l, ⟨⟨hl3, hlτ⟩, hlpair⟩, hl⟩ := ((((eventually_all.2 fun c =>
      eventually_mul_lt (3 * H c 0) hσ0).and (eventually_all.2 fun c =>
      eventually_mul_lt (H c 1 + r / 4)
        (lt_min hσ0 (half_pos hr : (0 : ℝ) < r / 2)))).and
    (eventually_all.2 fun c => eventually_all.2 fun c' =>
      (show ∀ᶠ l in 𝓝[>] (0 : ℝ), c ≠ c' →
          l * (H c 0 + 3 * H c' 0) < |C c 0 - C c' 0| ∧
            l * (H c 1 + r / 4 + (H c' 1 + r / 4)) < |C c 1 - C c' 1| from by
        rcases eq_or_ne c c' with rfl | hne
        · exact Eventually.of_forall fun _ h => absurd rfl h
        · exact ((eventually_mul_lt _ (abs_pos.2 (sub_ne_zero.2 (hcol hne)))).and
            (eventually_mul_lt _ (abs_pos.2 (sub_ne_zero.2 (hSsep hne).1)))).mono
              fun _ h _ => h))).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  set a := fun c i => H c i + r / 2
  set b := fun c i => H c i + r
  have hr' : (0 : ℝ) < r := hr
  have hab : ∀ c i, 0 ≤ a c i ∧ a c i < b c i := fun c i =>
    ⟨by have := hSflat.halfSides_nonneg c i; simp only [a, H]; linarith,
      by simp only [a, b]; linarith⟩
  have ht : 0 ≤ 1 - l ∧ 1 - l < 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  set gy := fun c => boxSqueeze 1 (C c) (a c) (b c) (1 - l)
  set gx := fun c => boxSqueeze 0 (C c) (a c) (b c) (1 - l)
  have hsub : ∀ c, {x : Space | ∀ i, |x i - C c i| ≤ b c i} ⊆ couponBox S c r := fun c x hx => hx
  have hiso : ∀ c, IsIsotopicToIdIn (𝓡 3) (couponBox S c r) (gx c ∘ gy c) := fun c =>
    (isIsotopicToIdIn_boxSqueeze (hab c) ht.1 ht.2 (hsub c)).comp
      (isIsotopicToIdIn_boxSqueeze (hab c) ht.1 ht.2 (hsub c))
  obtain ⟨h, hh, hhp, hhg⟩ := exists_combined_planeMap hiso (fun c =>
    (isPlaneMap_boxSqueeze (by decide) (hab c) ht.1 ht.2).comp
      (isPlaneMap_boxSqueeze (by decide) (hab c) ht.1 ht.2)) hbd
  have hh' : IsIsotopicToIdIn (𝓡 3) (betweenCollars δ) h := hh.mono (iUnion_subset hbV)
  -- inside the smaller boxes the map is linear
  have hinner : ∀ c x, (∀ i, |x i - C c i| ≤ a c i) → ∀ i,
      h x i = C c i + ![l, l, 1] i * (x i - C c i) := fun c x hx i => by
    rw [hhg c fun k => (hx k).trans (by simp only [a, H]; linarith)]
    have hy1 := boxSqueeze_apply_of_inner (j := 1) (t := 1 - l) (hab c) hx
    have hne : ∀ k : Fin 3, k ≠ 1 → gy c x k = x k := fun k hk => boxSqueeze_apply_ne hk x
    have hy : ∀ k, |gy c x k - C c k| ≤ a c k := fun k => by
      rcases eq_or_ne k 1 with rfl | hk
      · rw [show gy c x 1 = _ from hy1, add_sub_cancel_left, sub_sub_cancel, abs_mul,
          abs_of_pos hl.1]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hl.2.le) (hx 1)
      · rw [hne k hk]
        exact hx k
    rcases eq_or_ne i 0 with rfl | hi
    · rw [comp_apply, show gx c (gy c x) 0 = _ from boxSqueeze_apply_of_inner (j := 0) (hab c) hy,
        hne 0 (by decide)]
      simp
    rw [comp_apply, show gx c (gy c x) i = gy c x i from boxSqueeze_apply_ne hi _]
    rcases eq_or_ne i 1 with rfl | hi'
    · rw [show gy c x 1 = _ from hy1]
      simp
    · rw [hne i hi']
      fin_cases i <;> simp at hi hi' ⊢
  have hcoupon : ∀ c, ∀ x ∈ S.coupon c '' Icc (0 : ℝ × ℝ) 1, ∀ i,
      h x i = C c i + ![l, l, 1] i * (x i - C c i) := fun c x hx =>
    hinner c x fun i => ((hSflat.mem_coupon_iff c).1 hx i).trans (by simp only [a, H]; linarith)
  have hcentre : ∀ c, couponCentre (moved S hh') c = C c := fun c => by
    ext i
    show h (couponCentre S c) i = _
    rw [hcoupon c _ ((hSflat.mem_coupon_iff c).2 fun i => by
      simpa using hSflat.halfSides_nonneg c i)]
    simp [C]
  have hflat' : HasFlatCoupons (moved S hh') := hSflat.moved hh' fun c =>
    ⟨C c, ![l, l, 1], fun i => by fin_cases i <;> simp [hl.1], hcoupon c⟩
  refine ⟨moved S hh', δ, fun c : Fin S.numCoupons => l * (3 * H c 0),
    fun c : Fin S.numCoupons => l * (H c 1 + r / 4),
    hrel.trans (hS.relIsotopic_moved hh'), hS.moved hh', hflat', hSplane.moved hh' hhp.depth,
    fun c c' hne => ?_, ⟨fun c => ?_, fun c q hq => ?_, fun c c' hne => ?_,
      fun c e t hte hx hy => ?_⟩, fun h0 => (hleft h0).moved hh' hhp fun e t hte => ?_⟩
  · -- heights of middles and sides
    have hlt := (hlpair c c' hne).2
    have hc : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (moved S hh').coupon c' q 1 =
        C c' 1 + l * ((2 * q.2 - 1) * H c' 1) := fun q hq => by
      show h (S.coupon c' q) 1 = _
      rw [hcoupon c' _ ⟨q, hq, rfl⟩, hSflat.coupon_apply c' hq]
      simp only [C, H, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    have h1 : 0 ≤ l * (H c 1 + r / 4) :=
      mul_nonneg hl.1.le (add_nonneg (hSflat.halfSides_nonneg c 1) (by positivity))
    have h2 : 0 < l * (r / 4) := mul_pos hl.1 (by positivity)
    have h3 : 0 ≤ l * H c' 1 := mul_nonneg hl.1.le (hSflat.halfSides_nonneg c' 1)
    show couponCentre (moved S hh') c 1 ≠ couponCentre (moved S hh') c' 1 ∧
      couponCentre (moved S hh') c 1 ≠ (moved S hh').coupon c' (0, 0) 1 ∧
      couponCentre (moved S hh') c 1 ≠ (moved S hh').coupon c' (0, 1) 1
    rw [hcentre c, hcentre c', hc ((0 : ℝ), (0 : ℝ)) ⟨le_rfl, by norm_num, by norm_num⟩,
      hc ((0 : ℝ), (1 : ℝ)) ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩]
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩ <;>
    · simp at he
      rcases abs_cases (C c 1 - C c' 1) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at hlt <;> nlinarith
  · exact ⟨mul_pos hl.1 (mul_pos three_pos (hSflat.halfSides_pos c).1),
      mul_pos hl.1 (add_pos_of_nonneg_of_pos (hSflat.halfSides_nonneg c 1) (by positivity))⟩
  · rw [hflat'.coupon_apply c hq, hflat'.coupon_apply c hq,
      hSflat.halfSides_moved hh' c (hcoupon c), hSflat.halfSides_moved hh' c (hcoupon c)]
    obtain ⟨⟨q0, q1⟩, q2, q3⟩ := hq
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at q0 q1 q2 q3
    simp only [add_sub_cancel_left, abs_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_pos hl.1, H]
    rw [abs_of_nonneg (hSflat.halfSides_nonneg c 0), abs_of_nonneg (hSflat.halfSides_nonneg c 1)]
    have a0 : |2 * q.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have a1 : |2 * q.2 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have m0 := mul_pos hl.1 (hSflat.halfSides_pos c).1
    have m1 := mul_pos hl.1 (hSflat.halfSides_pos c).2.1
    have m2 := mul_pos hl.1 (show (0 : ℝ) < r / 4 by positivity)
    constructor <;> nlinarith
  · rw [hcentre c, hcentre c', ← mul_add]
    exact (hlpair c c' hne).2
  · rw [curve_moved (G := S) hh' e t, hcentre c] at hx hy
    rw [curve_moved (G := S) hh' e t, hcentre c, speed_moved (G := S) hh' e hte]
    set x := S.curve e t
    by_cases hbox : ∃ c', x ∈ couponBox S c' r
    swap
    · rw [hh.apply_of_notMem (by simpa using hbox)] at hx hy
      exact absurd ⟨hx.trans (hl3 c).le, hy.trans ((hlτ c).le.trans (min_le_left _ _))⟩
        (hσ e t hte c)
    obtain ⟨c', hb⟩ := hbox
    obtain ⟨hz, hv1, hv2, hw⟩ := hjet c' x hb e t hte rfl
    have hz' : |x 2 - C c' 2| ≤ a c' 2 := by
      rw [show x 2 = C c' 2 from hz, sub_self, abs_zero]
      exact (hab c' 2).1
    have hx0 : |x 0 - C c' 0| ≤ a c' 0 := hw.le.trans (by simp only [a, H]; linarith)
    have hgy : ∀ k : Fin 3, k ≠ 1 → gy c' x k = x k := fun k hk => boxSqueeze_apply_ne hk x
    have hgx : ∀ k : Fin 3, k ≠ 0 → gx c' (gy c' x) k = gy c' x k := fun k hk =>
      boxSqueeze_apply_ne hk _
    rw [hhg c' hb, comp_apply] at hx hy
    rw [hgx 1 (by decide)] at hy
    by_cases hcc : c' = c
    · subst hcc
      have hu : |x 1 - C c' 1| ≤ H c' 1 + r / 4 := by
        have h1 := (mul_abs_le_abs_boxSqueeze (j := 1) (p := C c') (a := a c') (b := b c')
          ht.1 x).trans hy
        rw [sub_sub_cancel] at h1
        exact le_of_mul_le_mul_left h1 hl.1
      have hin : ∀ i, |x i - C c' i| ≤ a c' i := fun i => by
        fin_cases i
        exacts [hx0, hu.trans (show H c' 1 + r / 4 ≤ H c' 1 + r / 2 by linarith), hz']
      refine ⟨?_, ?_, ?_⟩
      · rw [hhp.depth]
        exact hz
      · have hint : couponBox S c' r ∈ 𝓝 x := by
          have : ∀ i, ∀ᶠ y in 𝓝 x, |y i - C c' i| ≤ H c' i + r := fun i =>
            Filter.Eventually.mono ((isOpen_lt (f := fun y : Space => |y i - C c' i|)
              (g := fun _ => H c' i + r) (by fun_prop) continuous_const).mem_nhds
                (show |x i - C c' i| < H c' i + r from
                  (hin i).trans_lt (show H c' i + r / 2 < H c' i + r by linarith))) fun y hy =>
                    le_of_lt (show |y i - C c' i| < H c' i + r from hy)
          exact eventually_all.2 this
        have hd : ∀ j : Fin 3, Differentiable ℝ (boxSqueeze j (C c') (a c') (b c') (1 - l)) :=
          fun j => (contDiff_boxSqueeze.comp
            (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        rw [(eventuallyEq_of_mem hint (hhg c')).fderiv_eq, fderiv_comp x (hd 0 _) (hd 1 _),
          ContinuousLinearMap.comp_apply,
          fderiv_apply_of_forall_apply_eq (hd 0 _) (boxSqueeze_apply_ne (by decide)),
          fderiv_boxSqueeze_of_cutoff (hab c') fun i _ => hin i]
        exact mul_ne_zero (boxSqueeze_slope_pos (hab c') ht.1 ht.2 x).ne' hv1
      · rw [hinner c' x hin]
        simp only [Matrix.cons_val_zero, add_sub_cancel_left, abs_mul, abs_of_pos hl.1]
        calc l * |x 0 - C c' 0| < l * H c' 0 := mul_lt_mul_of_pos_left hw hl.1
          _ ≤ l * (3 * H c' 0) / 2 := by
            nlinarith [mul_nonneg hl.1.le (hSflat.halfSides_nonneg c' 0)]
    exfalso
    -- the image of an end of another coupon
    have hy' : |gy c' x 1 - C c' 1| ≤ |x 1 - C c' 1| := by
      simp only [gy, boxSqueeze_apply_self, add_sub_cancel_left]
      exact abs_squeezeFun_le (mul_nonneg ht.1 (boxCutoff_mem _).1)
        ((mul_le_of_le_one_right ht.1 (boxCutoff_mem _).2).trans ht.2.le) _
    have hτ : l * (H c 1 + r / 4) < r / 2 := (hlτ c).trans_le (min_le_right _ _)
    rcases hside c' c hcc with hlt | hgt
    · have hy1 : |gy c' x 1 - C c' 1| ≤ a c' 1 := by
        refine (abs_sub_le _ (C c 1) _).trans ?_
        simp only [a]
        linarith
      have hin : ∀ i, |gy c' x i - C c' i| ≤ a c' i := fun i => by
        fin_cases i
        · show |gy c' x 0 - C c' 0| ≤ _
          rw [hgy 0 (by decide)]
          exact hx0
        · exact hy1
        · show |gy c' x 2 - C c' 2| ≤ _
          rw [hgy 2 (by decide)]
          exact hz'
      rw [show gx c' (gy c' x) 0 = _ from boxSqueeze_apply_of_inner (j := 0) (hab c') hin,
        hgy 0 (by decide), sub_sub_cancel] at hx
      have h1 := (hlpair c' c hcc).1
      have h2 : |l * (x 0 - C c' 0)| ≤ l * H c' 0 := by
        rw [abs_mul, abs_of_pos hl.1]
        exact mul_le_mul_of_nonneg_left hw.le hl.1.le
      have h3 := abs_sub_le (C c' 0) (C c' 0 + l * (x 0 - C c' 0)) (C c 0)
      rw [sub_add_cancel_left, abs_neg] at h3
      linarith
    · have h1 : |x 1 - C c' 1| ≤ H c' 1 + r := hb 1
      have h3 := abs_sub_le (C c 1) (gy c' x 1) (C c' 1)
      rw [abs_sub_comm (C c 1) (gy c' x 1)] at h3
      linarith
  · by_cases hx : ∃ c, S.curve e t ∈ couponBox S c r
    · obtain ⟨c, hc⟩ := hx
      exact Or.inl (hjet c _ hc e t hte rfl).2.2.1
    · exact Or.inr (hh.eventually_eq_self (by simpa using hx))

/-- Off its parameters a strand has no velocity. -/
lemma speed_eq_zero_of_notMem (G : Tangle κ Coupon) {e : G.Strand} {t : ℝ}
    (ht : t ∉ G.domain e) : speed G e t = 0 := by
  rw [speed_eq_derivWithin]
  refine derivWithin_zero_of_notMem_closure ?_
  rcases e with i | i
  · exact absurd (mem_univ t) ht
  · rwa [show G.domain (Sum.inr i) = Icc 0 1 from rfl, closure_Icc]

/-- Squeezes of heights inside the clear rectangles make a projection that is generic away from
the coupons generic. -/
theorem exists_isGenericProjection {ρ τ : Fin G.numCoupons → ℝ} (hG : IsBoxed G δ)
    (hflat : HasFlatCoupons G) (hleft : IsLeftFramed G) (hclear : IsClear G ρ τ)
    (hgen : IsGenericStrands G) :
    ∃ G' δ', RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧ IsLeftFramed G' ∧
      IsGenericProjection G' := by
  set C := fun c => couponCentre G c
  set H := fun c => halfSides G c
  have hH : ∀ c i, 0 ≤ H c i := hflat.halfSides_nonneg
  -- the sides of the coupons
  have hsides : ∀ c, H c 0 < ρ c / 2 ∧ H c 1 < τ c ∧ -(1 - δ) < C c 1 - H c 1 ∧
      C c 1 + H c 1 < 1 - δ ∧ -1 < C c 0 - H c 0 ∧ C c 0 + H c 0 < 1 ∧ |C c 2| < 1 := fun c => by
    have h11 : ((1, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
      ⟨⟨by norm_num, by norm_num⟩, le_rfl, le_rfl⟩
    have h00 : ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
      ⟨le_rfl, by norm_num, by norm_num⟩
    obtain ⟨m1, m2⟩ := hclear.coupon_mem c _ h11
    obtain ⟨b1, b2⟩ := hG.coupon_mem c _ h11
    obtain ⟨b3, b4⟩ := hG.coupon_mem c _ h00
    have k : ∀ j, G.coupon c (1, 1) j = C c j + H c j ∧ G.coupon c (0, 0) j = C c j - H c j :=
      fun j => by
        have h2 := (hflat.halfSides_pos c).2.2
        rw [hflat.coupon_apply c h11, hflat.coupon_apply c h00]
        constructor <;> fin_cases j <;> simp [C, H, h2] <;> ring
    rw [(k 0).1, add_sub_cancel_left, abs_of_nonneg (hH c 0)] at m1
    rw [(k 1).1, add_sub_cancel_left, abs_of_nonneg (hH c 1)] at m2
    have u0 := abs_lt.1 (b1 0)
    have u1 := abs_lt.1 b2
    have l0 := abs_lt.1 (b3 0)
    have u2 := b1 2
    rw [(k 0).1] at u0
    rw [(k 1).1] at u1
    rw [(k 0).2] at l0
    rw [(k 2).1] at u2
    have l1 := (abs_lt.1 b4).1
    rw [(k 1).2] at l1
    rw [show H c 2 = 0 from (hflat.halfSides_pos c).2.2, add_zero] at u2
    exact ⟨m1, m2, l1, u1.2, l0.1, u0.2, u2⟩
  -- the rectangles inside the cube
  set τ' := fun c => (H c 1 + min (τ c) (min (C c 1 + 1 - δ) (1 - δ - C c 1))) / 2
  have hτ' : ∀ c, H c 1 < τ' c ∧ τ' c < τ c ∧ -(1 - δ) < C c 1 - τ' c ∧
      C c 1 + τ' c < 1 - δ :=
    fun c => by
      obtain ⟨-, h1, h2, h3, -⟩ := hsides c
      have m : H c 1 < min (τ c) (min (C c 1 + 1 - δ) (1 - δ - C c 1)) :=
        lt_min h1 (lt_min (by linarith) (by linarith))
      have m1 := min_le_left (τ c) (min (C c 1 + 1 - δ) (1 - δ - C c 1))
      have m2 := (min_le_right (τ c) (min (C c 1 + 1 - δ) (1 - δ - C c 1))).trans (min_le_left _ _)
      have m3 := (min_le_right (τ c) (min (C c 1 + 1 - δ) (1 - δ - C c 1))).trans (min_le_right _ _)
      simp only [τ']
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  set R : Fin G.numCoupons → Space → Prop := fun c x =>
    |x 0 - C c 0| ≤ ρ c ∧ |x 1 - C c 1| ≤ τ' c
  have hRopen : IsOpen {x : Space | ∀ c, ¬R c x} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun c => (((isClosed_le (f := fun x : Space => |x 0 - C c 0|)
      (by fun_prop) continuous_const).inter (isClosed_le (f := fun x : Space => |x 1 - C c 1|)
        (g := fun _ => τ' c) (by fun_prop) continuous_const))).isOpen_compl
  have huniq : ∀ c c' (x : Space), R c x → |x 1 - C c' 1| < τ c' → c = c' := fun c c' x h h' => by
    by_contra hne
    have := hclear.separated c c' hne
    have h3 := abs_sub_le (C c 1) (x 1) (C c' 1)
    rw [abs_sub_comm (C c 1) (x 1)] at h3
    linarith [h.2, (hτ' c).2.1]
  have hover : ∀ c e, ∀ t ∈ G.domain e, R c (G.curve e t) → G.curve e t 2 = C c 2 ∧
      speed G e t 1 ≠ 0 ∧ speed G e t 2 = 0 ∧ |G.curve e t 0 - C c 0| < ρ c / 2 ∧
      G.curve e t ∈ modelBox := fun c e t ht hR => by
    obtain ⟨o1, o2, o3⟩ := hclear.over c e t ht hR.1 (hR.2.trans (hτ' c).2.1.le)
    refine ⟨o1, o2, ?_, o3, ?_⟩
    · have hρ := (hclear.pos c).1
      have ho : IsOpen {x : Space | |x 0 - C c 0| < ρ c ∧ |x 1 - C c 1| < τ c} :=
        (isOpen_lt (f := fun x : Space => |x 0 - C c 0|) (by fun_prop) continuous_const).inter
          (isOpen_lt (f := fun x : Space => |x 1 - C c 1|) (g := fun _ => τ c) (by fun_prop)
            continuous_const)
      have hconst : (fun w => G.curve e w 2) =ᶠ[𝓝[G.domain e] t] fun _ => C c 2 := by
        filter_upwards [self_mem_nhdsWithin, (contDiffOn_curve G e).continuousOn t ht
          (ho.mem_nhds ⟨o3.trans (half_lt_self hρ), hR.2.trans_lt (hτ' c).2.1⟩)] with w hw hw'
        exact (hclear.over c e w hw hw'.1.le hw'.2.le).1
      have hd : HasDerivWithinAt (fun w => G.curve e w 2)
          (derivWithin (G.curve e) (G.domain e) t 2) (G.domain e) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
          (((contDiffOn_curve G e).differentiableOn (by simp) t ht).hasDerivWithinAt)
      rw [speed_eq_derivWithin]
      exact (uniqueDiffOn_domain G e t ht).eq_deriv _
        (hd.congr_of_eventuallyEq_of_mem hconst.symm ht) (hasDerivWithinAt_const t _ _)
    · obtain ⟨k0, -, k1, k2⟩ := hG.curve_mem e ht
      intro j
      fin_cases j
      exacts [k0, abs_lt.2 ⟨by simp; linarith [(abs_le.1 hR.2).1, (hτ' c).2.2.1, hG.pos],
        by simp; linarith [(abs_le.1 hR.2).2, (hτ' c).2.2.2, hG.pos]⟩, k2]
  -- an interval of the width that holds all strands over the rectangle and the coupon
  have hwidth : ∀ c, ∃ m a b : ℝ, 0 ≤ a ∧ a < b ∧
      (∀ y, |y - m| ≤ b → |y| < 1 ∧ |y - C c 0| < ρ c / 2) ∧ |C c 0 - m| + H c 0 ≤ a ∧
      ∀ e, ∀ t ∈ G.domain e, R c (G.curve e t) → |G.curve e t 0 - m| ≤ a := by
    intro c
    obtain ⟨h1, -, -, -, h2, h3, -⟩ := hsides c
    set A := max (-1) (C c 0 - ρ c / 2)
    set B := min 1 (C c 0 + ρ c / 2)
    set m := (A + B) / 2
    set w := (B - A) / 2
    have hA : A < C c 0 - H c 0 := max_lt h2 (by linarith)
    have hB : C c 0 + H c 0 < B := lt_min h3 (by linarith)
    have hin : ∀ y, |y - m| < w ↔ A < y ∧ y < B := fun y => by
      simp only [m, w, abs_lt]
      constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith
    have key : ∀ e, ∀ᶠ a in 𝓝[<] w, ∀ t ∈ window G e, R c (G.curve e t) →
        |G.curve e t 0 - m| ≤ a := fun e => by
      have hcl : IsClosed (window G e ∩ G.curve e ⁻¹' {x : Space | R c x}) :=
        ((contDiffOn_curve G e).continuousOn.mono
          (window_subset_domain G e)).preimage_isClosed_of_isClosed (isCompact_window G e).isClosed
          ((isClosed_le (f := fun x : Space => |x 0 - C c 0|) (by fun_prop) continuous_const).inter
            (isClosed_le (f := fun x : Space => |x 1 - C c 1|) (g := fun _ => τ' c) (by fun_prop)
              continuous_const))
      have hK := (isCompact_window G e).of_isClosed_subset hcl inter_subset_left
      obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le' (f := fun t => w - |G.curve e t 0 - m|) (a := 0)
        (continuousOn_const.sub
            ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          ((contDiffOn_curve G e).continuousOn.mono (inter_subset_left.trans
            (window_subset_domain G e)))).sub continuousOn_const).abs))
        fun t ⟨ht, hR⟩ => by
          obtain ⟨-, -, -, o3, o4⟩ := hover c e t (window_subset_domain G e ht) hR
          have u0 := abs_lt.1 (o4 0)
          have u1 := abs_lt.1 o3
          refine sub_pos.2 ((hin _).2 ⟨max_lt u0.1 ?_, lt_min u0.2 ?_⟩) <;> linarith
      filter_upwards [Ioo_mem_nhdsLT (show w - d < w by linarith)] with a ha t ht hR
      linarith [hd' t ⟨ht, hR⟩, ha.1]
    have h0 : |C c 0 - m| + H c 0 < w := by
      have u := hH c 0
      rcases abs_cases (C c 0 - m) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp only [m, w] <;>
        linarith
    obtain ⟨a, hka, ha, haw⟩ := ((eventually_all.2 key).and (Ioo_mem_nhdsLT h0)).exists
    refine ⟨m, a, (a + w) / 2, ((add_nonneg (abs_nonneg _) (hH c 0)).trans ha.le), by linarith,
      fun y hy => ?_, ha.le, fun e t ht hR => ?_⟩
    · obtain ⟨u, v⟩ := (hin y).1 (hy.trans_lt (by linarith))
      have := le_max_left (-1) (C c 0 - ρ c / 2)
      have := le_max_right (-1) (C c 0 - ρ c / 2)
      have := min_le_left 1 (C c 0 + ρ c / 2)
      have := min_le_right 1 (C c 0 + ρ c / 2)
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
      have := hka e _ (unit_subset_window G e hk')
      rw [apply_sub_shift (periodic_curve G) hk] at this
      exact this hR
  choose m wa wb hwa hwab hwin hwC hwR using hwidth
  -- the heights to be missed
  set E : Set ℝ := (fun a : G.Strand × ℝ => G.curve a.1 a.2 1) '' {a | IsCriticalPoint G a} ∪
    (fun p : (G.Strand × ℝ) × (G.Strand × ℝ) => G.curve p.1.1 p.1.2 1) ''
      {p | IsDoublePoint G p.1 p.2}
  have hE : E.Finite := (hgen.finite_critical.image _).union (hgen.finite_double.image _)
  have hEC : ∀ y ∈ E, ∀ c, y ≠ C c 1 := by
    rintro y (⟨a, ha, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) c
    exacts [hgen.critical_ne_centre a c ha, hgen.double_ne_centre a b c hab]
  obtain ⟨l, hlE, hl⟩ := (((Set.Finite.eventually_all hE).2 fun y hy =>
    eventually_all.2 fun c => eventually_mul_lt (H c 1)
      (abs_pos.2 (sub_ne_zero.2 (hEC y hy c)))).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have ht : 0 ≤ 1 - l ∧ 1 - l < 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  set z := fun c => (1 - |C c 2|) / 4
  set P := fun c => (!₂[m c, C c 1, C c 2] : Space)
  set a := fun c => ![wa c, H c 1, z c]
  set b := fun c => ![wb c, τ' c, 2 * z c]
  have hz0 : ∀ c, 0 < z c := fun c => by
    have := (hsides c).2.2.2.2.2.2
    simp only [z]; linarith
  have hab : ∀ c i, 0 ≤ a c i ∧ a c i < b c i := fun c i => by
    fin_cases i <;> simp [a, b]
    exacts [⟨hwa c, hwab c⟩, ⟨hH c 1, (hτ' c).1⟩, ⟨(hz0 c).le, by linarith [hz0 c]⟩]
  set U := fun c => {x : Space | x ∈ betweenCollars δ ∧ |x 1 - C c 1| < τ c}
  have hUo : ∀ c, IsOpen (U c) := fun c => (isOpen_betweenCollars δ).inter
    (isOpen_lt (f := fun x : Space => |x 1 - C c 1|) (g := fun _ => τ c) (by fun_prop)
      continuous_const)
  have hbox : ∀ c (x : Space), (∀ i, |x i - P c i| ≤ b c i) → x ∈ U c ∧ R c x := fun c x hx => by
    have h0 : |x 0 - m c| ≤ wb c := by simpa [P, b] using hx 0
    have h1 : |x 1 - C c 1| ≤ τ' c := by simpa [P, b] using hx 1
    have h2 : |x 2 - C c 2| ≤ 2 * z c := by simpa [P, b] using hx 2
    obtain ⟨k1, k2⟩ := hwin c _ h0
    obtain ⟨e1, e2⟩ := abs_le.1 h1
    obtain ⟨-, t2, t3, t4⟩ := hτ' c
    refine ⟨⟨⟨fun i => ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩, h1.trans_lt t2⟩, ?_, h1⟩
    · fin_cases i
      · exact k1
      · exact abs_lt.2 ⟨by simp; linarith [hG.pos], by simp; linarith [hG.pos]⟩
      · show |x 2| < 1
        have := abs_sub_abs_le_abs_sub (x 2) (C c 2)
        have := hz0 c
        simp only [z] at h2 this ⊢
        linarith
    · exact k2.le.trans (half_le_self (hclear.pos c).1.le)
  set g := fun c => boxSqueeze 1 (P c) (a c) (b c) (1 - l)
  have hUd : Pairwise fun c c' => Disjoint (U c) (U c') := fun c c' hne =>
    disjoint_left.2 fun x hx hx' => by
      have := hclear.separated c c' hne
      have h3 := abs_sub_le (C c 1) (x 1) (C c' 1)
      rw [abs_sub_comm (C c 1) (x 1)] at h3
      linarith [hx.2, hx'.2]
  obtain ⟨h, hh, hhp, hhg⟩ := exists_combined_planeMap (g := g)
    (fun c => isIsotopicToIdIn_boxSqueeze (hab c) ht.1 ht.2 fun x hx => (hbox c x hx).1)
    (fun c => isPlaneMap_boxSqueeze (by decide) (hab c) ht.1 ht.2) hUd
  have hh' : IsIsotopicToIdIn (𝓡 3) (betweenCollars δ) h :=
    hh.mono (iUnion_subset fun c => fun x hx => hx.1)
  have hout : ∀ x, (∀ c, ¬R c x) → h =ᶠ[𝓝 x] id := fun x hx => by
    by_cases hU : ∃ c, x ∈ U c
    · obtain ⟨c, hc⟩ := hU
      obtain ⟨i, hi⟩ : ∃ i, b c i < |x i - P c i| := by
        by_contra hne
        push Not at hne
        exact hx c (hbox c x hne).2
      filter_upwards [(hUo c).mem_nhds hc, (isOpen_lt continuous_const
        (show Continuous fun y : Space => |y i - P c i| by fun_prop)).mem_nhds hi] with y hy hy'
      rw [hhg c hy]
      exact boxSqueeze_eq_self (hab c) (le_of_lt hy')
    · exact hh.eventually_eq_self (by simpa using hU)
  -- the squeeze over the rectangles
  set σ := fun c => squeezeFun (H c 1) (τ' c) (1 - l)
  have hsmono : ∀ c, StrictMono (σ c) := fun c =>
    strictMono_squeezeFun (hH c 1) (hτ' c).1 ht.1 ht.2
  have hinR : ∀ c e, ∀ t ∈ G.domain e, R c (G.curve e t) →
      h (G.curve e t) 0 = G.curve e t 0 ∧
      h (G.curve e t) 1 = C c 1 + σ c (G.curve e t 1 - C c 1) ∧
      R c (h (G.curve e t)) ∧
      fderiv ℝ h (G.curve e t) (speed G e t) 1 ≠ 0 := fun c e t hte hR => by
    obtain ⟨hz2, hv1, -, -, hcube⟩ := hover c e t hte hR
    set x := G.curve e t
    have hU : x ∈ U c := ⟨⟨hcube, abs_lt.2 ⟨by linarith [(abs_le.1 hR.2).1, (hτ' c).2.2.1],
        by linarith [(abs_le.1 hR.2).2, (hτ' c).2.2.2]⟩⟩,
      hR.2.trans_lt (hτ' c).2.1⟩
    have hcut : ∀ i ≠ (1 : Fin 3), |x i - P c i| ≤ a c i := fun i hi => by
      fin_cases i
      · simpa [P, a] using hwR c e t hte hR
      · exact absurd rfl hi
      · simpa [P, a, hz2] using (hz0 c).le
    have h0 : h x 0 = x 0 := by rw [hhg c hU]; exact boxSqueeze_apply_ne (by decide) x
    have h1 : h x 1 = C c 1 + σ c (x 1 - C c 1) := by
      rw [hhg c hU, boxSqueeze_apply_self,
        boxCutoff_eq_one (hab c) fun i hi => by simpa using hcut i hi]
      simp [P, a, b, σ]
    refine ⟨h0, h1, ⟨h0 ▸ hR.1, ?_⟩, ?_⟩
    · rw [h1, add_sub_cancel_left]
      exact (abs_squeezeFun_le ht.1 ht.2.le _).trans hR.2
    · rw [(eventuallyEq_of_mem ((hUo c).mem_nhds hU) (hhg c)).fderiv_eq,
        fderiv_boxSqueeze_of_cutoff (hab c) hcut]
      exact mul_ne_zero (boxSqueeze_slope_pos (hab c) ht.1 ht.2 x).ne' hv1
  have hfix : ∀ e t, (∀ c, ¬R c (G.curve e t)) → h (G.curve e t) = G.curve e t ∧
      (t ∈ G.domain e → speed (moved G hh') e t = speed G e t) := fun e t hR =>
    ⟨(hout _ hR).eq_of_nhds, fun hte => by
      rw [speed_moved (G := G) hh' e hte, (hout _ hR).fderiv_eq, fderiv_id]
      rfl⟩
  have hback : ∀ c e, ∀ t ∈ G.domain e, R c (h (G.curve e t)) → R c (G.curve e t) :=
    fun c e t hte hR => by
      by_cases hx : ∃ c', R c' (G.curve e t)
      · obtain ⟨c', hc'⟩ := hx
        obtain rfl : c = c' := huniq c c' _ hR ((hinR c' e t hte hc').2.2.1.2.trans_lt (hτ' c').2.1)
        exact hc'
      · rwa [(hfix e t (by simpa using hx)).1] at hR
  have hcrit : ∀ x : G.Strand × ℝ, IsCriticalPoint (moved G hh') x →
      IsCriticalPoint G x ∧ (∀ c, ¬R c (G.curve x.1 x.2)) := fun x hx => by
    have hd := paramSet_subset G x.1 hx.1
    have hnot : ∀ c, ¬R c (G.curve x.1 x.2) := fun c hR => by
      have h2 : speed (moved G hh') x.1 x.2 1 = 0 := hx.2
      rw [speed_moved (G := G) hh' x.1 hd] at h2
      exact (hinR c x.1 x.2 hd hR).2.2.2 h2
    refine ⟨⟨hx.1, ?_⟩, hnot⟩
    rw [← (hfix x.1 x.2 hnot).2 hd]
    exact hx.2
  have hdouble : ∀ x y : G.Strand × ℝ, IsDoublePoint (moved G hh') x y →
      IsDoublePoint G x y ∧ (∀ c, ¬R c (G.curve x.1 x.2)) ∧ ∀ c, ¬R c (G.curve y.1 y.2) := by
    rintro x y ⟨hx, hy, hne, e0, e1⟩
    rw [curve_moved (G := G) hh' x.1 x.2, curve_moved (G := G) hh' y.1 y.2] at e0 e1
    have hxd := paramSet_subset G x.1 hx
    have hyd := paramSet_subset G y.1 hy
    have hboth : ∀ c, ¬(R c (G.curve x.1 x.2) ∧ R c (G.curve y.1 y.2)) := fun c hc => by
      obtain ⟨x0, x1, -, -⟩ := hinR c x.1 x.2 hxd hc.1
      obtain ⟨y0, y1, -, -⟩ := hinR c y.1 y.2 hyd hc.2
      rw [x0, y0] at e0
      rw [x1, y1] at e1
      have e1' := (hsmono c).injective (add_left_cancel e1)
      have e2 : G.curve x.1 x.2 2 = G.curve y.1 y.2 2 :=
        (hover c x.1 x.2 hxd hc.1).1.trans (hover c y.1 y.2 hyd hc.2).1.symm
      refine hne ((fun h => Prod.ext h.1 h.2) (curve_injOn G hx hy ?_))
      ext i
      fin_cases i
      exacts [e0, by simpa using e1', e2]
    have hnot : (∀ c, ¬R c (G.curve x.1 x.2)) ∧ ∀ c, ¬R c (G.curve y.1 y.2) := by
      refine ⟨fun c hR => hboth c ⟨hR, hback c y.1 y.2 hyd ?_⟩,
        fun c hR => hboth c ⟨hback c x.1 x.2 hxd ?_, hR⟩⟩
      · have := (hinR c x.1 x.2 hxd hR).2.2.1
        exact ⟨e0 ▸ this.1, e1 ▸ this.2⟩
      · have := (hinR c y.1 y.2 hyd hR).2.2.1
        exact ⟨e0.symm ▸ this.1, e1.symm ▸ this.2⟩
    rw [(hfix x.1 x.2 hnot.1).1, (hfix y.1 y.2 hnot.2).1] at e0 e1
    exact ⟨⟨hx, hy, hne, e0, e1⟩, hnot⟩
  have hcurve : ∀ x : G.Strand × ℝ, (∀ c, ¬R c (G.curve x.1 x.2)) →
      (moved G hh').curve x.1 x.2 = G.curve x.1 x.2 := fun x hx => by
    rw [curve_moved (G := G) hh' x.1 x.2, (hfix x.1 x.2 hx).1]
  -- the new coupons
  have hlin : ∀ c, ∀ x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1, ∀ i,
      h x i = C c i + ![1, l, 1] i * (x i - C c i) := fun c x hx i => by
    have hm := (hflat.mem_coupon_iff c).1 hx
    have hin : ∀ j, |x j - P c j| ≤ a c j := fun j => by
      fin_cases j
      · show |x 0 - m c| ≤ wa c
        exact (abs_sub_le _ (C c 0) _).trans (by linarith [hm 0, hwC c])
      · simpa [P, a] using hm 1
      · simpa [P, a] using (hm 2).trans ((hflat.halfSides_pos c).2.2.le.trans (hz0 c).le)
    rw [hhg c (hbox c x fun j => (hin j).trans (hab c j).2.le).1]
    fin_cases i
    · simp [g, boxSqueeze_apply_ne (show (0 : Fin 3) ≠ 1 by decide)]
    · simp [g, boxSqueeze_apply_of_inner (hab c) hin, P]
    · simp [g, boxSqueeze_apply_ne (show (2 : Fin 3) ≠ 1 by decide)]
  have hflat' : HasFlatCoupons (moved G hh') := hflat.moved hh' fun c =>
    ⟨C c, ![1, l, 1], fun i => by fin_cases i <;> simp [hl.1], hlin c⟩
  have hnewC : ∀ c : Fin G.numCoupons, ∀ i, couponCentre (moved G hh') c i = C c i := fun c i => by
    show h (couponCentre G c) i = _
    rw [hlin c _ ((hflat.mem_coupon_iff c).2 fun j => by simpa using hH c j)]
    simp [C]
  have hband : ∀ (c : Fin G.numCoupons) (y : ℝ), y ∈ couponBand (moved G hh') c →
      |y - C c 1| ≤ l * H c 1 := fun c y hy => by
    obtain ⟨h1, h2⟩ := hy
    rw [hflat'.coupon_apply c (p := ((0 : ℝ), (0 : ℝ))) ⟨le_rfl, by norm_num, by norm_num⟩,
      hflat.halfSides_moved hh' c (hlin c), hnewC c] at h1
    rw [hflat'.coupon_apply c (p := ((0 : ℝ), (1 : ℝ)))
        ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩,
      hflat.halfSides_moved hh' c (hlin c), hnewC c] at h2
    simp at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hband' : ∀ (c : Fin G.numCoupons) (y : ℝ), y ∈ couponBand (moved G hh') c →
      |y - C c 1| ≤ τ' c := fun c y hy =>
    (hband c y hy).trans ((mul_le_of_le_one_left (hH c 1) hl.2.le).trans (hτ' c).1.le)
  have hleft' : IsLeftFramed (moved G hh') := hleft.moved hh' hhp fun e t hte => by
    by_cases hR : ∃ c, R c (G.curve e t)
    · obtain ⟨c, hc⟩ := hR
      exact Or.inl (hover c e t hte hc).2.2.1
    · exact Or.inr (hout _ (by simpa using hR))
  refine ⟨moved G hh', δ, hG.relIsotopic_moved hh', hG.moved hh', hflat', hleft', ?_⟩
  refine
    { regular := hleft'.isRegularProjection
      finite_critical := hgen.finite_critical.subset fun x hx => (hcrit x hx).1
      finite_double := hgen.finite_double.subset fun p hp => (hdouble p.1 p.2 hp).1
      extremum := fun x hx => ?_
      transversal := fun x y hxy => ?_
      critical_ne := fun x x' hx hx' hne => ?_
      double_ne := fun x y x' y' hxy hxy' he => ?_
      critical_ne_double := fun x x' y' hx hxy' => ?_
      critical_notMem_band := fun x c hx => ?_
      double_notMem_band := fun x y c hxy => ?_
      band_disjoint := fun c c' hne => disjoint_left.2 fun y hy hy' => ?_
      coupon_free := fun e t hte c hx hy => ?_ }
  · obtain ⟨hcr, hnot⟩ := hcrit x hx
    obtain ⟨ε, hε, hprod⟩ := hgen.extremum x hcr
    obtain ⟨O, hO, hxO, hOn⟩ := mem_nhdsWithin.1 ((contDiffOn_curve G x.1).continuousOn _
      (paramSet_subset G x.1 hcr.1) (hRopen.mem_nhds hnot))
    obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 hO _ hxO
    refine ⟨min ε η, lt_min hε hη, fun u hu => ?_⟩
    have h := hprod u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
    have hd : ∀ v, |v - x.2| < η → speed G x.1 v 1 ≠ 0 →
        speed (moved G hh') x.1 v = speed G x.1 v := fun v hv hne => by
      have hvd : v ∈ G.domain x.1 := by
        by_contra hv'
        exact hne (by rw [speed_eq_zero_of_notMem G hv']; rfl)
      exact (hfix x.1 v (hOn ⟨hηO (by rwa [Metric.mem_ball, Real.dist_eq]), hvd⟩)).2 hvd
    have huη : u < η := hu.2.trans_le (min_le_right _ _)
    rw [hd (x.2 - u) (by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hu.1])
      (fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h),
      hd (x.2 + u) (by rwa [add_sub_cancel_left, abs_of_pos hu.1])
      (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)]
    exact h
  · obtain ⟨hd, nx, ny⟩ := hdouble x y hxy
    rw [(hfix x.1 x.2 nx).2 (paramSet_subset G x.1 hd.1),
      (hfix y.1 y.2 ny).2 (paramSet_subset G y.1 hd.2.1)]
    exact hgen.transversal x y hd
  · rw [hcurve x (hcrit x hx).2, hcurve x' (hcrit x' hx').2]
    exact hgen.critical_ne x x' (hcrit x hx).1 (hcrit x' hx').1 hne
  · rw [hcurve x (hdouble x y hxy).2.1, hcurve x' (hdouble x' y' hxy').2.1] at he
    exact hgen.double_ne x y x' y' (hdouble x y hxy).1 (hdouble x' y' hxy').1 he
  · rw [hcurve x (hcrit x hx).2, hcurve x' (hdouble x' y' hxy').2.1]
    exact hgen.critical_ne_double x x' y' (hcrit x hx).1 (hdouble x' y' hxy').1
  · rw [hcurve x (hcrit x hx).2]
    intro hm
    exact absurd (hband c _ hm) (not_le.2 (hlE _ (Or.inl ⟨x, (hcrit x hx).1, rfl⟩) c))
  · rw [hcurve x (hdouble x y hxy).2.1]
    intro hm
    exact absurd (hband c _ hm) (not_le.2 (hlE _ (Or.inr ⟨(x, y), (hdouble x y hxy).1, rfl⟩) c))
  · have := hclear.separated c c' hne
    have h1 := hband' c y hy
    have h2 := hband' c' y hy'
    have h3 := abs_sub_le (C c 1) y (C c' 1)
    rw [abs_sub_comm (C c 1) y] at h3
    linarith [(hτ' c).2.1, (hτ' c').2.1]
  · have hted := paramSet_subset G e hte
    have h1 := hband' c _ hy
    rw [curve_moved (G := G) hh' e t] at hx h1
    obtain ⟨hx1, hx2⟩ := hx
    rw [hflat'.coupon_apply c (p := ((0 : ℝ), (0 : ℝ))) ⟨le_rfl, by norm_num, by norm_num⟩,
      hflat.halfSides_moved hh' c (hlin c), hnewC c] at hx1
    rw [hflat'.coupon_apply c (p := ((1 : ℝ), (0 : ℝ)))
        ⟨⟨by norm_num, le_rfl⟩, le_rfl, by norm_num⟩,
      hflat.halfSides_moved hh' c (hlin c), hnewC c] at hx2
    simp at hx1 hx2
    have h0 : |h (G.curve e t) 0 - C c 0| ≤ H c 0 := abs_le.2 ⟨by linarith, by linarith⟩
    have hR : R c (G.curve e t) := hback c e t hted
      ⟨h0.trans (by linarith [(hsides c).1, (hclear.pos c).1]), h1⟩
    refine (hflat'.mem_coupon_iff c).2 fun i => ?_
    rw [hflat.halfSides_moved hh' c (hlin c), hnewC c, curve_moved (G := G) hh' e t]
    fin_cases i
    · simpa [H] using h0
    · have h2 := hband c _ hy
      rw [curve_moved (G := G) hh' e t] at h2
      simpa [H] using h2
    · simp [hhp.depth, (hover c e t hted hR).1, (hflat.halfSides_pos c).2.2]

end Canon.Skein.RibbonTangle
