import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClearCoupons
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FlatCoupons
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlaneMaps
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Stability

/-!
# Planar ends at coupons

A flat coupon is the rectangle given by its middle and half sides, and the arcs at it leave
straight up or down. So a small change of the depth makes every arc planar near its coupons, and
small squeezes of heights bring the middles of the coupons to different heights.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- Half the sides of a flat coupon, and zero in depth. -/
def halfSides (G : Tangle κ Coupon) (c : Fin G.numCoupons) : Fin 3 → ℝ :=
  ![(G.coupon c (1, 0) 0 - G.coupon c (0, 0) 0) / 2,
    (G.coupon c (0, 1) 1 - G.coupon c (0, 0) 1) / 2, 0]

/-- The box about a coupon at distance `r`. -/
def couponBox (G : Tangle κ Coupon) (c : Fin G.numCoupons) (r : ℝ) : Set Space :=
  {x | ∀ i, |x i - couponCentre G c i| ≤ halfSides G c i + r}

/-- The points of a flat coupon by its middle and half sides. -/
lemma HasFlatCoupons.coupon_apply (hflat : HasFlatCoupons G) (c : Fin G.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (i : Fin 3) :
    G.coupon c p i =
      couponCentre G c i + halfSides G c i * ![2 * p.1 - 1, 2 * p.2 - 1, 0] i := by
  obtain ⟨q, r, h, -, -, hq⟩ := hflat c
  rw [couponCentre, halfSides, hq p hp, hq _ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
    hq (1, 0) ⟨⟨by norm_num, le_rfl⟩, le_rfl, by norm_num⟩,
    hq (0, 0) ⟨le_rfl, by norm_num, by norm_num⟩,
    hq (0, 1) ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩]
  fin_cases i <;> simp [RibbonExamples.flatCoupon_apply] <;> ring

/-- The half sides of a flat coupon are positive. -/
lemma HasFlatCoupons.halfSides_pos (hflat : HasFlatCoupons G) (c : Fin G.numCoupons) :
    0 < halfSides G c 0 ∧ 0 < halfSides G c 1 ∧ halfSides G c 2 = 0 := by
  obtain ⟨q, r, h, hr, hh, hq⟩ := hflat c
  simp only [halfSides, hq (1, 0) ⟨⟨by norm_num, le_rfl⟩, le_rfl, by norm_num⟩,
    hq (0, 0) ⟨le_rfl, by norm_num, by norm_num⟩,
    hq (0, 1) ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩]
  refine ⟨?_, ?_, by simp⟩ <;> simp [RibbonExamples.flatCoupon_apply] <;> linarith

/-- The half sides of a flat coupon are not negative. -/
lemma HasFlatCoupons.halfSides_nonneg (hflat : HasFlatCoupons G) (c : Fin G.numCoupons)
    (i : Fin 3) : 0 ≤ halfSides G c i := by
  obtain ⟨h0, h1, h2⟩ := hflat.halfSides_pos c
  fin_cases i
  exacts [h0.le, h1.le, h2.ge]

/-- A flat coupon is a rectangle about its middle. -/
lemma HasFlatCoupons.mem_coupon_iff (hflat : HasFlatCoupons G) (c : Fin G.numCoupons) {x : Space} :
    x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1 ↔
      ∀ i, |x i - couponCentre G c i| ≤ halfSides G c i := by
  obtain ⟨h0, h1, h2⟩ := hflat.halfSides_pos c
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    rw [hflat.coupon_apply c hp, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (hflat.halfSides_nonneg c i)]
    refine mul_le_of_le_one_right (hflat.halfSides_nonneg c i) ?_
    obtain ⟨⟨a, b⟩, a', b'⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a b a' b'
    fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
  · intro h
    set u := fun i => (x i - couponCentre G c i) / halfSides G c i
    have hu : ∀ i, |u i| ≤ 1 := fun i => by
      rw [abs_div, abs_of_nonneg (hflat.halfSides_nonneg c i)]
      exact div_le_one_of_le₀ (h i) (hflat.halfSides_nonneg c i)
    have hp : ((1 + u 0) / 2, (1 + u 1) / 2) ∈ Icc (0 : ℝ × ℝ) 1 := by
      have a := abs_le.1 (hu 0)
      have b := abs_le.1 (hu 1)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
    refine ⟨_, hp, ?_⟩
    ext i
    rw [hflat.coupon_apply c hp]
    fin_cases i
    · simp [u]; field_simp; ring
    · simp [u]; field_simp; ring
    · have := h 2
      rw [h2, abs_nonpos_iff, sub_eq_zero] at this
      simpa using this.symm

/-- Near a set that holds near the coupon there is a box about the coupon. -/
lemma HasFlatCoupons.eventually_forall_couponBox (hflat : HasFlatCoupons G)
    (c : Fin G.numCoupons) {P : Space → Prop}
    (hP : ∀ x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1, ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ couponBox G c r, P x := by
  have hK : IsCompact (couponBox G c 1) := by
    rw [show couponBox G c 1 = (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
        univ.pi fun i => Icc (couponCentre G c i - (halfSides G c i + 1))
          (couponCentre G c i + (halfSides G c i + 1)) by
      ext x
      simp only [mem_preimage, mem_univ_pi, mem_Icc]
      show (∀ i, |x i - couponCentre G c i| ≤ halfSides G c i + 1) ↔ ∀ i,
        couponCentre G c i - (halfSides G c i + 1) ≤ x i ∧
          x i ≤ couponCentre G c i + (halfSides G c i + 1)
      refine forall_congr' fun i => ?_
      rw [abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]]
    exact (Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun _ => isCompact_Icc)
  have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun r x => x ∈ couponBox G c r → P x) fun x _ => by
      by_cases hx : x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1
      · exact ((continuous_snd.tendsto ((0 : ℝ), x)).eventually (hP x hx)).mono fun _ h _ => h
      · rw [hflat.mem_coupon_iff, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        filter_upwards [(isOpen_lt (f := fun q : ℝ × Space => halfSides G c i + q.1)
          (g := fun q => |q.2 i - couponCentre G c i|) (by fun_prop) (by fun_prop)).mem_nhds
            (x := ((0 : ℝ), x)) (show halfSides G c i + 0 < |x i - couponCentre G c i| by
              rw [add_zero]; exact not_le.1 hi)] with q hq hmem
        exact absurd (hmem i) (not_le.2 hq)
  filter_upwards [nhdsWithin_le_nhds h, Ioc_mem_nhdsGT one_pos] with r hr hr1 x hx
  exact hr x (fun i => (hx i).trans (by linarith [hr1.2])) hx

/-- A point of a strand on a coupon is an attached end. -/
lemma exists_endpoint_of_mem_coupon (G : Tangle κ Coupon) {e : G.Strand} {t : ℝ}
    (ht : t ∈ G.domain e) {c : Fin G.numCoupons}
    (hm : G.curve e t ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1) :
    ∃ i b p, e = Sum.inr i ∧ t = ((b : Fin 2) : ℕ) ∧ G.endpoint (i, b) = Sum.inl ⟨c, p⟩ := by
  rcases e with i | i
  · exact absurd hm (G.loop_notMem_coupon i t c)
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases (show t ∈ Icc (0 : ℝ) 1 from ht).1.eq_or_lt with h | h
    · exact ⟨0, by simp [← h]⟩
    rcases (show t ∈ Icc (0 : ℝ) 1 from ht).2.eq_or_lt with h' | h'
    · exact ⟨1, by simp [h']⟩
    · exact absurd hm (G.edge_notMem_coupon i t ⟨h, h'⟩ c)
  subst hb
  rcases hq : G.endpoint (i, b) with ⟨c', p⟩ | k
  · obtain ⟨x, hx, hxe⟩ := hm
    obtain rfl : c = c' := congrArg Prod.fst (G.injOn_coupon (x₁ := (c, x)) hx
      (x₂ := (c', (G.label c').portPoint p)) (CouponLabel.portPoint_mem _ p)
      (hxe.trans (G.attached i b c' p hq).2.2.1))
    exact ⟨i, b, p, rfl, rfl, hq⟩
  · exact absurd hm (G.end_notMem_coupon i b k hq c)

/-- An arc leaves a flat coupon straight up or down, inside its width. -/
lemma HasFlatCoupons.end_data (hflat : HasFlatCoupons G) {i : Fin G.numEdges} {b : Fin 2}
    {c : Fin G.numCoupons} {p : (G.label c).Port} (h : G.endpoint (i, b) = Sum.inl ⟨c, p⟩) :
    G.curve (Sum.inr i) ((b : ℕ) : ℝ) 2 = couponCentre G c 2 ∧
      |G.curve (Sum.inr i) ((b : ℕ) : ℝ) 0 - couponCentre G c 0| < halfSides G c 0 ∧
      speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 ≠ 0 ∧ speed G (Sum.inr i) ((b : ℕ) : ℝ) 2 = 0 := by
  obtain ⟨-, -, hpt, a, e, ha, -, hvel, -⟩ := G.attached i b c p h
  obtain ⟨q, r, k, -, hk, hq⟩ := hflat c
  have hP : (G.label c).portPoint p ∈ Icc (0 : ℝ × ℝ) 1 := CouponLabel.portPoint_mem _ p
  have hv : speed G (Sum.inr i) ((b : ℕ) : ℝ) =
      a • ((r * (0 : ℝ)) • EuclideanSpace.single 0 1 +
        (k * (1 : ℝ)) • (EuclideanSpace.single 1 1 : Space)) := by
    rw [← differential_coupon_of_flat hq hP ((0 : ℝ), (1 : ℝ))]
    exact hvel
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  have hx : ∀ j, G.curve (Sum.inr i) ((b : ℕ) : ℝ) j = couponCentre G c j + halfSides G c j *
      ![2 * ((G.label c).portPoint p).1 - 1, 2 * ((G.label c).portPoint p).2 - 1, 0] j := fun j =>
          by
    show (G.edge i _).proj j = _
    rw [hpt, hflat.coupon_apply c hP]
  have hin : |2 * ((G.label c).portPoint p).1 - 1| < 1 := by
    rcases p with j | j <;>
    · simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr]
      have hj : ((j : ℕ) : ℝ) + 1 < _ :=
        add_lt_add_left (Nat.cast_lt.2 j.isLt) (1 : ℝ)
      have h1 := (div_lt_one (by positivity)).2 hj
      have h0 := div_pos (show (0 : ℝ) < ((j : ℕ) : ℝ) + 1 by positivity)
        (lt_trans (by positivity) hj)
      rw [abs_lt]
      constructor <;> linarith
  refine ⟨by rw [hx]; simp, ?_, by rw [hv]; simp [ha0, hk.ne'], by rw [hv]; simp⟩
  rw [hx, add_sub_cancel_left, abs_mul, abs_of_nonneg (hflat.halfSides_nonneg c 0)]
  exact mul_lt_of_lt_one_right (hflat.halfSides_pos c).1 (by simpa using hin)

/-- A property of points and velocities that holds near the passages of the strands through a
point holds for all strand points near it. -/
lemma eventually_forall_strand {Q : Space → Space → Prop} {x : Space}
    (h : ∀ e, ∀ t ∈ G.domain e, G.curve e t = x →
      ∀ᶠ s in 𝓝[G.domain e] t, Q (G.curve e s) (speed G e s)) :
    ∀ᶠ y in 𝓝 x, ∀ e, ∀ t ∈ G.domain e, G.curve e t = y → Q (G.curve e t) (speed G e t) := by
  have key : ∀ e, ∀ᶠ y in 𝓝 x, ∀ t ∈ window G e,
      t ∈ window G e → G.curve e t = y → Q (G.curve e t) (speed G e t) := fun e =>
    (isCompact_window G e).eventually_forall_of_forall_eventually
      (P := fun y t => t ∈ window G e → G.curve e t = y → Q (G.curve e t) (speed G e t))
      fun t ht => by
        have htd := window_subset_domain G e ht
        by_cases hx : G.curve e t = x
        · obtain ⟨O, hO, htO, hQ⟩ := mem_nhdsWithin.1 (h e t htd hx)
          filter_upwards [(continuous_snd.tendsto (x, t)).eventually (hO.mem_nhds htO)] with z hz
            hzw _
          exact hQ ⟨hz, window_subset_domain G e hzw⟩
        · obtain ⟨U, V, hU, hV, hxU, htV, hUV⟩ := t2_separation (Ne.symm hx)
          obtain ⟨O, hO, htO, hOV⟩ := mem_nhdsWithin.1
            ((contDiffOn_curve G e).continuousOn t htd (hV.mem_nhds htV))
          filter_upwards [(continuous_fst.tendsto (x, t)).eventually (hU.mem_nhds hxU),
            (continuous_snd.tendsto (x, t)).eventually (hO.mem_nhds htO)] with z hz hz' hzw he
          exact absurd (hOV ⟨hz', window_subset_domain G e hzw⟩)
            (fun h' => disjoint_left.1 hUV hz (he ▸ h'))
  filter_upwards [eventually_all.2 key] with y hy e t ht he
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
  have := hy e _ (unit_subset_window G e hk') (unit_subset_window G e hk')
  rw [apply_sub_shift (periodic_curve G) hk, apply_sub_shift (periodic_speed G) hk] at this
  exact this he

section Moved

variable {U : Set Space} {g : Space → Space} (hg : IsIsotopicToIdIn (𝓡 3) U g)

/-- The middle of a moved coupon. -/
lemma couponCentre_moved (c : Fin G.numCoupons) :
    couponCentre (moved G hg) c = g (couponCentre G c) := rfl

/-- Where a map rescales the coordinates on each coupon the moved coupons are flat. -/
lemma HasFlatCoupons.moved (hflat : HasFlatCoupons G)
    (hlin : ∀ c, ∃ (m : Space) (k : Fin 3 → ℝ), (∀ i, 0 < k i) ∧
      ∀ x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1, ∀ i, g x i = m i + k i * (x i - couponCentre G c i)) :
    HasFlatCoupons (RibbonTangle.moved G hg) := by
  intro c
  obtain ⟨m, k, hk, hgx⟩ := hlin c
  obtain ⟨h0, h1, h2⟩ := hflat.halfSides_pos c
  refine ⟨!₂[m 0 - k 0 * halfSides G c 0, m 1 - k 1 * halfSides G c 1, m 2],
    2 * (k 0 * halfSides G c 0), 2 * (k 1 * halfSides G c 1), by have := hk 0; positivity,
    by have := hk 1; positivity, fun p hp => ?_⟩
  ext i
  show g (G.coupon c p) i = _
  rw [hgx _ ⟨p, hp, rfl⟩, hflat.coupon_apply c hp, RibbonExamples.flatCoupon_apply]
  fin_cases i <;> simp [h2] <;> ring

/-- The rescaling of the half sides of moved coupons. -/
lemma HasFlatCoupons.halfSides_moved (hflat : HasFlatCoupons G) (c : Fin G.numCoupons) {m : Space}
    {k : Fin 3 → ℝ}
    (hgx : ∀ x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1, ∀ i,
      g x i = m i + k i * (x i - couponCentre G c i)) (i : Fin 3) :
    halfSides (RibbonTangle.moved G hg) c i = k i * halfSides G c i := by
  have h : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ j, (RibbonTangle.moved G hg).coupon c p j =
      m j + k j * (halfSides G c j * ![2 * p.1 - 1, 2 * p.2 - 1, 0] j) := fun p hp j => by
    show g (G.coupon c p) j = _
    rw [hgx _ ⟨p, hp, rfl⟩, hflat.coupon_apply c hp, add_sub_cancel_left]
  show ![((RibbonTangle.moved G hg).coupon c (1, 0) 0 -
      (RibbonTangle.moved G hg).coupon c (0, 0) 0) / 2,
    ((RibbonTangle.moved G hg).coupon c (0, 1) 1 -
      (RibbonTangle.moved G hg).coupon c (0, 0) 1) / 2, 0] i = _
  rw [h (1, 0) ⟨⟨by norm_num, le_rfl⟩, le_rfl,
      by norm_num⟩, h (0, 0) ⟨le_rfl, by norm_num, by norm_num⟩,
    h (0, 0) ⟨le_rfl, by norm_num, by norm_num⟩ 1,
    h (0, 1) ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩]
  fin_cases i <;> simp [(hflat.halfSides_pos c).2.2] <;> ring

end Moved

/-- Small boxes about the coupons of a boxed tangle are disjoint, between the collars and inside any
neighbourhoods of the coupons. -/
lemma HasFlatCoupons.eventually_boxes (hflat : HasFlatCoupons G) (hG : IsBoxed G δ)
    {P : Fin G.numCoupons → Space → Prop}
    (hP : ∀ c, ∀ x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1, ∀ᶠ y in 𝓝 x, P c y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (Pairwise fun c c' => Disjoint (couponBox G c r) (couponBox G c' r)) ∧
      (∀ c, couponBox G c r ⊆ betweenCollars δ) ∧ ∀ c, ∀ x ∈ couponBox G c r, P c x := by
  obtain ⟨W, hWo, hKW, hWV, hWd⟩ := exists_disjoint_nhds
    (K := fun c => G.coupon c '' Icc (0 : ℝ × ℝ) 1)
    (fun c => isCompact_Icc.image (G.smooth_coupon c).continuous) (fun c c' hne =>
      disjoint_left.2 (by
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
        exact hne (congrArg Prod.fst (G.injOn_coupon (x₁ := (c', q)) hq (x₂ := (c, p)) hp h)).symm))
    (isOpen_betweenCollars δ) fun c => image_subset_iff.2 fun p hp => hG.coupon_mem c p hp
  filter_upwards [eventually_all.2 fun c => hflat.eventually_forall_couponBox c
    (P := fun x => x ∈ W c ∧ P c x) fun x hx =>
      (Filter.Eventually.and ((hWo c).mem_nhds (hKW c hx)) (hP c x hx))] with r hr
  exact ⟨fun c c' hne => (hWd hne).mono (fun x hx => (hr c x hx).1) fun x hx => (hr c' x hx).1,
    fun c x hx => hWV c (hr c x hx).1, fun c x hx => (hr c x hx).2⟩

/-- Squeezes towards one side move the middle of every coupon along an axis of the plane, by
small amounts if the squeezes are small, and nothing outside small boxes about the coupons. -/
theorem exists_shift (hflat : HasFlatCoupons G) {r : ℝ} (hr : 0 < r)
    (hd : Pairwise fun c c' => Disjoint (couponBox G c r) (couponBox G c' r)) {j : Fin 3}
    (hj : j ≠ 2) {t : Fin G.numCoupons → ℝ} (ht : ∀ c, 0 ≤ t c ∧ t c < 1) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) (⋃ c, couponBox G c r) h ∧ IsPlaneMap h ∧
      (∀ c, ∀ x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1, ∀ i, h x i =
        (couponCentre G c - (t c * (r / 4)) • (EuclideanSpace.single j 1 : Space)) i +
          (if i = j then 1 - t c else 1) * (x i - couponCentre G c i)) ∧
      ∀ c, ∀ x ∈ couponBox G c r, ∀ i, |h x i - x i| ≤ t c * (halfSides G c j + 2 * r) := by
  set s := r / 4
  have hs : 0 < s := div_pos hr four_pos
  set a := fun c i => halfSides G c i + s
  set b := fun c i => halfSides G c i + 2 * s
  set P := fun c => couponCentre G c - s • (EuclideanSpace.single j 1 : Space)
  set g := fun c => boxSqueeze j (P c) (a c) (b c) (t c)
  have hab : ∀ c i, 0 ≤ a c i ∧ a c i < b c i := fun c i =>
    ⟨add_nonneg (hflat.halfSides_nonneg c i) hs.le, by simp only [a, b]; linarith⟩
  have hP : ∀ c (x : Space) i, |(x i - P c i) - (x i - couponCentre G c i)| ≤ s := fun c x i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [P, abs_of_pos hs]
    · simp [P, hij, hs.le]
  have hiso : ∀ c, IsIsotopicToIdIn (𝓡 3) (couponBox G c r) (g c) := fun c =>
    isIsotopicToIdIn_boxSqueeze (hab c) (ht c).1 (ht c).2 fun x hx i => by
      have h1 := abs_le.1 (hx i)
      have h2 := abs_le.1 (hP c x i)
      rw [abs_le]
      simp only [b, s] at h1 h2
      constructor <;> linarith
  obtain ⟨h, hh, hplane, hhg⟩ := exists_combined_planeMap hiso
    (fun c => isPlaneMap_boxSqueeze hj (hab c) (ht c).1 (ht c).2) hd
  refine ⟨h, hh, hplane, fun c x hx i => ?_, fun c x hx i => ?_⟩
  · have hbox : x ∈ couponBox G c r := fun k =>
      ((hflat.mem_coupon_iff c).1 hx k).trans (by linarith)
    rw [hhg c hbox]
    rcases eq_or_ne i j with rfl | hij
    · have hx' : ∀ k, |x k - P c k| ≤ a c k := fun k => by
        have h1 := abs_le.1 ((hflat.mem_coupon_iff c).1 hx k)
        have h2 := abs_le.1 (hP c x k)
        rw [abs_le]
        simp only [a]
        constructor <;> linarith
      simp [g, boxSqueeze_apply_of_inner (hab c) hx', P]
      ring
    · simp [g, boxSqueeze_apply_ne hij, hij]
  · rw [hhg c hx]
    rcases eq_or_ne i j with rfl | hij
    · have h1 := abs_le.1 (hx i)
      have h2 := abs_le.1 (hP c x i)
      have hu : |x i - P c i| ≤ halfSides G c i + 2 * r := by
        rw [abs_le]
        simp only [s] at h2
        constructor <;> linarith
      set χ := boxCutoff i (a c) (b c) (x - P c)
      set χ' := evenCutoff (a c i) (b c i) (x i - P c i)
      have hm := boxCutoff_mem (j := i) (a := a c) (b := b c) (x - P c)
      have he := evenCutoff_mem (a c i) (b c i) (x i - P c i)
      rw [show g c x i - x i = -((t c * χ * χ') * (x i - P c i)) by
        simp only [g, boxSqueeze_apply_self, squeezeFun, χ, χ']
        ring, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (ht c).1 hm.1) he.1)]
      refine mul_le_mul ?_ hu (abs_nonneg _) (ht c).1
      calc t c * χ * χ' ≤ t c * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hm.2 (ht c).1)
            he.2 he.1 (by linarith [(ht c).1])
        _ = t c := by ring
    · rw [show g c x i = x i from boxSqueeze_apply_ne hij x, sub_self, abs_zero]
      exact mul_nonneg (ht c).1 (by linarith [hflat.halfSides_nonneg c j])

/-- Two terms in distinct powers, one of them not zero, differ near zero on the positive side. -/
lemma eventually_sub_pow_ne {A B s K : ℝ} (hs : s ≠ 0) {m n : ℕ} (hm : m ≠ 0) (hmn : m ≠ n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), A - ε ^ m * s ≠ B - ε ^ n * K := by
  let P : Polynomial ℝ := Polynomial.C (A - B) - Polynomial.C s * Polynomial.X ^ m +
    Polynomial.C K * Polynomial.X ^ n
  have hP : P ≠ 0 := fun h => by
    have h1 := congrArg (fun Q => Polynomial.coeff Q m) h
    simp [P, Polynomial.coeff_C, Polynomial.coeff_X_pow, hmn, hm, hs] at h1
  filter_upwards [nhdsWithin_mono 0 (fun x (hx : x ∈ Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0))
    (nhdsNE_le_cofinite (0 : ℝ) (Polynomial.finite_setOfPred_isRoot hP).compl_mem_cofinite)]
    with ε hε he
  refine hε (show P.IsRoot ε from ?_)
  simp [P, Polynomial.IsRoot]
  linarith

/-- Small squeezes of heights bring the middles of flat coupons away from the heights of the middles
and sides of the others. -/
theorem exists_separatedCentres (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) :
    ∃ G', RelIsotopic G G' ∧ IsBoxed G' δ ∧ HasFlatCoupons G' ∧ HasSeparatedCentres G' := by
  obtain ⟨r, ⟨hbd, hbV, -⟩, hr⟩ := ((hflat.eventually_boxes hG (P := fun _ _ => True)
    fun _ _ _ => Eventually.of_forall fun _ => trivial).and self_mem_nhdsWithin).exists
  set s := r / 4
  have hs : 0 < s := div_pos hr four_pos
  -- shifts that separate the middles
  obtain ⟨ε, hεd, hε⟩ := ((eventually_all.2 fun c : Fin G.numCoupons =>
    eventually_all.2 fun c' : Fin G.numCoupons => eventually_all.2 fun k : Fin 3 =>
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≠ c' →
          couponCentre G c 1 - ε ^ ((c : ℕ) + 1) * s ≠
            couponCentre G c' 1 + ![0, -1, 1] k * halfSides G c' 1 -
              ε ^ ((c' : ℕ) + 1) * (s + ![0, -1, 1] k * halfSides G c' 1) from by
        rcases eq_or_ne c c' with rfl | hne
        · exact Eventually.of_forall fun _ h => absurd rfl h
        · exact (eventually_sub_pow_ne hs.ne' (Nat.succ_ne_zero _)
            (fun h => hne (Fin.ext (Nat.succ_injective h)))).mono fun _ h _ => h)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have ht : ∀ c : Fin G.numCoupons, 0 ≤ ε ^ ((c : ℕ) + 1) ∧ ε ^ ((c : ℕ) + 1) < 1 := fun c =>
    ⟨pow_nonneg hε.1.le _, pow_lt_one₀ hε.1.le hε.2 (Nat.succ_ne_zero _)⟩
  obtain ⟨h, hh, -, hlin, -⟩ := exists_shift hflat hr hbd (show (1 : Fin 3) ≠ 2 by decide) ht
  have hh' : IsIsotopicToIdIn (𝓡 3) (betweenCollars δ) h := hh.mono (iUnion_subset hbV)
  refine ⟨moved G hh', hG.relIsotopic_moved hh', hG.moved hh', hflat.moved hh' fun c =>
    ⟨_, _, fun i => by split_ifs <;> linarith [(ht c).2], hlin c⟩, fun c c' hne => ?_⟩
  have hc : ∀ c, h (couponCentre G c) 1 = couponCentre G c 1 - ε ^ ((c : ℕ) + 1) * s := fun c => by
    rw [hlin c _ ((hflat.mem_coupon_iff c).2 fun i => by simpa using hflat.halfSides_nonneg c i)]
    simp [s]
  have hside : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, h (G.coupon c q) 1 =
      couponCentre G c 1 + (2 * q.2 - 1) * halfSides G c 1 -
        ε ^ ((c : ℕ) + 1) * (s + (2 * q.2 - 1) * halfSides G c 1) := fun c q hq => by
    rw [hlin c _ ⟨q, hq, rfl⟩, hflat.coupon_apply c hq]
    simp [s]
    ring
  refine ⟨fun he => hεd c c' 0 hne ?_, fun he => hεd c c' 1 hne ?_, fun he => hεd c c' 2 hne ?_⟩
  · have he' := (hc c).symm.trans (he.trans (hc c'))
    simp
    linarith
  · have he' := (hc c).symm.trans (he.trans (hside c' (0, 0) ⟨le_rfl, by norm_num, by norm_num⟩))
    simp at he' ⊢
    linarith
  · have he' := (hc c).symm.trans
      (he.trans (hside c' (0, 1) ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩))
    simp at he' ⊢
    linarith

/-- The parameter measured from an end of the unit interval. -/
def endDist (b : Fin 2) (t : ℝ) : ℝ := ((b : ℕ) : ℝ) + (1 - 2 * ((b : ℕ) : ℝ)) * t

/-- On the unit interval it is the distance from the end. -/
lemma endDist_eq {b : Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    endDist b t = |t - ((b : ℕ) : ℝ)| := by
  fin_cases b
  · simp [endDist, abs_of_nonneg ht.1]
  · simp [endDist, abs_of_nonpos (sub_nonpos.2 ht.2)]
    ring

/-- The change of depth that makes an arc planar within `η` of an attached end. -/
def flattening (G : Tangle κ Coupon) (η : ℝ) (i : Fin G.numEdges) (b : Fin 2) (t : ℝ) : ℝ :=
  open Classical in if IsFreeEnd G i b then 0 else
    Real.smoothTransition (2 - endDist b t / η) *
      (G.curve (Sum.inr i) ((b : ℕ) : ℝ) 2 - G.curve (Sum.inr i) t 2)

/-- The change of depth is smooth. -/
lemma contDiffOn_flattening (G : Tangle κ Coupon) (η : ℝ) (i : Fin G.numEdges) (b : Fin 2) :
    ContDiffOn ℝ ∞ (flattening G η i b) (Icc 0 1) := by
  by_cases h : IsFreeEnd G i b
  · exact contDiffOn_const.congr fun t _ => if_pos h
  refine ContDiffOn.congr ?_ fun t _ => if_neg h
  refine ((Real.smoothTransition.contDiff.comp ?_).contDiffOn).mul
    (contDiffOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
      (contDiffOn_curve G (Sum.inr i))))
  unfold endDist
  fun_prop

/-- Beyond twice `η` from its end the change of depth is zero. -/
lemma flattening_eq_zero {η : ℝ} (hη : 0 < η) {i : Fin G.numEdges} {b : Fin 2} {t : ℝ}
    (h : 2 * η ≤ endDist b t) : flattening G η i b t = 0 := by
  by_cases hf : IsFreeEnd G i b
  · exact if_pos hf
  · rw [flattening, if_neg hf, Real.smoothTransition.zero_of_nonpos
      (by rw [sub_nonpos, le_div_iff₀ hη]; exact h), zero_mul]

/-- The rate of the change of depth. -/
lemma hasDerivWithinAt_flattening {η : ℝ} {i : Fin G.numEdges} {b : Fin 2}
    (hb : ¬IsFreeEnd G i b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (flattening G η i b)
      (deriv Real.smoothTransition (2 - endDist b t / η) * -((1 - 2 * ((b : ℕ) : ℝ)) / η) *
          (G.curve (Sum.inr i) ((b : ℕ) : ℝ) 2 - G.curve (Sum.inr i) t 2) -
        Real.smoothTransition (2 - endDist b t / η) * speed G (Sum.inr i) t 2) (Icc 0 1) t := by
  have hd : HasDerivAt (fun u => 2 - endDist b u / η) (-((1 - 2 * ((b : ℕ) : ℝ)) / η)) t := by
    simpa [endDist] using ((((hasDerivAt_id t).const_mul
      (1 - 2 * ((b : ℕ) : ℝ))).const_add ((b : ℕ) : ℝ)).div_const η).const_sub 2
  have hχ := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - endDist b t / η)).hasDerivAt.comp t hd
  have hc : HasDerivWithinAt (fun u => G.curve (Sum.inr i) u 2)
      (speed G (Sum.inr i) t 2) (Icc 0 1) t := by
    rw [speed_eq_derivWithin]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
      (((contDiffOn_curve G (Sum.inr i)).differentiableOn (by simp) t ht).hasDerivWithinAt)
  refine ((hχ.hasDerivWithinAt.mul
    (hc.const_sub (G.curve (Sum.inr i) ((b : ℕ) : ℝ) 2))).congr_deriv ?_).congr_of_mem
    (fun u _ => if_neg hb) ht
  simp only [comp_apply]
  ring

/-- The change of depth is small with its rate for small `η`. -/
lemma eventually_flattening_small (hflat : HasFlatCoupons G) (i : Fin G.numEdges) (b : Fin 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |flattening G η i b t| ≤ ε ∧ |derivWithin (flattening G η i b) (Icc 0 1) t| ≤ 5 * ε := by
  by_cases hb : IsFreeEnd G i b
  · refine Eventually.of_forall fun η t _ => ?_
    rw [show flattening G η i b = fun _ => 0 from funext fun u => if_pos hb,
      derivWithin_fun_const]
    simp [hε.le]
  obtain ⟨⟨c, p⟩, hp⟩ : ∃ q, G.endpoint (i, b) = Sum.inl q := by
    rcases h : G.endpoint (i, b) with q | k
    exacts [⟨q, rfl⟩, absurd ⟨k, h⟩ hb]
  obtain ⟨-, -, -, hv0⟩ := hflat.end_data hp
  set β : ℝ := ((b : ℕ) : ℝ) with hβ
  have hβI : β ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp [hβ]
  obtain ⟨r, hr, hsp⟩ := Metric.continuousWithinAt_iff.1
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
      (continuousOn_speed G (Sum.inr i))) β hβI) ε hε
  filter_upwards
      [Ioo_mem_nhdsGT (show 0 < min (r / 2) (1 / 2) from lt_min (by linarith) one_half_pos)]
    with η hη t ht
  have hη0 := hη.1
  have hder := hasDerivWithinAt_flattening (η := η) hb ht
  rw [hder.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  by_cases hfar : 2 * η ≤ endDist b t
  · have h0 : (2 - endDist b t / η) ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hη0]; exact hfar
    rw [flattening_eq_zero hη0 hfar, Real.smoothTransition.zero_of_nonpos h0,
      deriv_smoothTransition_eq_zero (Or.inl h0)]
    simp [hε.le]
  rw [endDist_eq ht, not_le, ← hβ] at hfar
  have hsmall : ∀ u ∈ Icc (0 : ℝ) 1 ∩ Metric.closedBall β |t - β|,
      ‖speed G (Sum.inr i) u 2‖ ≤ ε := fun u hu => by
    have hd : dist u β < r :=
      (Metric.mem_closedBall.1 hu.2).trans_lt (by linarith [hη.2, min_le_left (r / 2) (1 / 2 : ℝ)])
    have := (hsp hu.1 hd).le
    simpa [hv0, dist_eq_norm] using this
  have hD : |G.curve (Sum.inr i) β 2 - G.curve (Sum.inr i) t 2| ≤ ε * |t - β| := by
    have := ((convex_Icc (0 : ℝ) 1).inter
      (convex_closedBall β |t - β|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => G.curve (Sum.inr i) u 2) (f' := fun u => speed G (Sum.inr i) u 2)
      (fun u hu => by
        rw [speed_eq_derivWithin]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt u
          (((contDiffOn_curve G (Sum.inr i)).differentiableOn (by simp) u hu.1).hasDerivWithinAt)
          ).mono inter_subset_left)
      hsmall ⟨hβI, Metric.mem_closedBall_self (abs_nonneg _)⟩
      ⟨ht, by simp [Metric.mem_closedBall, Real.dist_eq]⟩
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm] at this
  set D := G.curve (Sum.inr i) β 2 - G.curve (Sum.inr i) t 2
  set χ := Real.smoothTransition (2 - endDist b t / η)
  have hχ : |χ| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hDη : |D| ≤ ε * (2 * η) := hD.trans (mul_le_mul_of_nonneg_left hfar.le hε.le)
  refine ⟨?_, ?_⟩
  · rw [show flattening G η i b t = χ * D from if_neg hb, abs_mul]
    calc |χ| * |D| ≤ 1 * (ε * (2 * η)) := mul_le_mul hχ hDη (abs_nonneg _) zero_le_one
      _ ≤ ε := by nlinarith [hη.2, min_le_right (r / 2) (1 / 2 : ℝ)]
  · have hst : |deriv Real.smoothTransition (2 - endDist b t / η)| ≤ 2 := by
      rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      exact deriv_smoothTransition_le_two _
    have hσ : |-((1 - 2 * β) / η)| = 1 / η := by
      rw [abs_neg, abs_div, abs_of_pos hη0, show |1 - 2 * β| = 1 by fin_cases b <;> norm_num [hβ]]
    have hsv : |speed G (Sum.inr i) t 2| ≤ ε :=
      hsmall t ⟨ht, by simp [Metric.mem_closedBall, Real.dist_eq]⟩
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, hσ]
    calc |deriv Real.smoothTransition (2 - endDist b t / η)| * (1 / η) * |D| +
          |χ| * |speed G (Sum.inr i) t 2|
        ≤ 2 * (1 / η) * (ε * (2 * η)) + 1 * ε :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hst (by positivity)) hDη
            (abs_nonneg _) (by positivity)) (mul_le_mul hχ hsv (abs_nonneg _) zero_le_one)
      _ = 5 * ε := by field_simp; ring

/-- Small changes of depth make every arc planar near its coupons, and small squeezes of heights
separate the middles of the coupons. -/
theorem exists_planarEnds (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) :
    ∃ G' δ', RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧ HasPlanarEnds G' ∧
      HasSeparatedCentres G' := by
  classical
  obtain ⟨S, hrel, hS, hSflat, hSsep⟩ := exists_separatedCentres hG hflat
  obtain ⟨ε, hε, hmotion⟩ := exists_pos_motion hS hSflat
  obtain ⟨η, hηε, hη⟩ := ((eventually_all.2 fun q : Fin S.numEdges × Fin 2 =>
      eventually_flattening_small hSflat q.1 q.2 (show 0 < ε / 10 by positivity)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  set e₂ : Space := EuclideanSpace.single 2 1
  let p : S.Strand → ℝ → Space := fun e t => Sum.elim (fun _ => S.curve e t)
    (fun i => S.curve e t + (flattening S η i 0 t + flattening S η i 1 t) • e₂) e
  have hother : ∀ i (b b' : Fin 2), b ≠ b' → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ 2 * η → flattening S η i b' t = 0 := fun i b b' hne t ht htb => by
    refine flattening_eq_zero hη.1 ?_
    fin_cases b <;> fin_cases b' <;> simp at hne htb ⊢ <;> simp [endDist]
    · linarith [hη.2, (abs_le.1 htb).2]
    · linarith [hη.2, (abs_le.1 htb).1]
  have hnear : ∀ i (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| ≤ 2 * η →
      p (Sum.inr i) t = S.curve (Sum.inr i) t + flattening S η i b t • e₂ := fun i b t ht htb => by
    fin_cases b
    · simp [p, hother i 0 1 (by decide) t ht htb]
    · simp [p, hother i 1 0 (by decide) t ht htb]
  have hpd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (p (Sum.inr i)) (Icc 0 1) t =
      speed S (Sum.inr i) t + (derivWithin (flattening S η i 0) (Icc 0 1) t +
        derivWithin (flattening S η i 1) (Icc 0 1) t) • e₂ := fun i t ht => by
    have h : ∀ b, HasDerivWithinAt (flattening S η i b)
        (derivWithin (flattening S η i b) (Icc 0 1) t) (Icc 0 1) t := fun b =>
      ((contDiffOn_flattening S η i b).differentiableOn (by simp) t ht).hasDerivWithinAt
    rw [speed_eq_derivWithin]
    exact (((contDiffOn_curve S (Sum.inr i)).differentiableOn
        (by simp) t ht).hasDerivWithinAt.fun_add
      (((h 0).fun_add (h 1)).smul_const e₂)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hzero : ∀ i (b : Fin 2), flattening S η i b ((b : ℕ) : ℝ) = 0 := fun i b => by
    simp [flattening]
  have hmem : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hp : IsPerturbation S p (framing S) := by
    refine ⟨?_, contDiffOn_framing S, periodic_curve S, periodic_framing S, fun i b => ?_,
      fun i b hb => ⟨?_, rfl⟩, ⟨η, hη.1, fun i b hb t ht htb => ⟨?_, rfl⟩⟩⟩
    · rintro (i | i)
      · exact contDiffOn_curve S _
      · exact (contDiffOn_curve S _).add (((contDiffOn_flattening S η i 0).add
          (contDiffOn_flattening S η i 1)).smul contDiffOn_const)
    · rw [hnear i b _ (hmem b) (by simp [hη.1.le]), hzero, zero_smul, add_zero]
    · rw [hpd i _ (hmem b)]
      have hd : ∀ b', derivWithin (flattening S η i b') (Icc 0 1) ((b : ℕ) : ℝ) = 0 := fun b' => by
        by_cases hb' : IsFreeEnd S i b'
        · rw [show flattening S η i b' = fun _ => 0 from funext fun u => if_pos hb',
            derivWithin_fun_const]
          rfl
        rw [(hasDerivWithinAt_flattening hb' (hmem b)).derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ (hmem b))]
        rcases eq_or_ne b b' with rfl | hne
        · obtain ⟨q, hq⟩ : ∃ q, S.endpoint (i, b) = Sum.inl q := by
            rcases h : S.endpoint (i, b) with q | k
            exacts [⟨q, rfl⟩, absurd ⟨k, h⟩ hb]
          simp [(hSflat.end_data hq).2.2.2]
        · have h1 : endDist b' ((b : ℕ) : ℝ) = 1 := by
            fin_cases b <;> fin_cases b' <;> simp at hne <;> norm_num [endDist]
          have h0 : 2 - endDist b' ((b : ℕ) : ℝ) / η ≤ 0 := by
            rw [h1, sub_nonpos, le_div_iff₀ hη.1]
            linarith [hη.2]
          simp [Real.smoothTransition.zero_of_nonpos h0,
            deriv_smoothTransition_eq_zero (Or.inl h0)]
      simp [hd]
    · rw [hnear i b t ht (by linarith [hη.1]), flattening, if_pos hb, zero_smul, add_zero]
  have hc : IsClose S ε p (framing S) := by
    rintro (i | i) t ht
    · simp [p, speed_eq_derivWithin, hε.le]
    refine ⟨?_, ?_, by simp [hε.le]⟩
    · obtain ⟨h0, -⟩ := hηε (i, 0) t ht
      obtain ⟨h1, -⟩ := hηε (i, 1) t ht
      simp only [p, Sum.elim_inr, add_sub_cancel_left, norm_smul, e₂, PiLp.norm_single, norm_one,
        mul_one, Real.norm_eq_abs]
      linarith [abs_add_le (flattening S η i 0 t) (flattening S η i 1 t)]
    · obtain ⟨-, h0⟩ := hηε (i, 0) t ht
      obtain ⟨-, h1⟩ := hηε (i, 1) t ht
      show ‖derivWithin (p (Sum.inr i)) (Icc 0 1) t - _‖ ≤ ε
      rw [hpd i t ht, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      dsimp only at h0 h1
      linarith
  obtain ⟨h, ⟨m⟩, δ', -, hbox⟩ := hmotion p (framing S) hp hc
  refine ⟨_, δ', hrel.trans m.relIsotopic, hbox, hSflat, fun i b hb => ?_, hSsep⟩
  refine ⟨η, hη.1, fun t ht htb => ?_⟩
  show p (Sum.inr i) t 2 = p (Sum.inr i) _ 2
  rw [hnear i b t ht (by linarith [hη.1]), hnear i b _ (hmem b) (by simp [hη.1.le]), hzero i b,
    show flattening S η i b t = Real.smoothTransition (2 - endDist b t / η) *
        (S.curve (Sum.inr i) ((b : ℕ) : ℝ) 2 - S.curve (Sum.inr i) t 2) from if_neg hb,
    Real.smoothTransition.one_of_one_le (by
      rw [endDist_eq ht, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hη.1]
      linarith)]
  simp [e₂]

end Canon.Skein.RibbonTangle
