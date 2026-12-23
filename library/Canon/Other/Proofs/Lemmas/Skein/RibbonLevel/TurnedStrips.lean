import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedLegs
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedWord

/-!
# Turned legs in the strip at a coupon

A layout that tracks the strip at a coupon, and the one with the legs turned by a slowly varying
angle of their height, both follow the spread legs turned by the angle, among the other strands.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsTracked.follows_below`,
  `Canon.Skein.RibbonLevel.Layout.IsTracked.follows_above`
* `Canon.Skein.RibbonLevel.Layout.IsTracked.mem_below`,
  `Canon.Skein.RibbonLevel.Layout.IsTracked.mem_above`
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L L' : Layout S} {c : Fin S.numCoupons} {Z : CouponStrip (S.label c)} {r g ρ μ : ℝ}
  {name : Fin S.numSegments → Option Z.Strand} {m : ℤ} {φ : ℝ → ℝ}
  (hZ : Z.IsScale r g ρ μ) (hT : L'.IsTracked c Z r ρ μ name)
  (short : ∀ k, |L'.dir k 1| < g) (hA : L'.IsAdmissible) (hR : L'.IsRegular)
include hZ hT short

variable {n : ℕ} {f : Fin n → TangleEnd κ} {port : Fin n → (S.label c).Port}
  (hmono : StrictMono fun j => (centredPlace (S.label c) (port j)).1)
  (hside : ∀ i j, (centredPlace (S.label c) (port i)).2 = (centredPlace (S.label c) (port j)).2)
  (hport : ∀ j, (S.label c).portEnd (port j) = f j)

include hR hmono hside hport

/-- Segments on the strands of one side, taken at a height and, the legs, at a height of one
angle, are near the spread legs turned by this angle. -/
private theorem IsTracked.mem_near (hL : L.IsTurnedAt L' c Z r name φ)
    (slow : Z.IsSlow g μ (L'.height (.inr c)) φ)
    {s t : ℝ} (hs : |s - L'.height (.inr c)| < r) (ht : |t - L'.height (.inr c)| < r)
    (ht₀ : t ≠ L'.height (.inr c)) (hφ : φ t = φ s)
    {other : L'.Crossing (L'.height (.inr c)) → Fin S.numSegments}
    (ho : ∀ k, L'.Reaches (other k) s ∧ name (other k) = name k.1 ∧
      L'.segmentEnd (other k) = L'.segmentEnd k.1)
    {leg : Fin n → Fin S.numSegments}
    (hleg : ∀ j, L'.Reaches (leg j) s ∧ L'.Reaches (leg j) t ∧
      name (leg j) = some (.inr (port j))) :
    Sum.elim (fun k => L.levelPoint (other k) s s) (fun j => L.levelPoint (leg j) t s) ∈
      ((hT.isOpenBy hZ short hR).reference f).near (φ s) := by
  have hsame : ∀ k, L.levelPoint (other k) s s = L'.levelPoint (other k) s s := fun k => by
    obtain ⟨i, hi⟩ := hT.exists_name_eq hZ k
    exact levelPoint_congr (hL.node_other _ s hs (ho k).1 i ((ho k).2.1.trans hi)) s s
  have sides := fun k k' => hT.side_order hZ short hR (k := k) (k' := k') hs (ho k).1 (ho k').1
    (ho k).2.1 (ho k').2.1
  refine ⟨fun i => ?_, fun k => ?_, fun k k' h => ?_, fun j => ?_, fun i j hij => ?_⟩
  · rcases i with k | j
    · have := hT.levelPoint_left hs (ho k).1 s
      rw [(ho k).2.2, ← hsame] at this
      exact this
    · have := hT.leg_frame hZ short hL slow (hleg j).2.2 hs (hleg j).1 t
      rw [hport, frameSign] at this
      simp only [Sum.elim_inr, Prod.map_snd]
      cases hf : (f j).2 <;> simp only [hf, Bool.false_eq_true, if_false, if_true, cond_false,
        cond_true] at this ⊢ <;> linarith
  · simp only [Sum.elim_inl, hsame]
    exact (sides k k).1
  · simp only [Sum.elim_inl, hsame]
    exact (sides k k').2 h
  · exact (hT.leg_place hZ short hL slow (hleg j).2.2 ht (hleg j).2.1 s).1
  · simp only [Sum.elim_inr]
    obtain ⟨-, a⟩ := hT.leg_place hZ short hL slow (hleg i).2.2 ht (hleg i).2.1 s
    obtain ⟨-, b⟩ := hT.leg_place hZ short hL slow (hleg j).2.2 ht (hleg j).2.1 s
    rw [hφ] at a b
    have apart := hZ.leg_apart _ _ (hside i j) (hmono hij)
    have hH := Z.boxHeight_pos
    set σ := 2 * |t - L'.height (.inr c)| / Z.boxHeight
    have σ₀ : 0 < σ := by
      have := abs_pos.2 (sub_ne_zero.2 ht₀)
      positivity
    have σ₁ : σ < 1 := by
      rw [div_lt_one hH]
      linarith [Z.radius_lt, hZ.add_lt, hZ.gap_pos, hZ.error_pos]
    have gW : 0 ≤ g * Z.boxWidth / Z.boxHeight := by
      have := hZ.gap_pos
      have := Z.boxWidth_pos
      positivity
    have gap : σ * (Z.boxWidth * ((centredPlace (S.label c) (port j)).1 -
        (centredPlace (S.label c) (port i)).1)) ≤
        Z.legOffset (port j) σ - Z.legOffset (port i) σ := by
      have : 0 ≤ Z.boxWidth * ((centredPlace (S.label c) (port j)).1 -
          (centredPlace (S.label c) (port i)).1) :=
        mul_nonneg Z.boxWidth_pos.le (sub_nonneg.2 (hmono hij).le)
      simp only [CouponStrip.legOffset]
      nlinarith [mul_le_mul_of_nonneg_left (show σ ≤ σ * (2 - σ) by nlinarith) this]
    have e : 8 * (μ + 2 * g * Z.boxWidth / Z.boxHeight) =
        8 * μ + 16 * (g * Z.boxWidth / Z.boxHeight) := by ring
    rw [e] at apart
    nlinarith [abs_le.1 a, abs_le.1 b, mul_lt_mul_of_pos_left apart σ₀,
      mul_pos σ₀ hZ.legError_pos, mul_nonneg σ₀.le gW]

/-- A layout with turned legs follows the turned spread legs along strands named as in the
strip. -/
private theorem IsTracked.isFollowing (hL : L.IsTurnedAt L' c Z r name φ) (hφ : Continuous φ)
    (slow : Z.IsSlow g μ (L'.height (.inr c)) φ)
    {leg : Fin n → Fin S.numSegments} (hleg : ∀ j, name (leg j) = some (.inr (port j)))
    {strand : Fin S.numSegments → Option (L'.Crossing (L'.height (.inr c)) ⊕ Fin n)} {lo hi : ℝ}
    (hI : ∀ s ∈ Icc lo hi, |s - L'.height (.inr c)| < r ∧ s ≠ L'.height (.inr c))
    (hname : ∀ k i, strand k = some i → name k = name (Sum.elim Subtype.val leg i))
    (hends : ∀ k i, strand k = some i → ∀ s ∈ Icc lo hi, L'.Reaches k s →
      L'.segmentEnd k = Sum.elim (L'.crossingEnd (L'.height (.inr c))) f i)
    (hfree : ∀ h ∈ Icc lo hi, (∀ a, L'.height a ≠ h) →
      (∀ k : L'.Across h, (strand k.1).isSome) ∧
        ∀ i, ∃! k : L'.Across h, strand k.1 = some i) :
    L.IsFollowing ((hT.isOpenBy hZ short hR).reference f)
      (Sum.elim (L'.crossingEnd (L'.height (.inr c))) f) strand φ lo hi := by
  have hh : ∀ a, L.height a = L'.height a := fun a => by rw [height_eq, height_eq, hL.pos_one]
  have hend : ∀ k, L.segmentEnd k = L'.segmentEnd k := fun k => by
    simp only [segmentEnd, dir_one_congr hL.pos_one]
  have hacross : ∀ h k, (L.pos (L.lowNode k) 1 ≤ h ∧ h < L.pos (L.highNode k) 1) ↔
      (L'.pos (L'.lowNode k) 1 ≤ h ∧ h < L'.pos (L'.highNode k) 1) := fun h k =>
    across_iff_congr (L := L) (L' := L') (fun n => (hL.pos_one n).symm) k
  refine ⟨hφ.continuousOn, fun h hh' hf k => ?_, fun h hh' hf i => ?_, fun h hh' hf k i e => ?_,
    fun s hs seg hseg => ?_⟩
  · exact (hfree h hh' fun a => hh a ▸ hf a).1 ⟨k.1, (hacross h _).1 k.2⟩
  · obtain ⟨k, hk, uniq⟩ := (hfree h hh' fun a => hh a ▸ hf a).2 i
    exact ⟨⟨k.1, (hacross h _).2 k.2⟩, hk, fun k' hk' =>
      Subtype.ext (congrArg (fun k : L'.Across h => k.1) (uniq ⟨k'.1, (hacross h _).1 k'.2⟩ hk'))⟩
  · rw [hend, hends k.1 i e h hh' (hL.reaches_congr.1 (reaches_across k))]
  · obtain ⟨hs₁, hs₂⟩ := hI s hs
    have := hT.mem_near hZ short hR hmono hside hport hL slow hs₁ hs₁ hs₂ rfl
      (other := fun k => seg (.inl k)) (fun k => ⟨hL.reaches_congr.1 (hseg _).1,
        hname _ _ (hseg (.inl k)).2,
        hends _ _ (hseg (.inl k)).2 s hs (hL.reaches_congr.1 (hseg _).1)⟩)
      (leg := fun j => seg (.inr j)) fun j => ⟨hL.reaches_congr.1 (hseg _).1,
        hL.reaches_congr.1 (hseg _).1, (hname _ _ (hseg (.inr j)).2).trans (hleg j)⟩
    convert this using 1
    funext i
    rcases i with k | j <;> rfl

/-- Strands named as in the strip over a side of the coupon make the layouts follow the turned
legs. -/
private theorem IsTracked.followsTurns (hL : L.IsTurnedAt L' c Z r name φ)
    (hφ : Z.IsAngle r g μ m (L'.height (.inr c)) φ) {leg : Fin n → Fin S.numSegments}
    (hleg : ∀ j, name (leg j) = some (.inr (port j))) {a b h₀ : ℝ} (hA : L'.IsAdmissible)
    (ha : -1 ≤ a) (hb : b ≤ 1)
    (hI : ∀ s ∈ Ioo a b, |s - L'.height (.inr c)| < r ∧ s ≠ L'.height (.inr c))
    (hh₀ : h₀ ∈ Ioo a b) (hfree : ∀ e, L'.height e ≠ h₀)
    (base : L'.Crossing (L'.height (.inr c)) ⊕ Fin n ≃ L'.Across h₀)
    (hbase : ∀ i, (base i).1 = Sum.elim Subtype.val leg i ∧
      L'.acrossEnd h₀ (base i) = Sum.elim (L'.crossingEnd (L'.height (.inr c))) f i) :
    L.FollowsTurns L' (hT.isOpenBy hZ short hR) f leg (Ioo a b) φ m := by
  obtain ⟨strand, hs₀, hs₁, hs₂⟩ := hA.exists_strand_of_labels hR ha hb name
    (fun e he => by
      obtain ⟨h₁, h₂⟩ := hI _ he
      exact hT.pass e (fun eq => h₂ (by rw [eq])) h₁)
    (fun h hh => hT.unique h (hI h hh).1 (hI h hh).2) hh₀ hfree base
  refine ⟨strand, fun k => by simpa [(hbase (.inl k)).1] using hs₀ (.inl k),
    fun j => by simpa [(hbase (.inr j)).1] using hs₀ (.inr j), fun lo hi hsub => ?_⟩
  -- the name of a strand is that of its segment at the chosen height
  have hname : ∀ k i, strand k = some i → name k = name (Sum.elim Subtype.val leg i) :=
    fun k i e => (hs₁ k i e).trans (congrArg name (hbase i).1)
  have hends : ∀ k i, strand k = some i → ∀ s ∈ Icc lo hi, L'.Reaches k s →
      L'.segmentEnd k = Sum.elim (L'.crossingEnd (L'.height (.inr c))) f i :=
      fun k i e s hs hk => by
    -- a segment that reaches the band goes on from a free height in it
    obtain ⟨hlow, hhigh⟩ := (L'.reaches_iff hk.2).1 hk
    have lt : max (L'.pos (L'.lowNode k) 1) a < min (L'.pos (L'.highNode k) 1) b := by
      have hlt := L'.pos_lowNode_lt_highNode hk.2
      have := (hsub hs).1
      have := (hsub hs).2
      refine max_lt (lt_min hlt (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨h, hh, hf⟩ :=
      ((Ioo_infinite lt).sdiff (finite_range L'.height)).nonempty
    simp only [mem_Ioo, max_lt_iff, lt_min_iff] at hh
    have := (hs₂ h ⟨hh.1.2, hh.2.2⟩ fun e he => hf ⟨e, he⟩).2.2 ⟨k, hh.1.1.le, hh.2.1⟩ i e
    rw [← this, (hbase i).2]
  have free := fun h (hh : h ∈ Icc lo hi) (hf : ∀ e, L'.height e ≠ h) =>
    And.intro (hs₂ h (hsub hh) hf).1 (hs₂ h (hsub hh) hf).2.1
  exact ⟨hT.isFollowing hZ short hR hmono hside hport hL hφ.continuous_angle hφ.slow hleg
      (fun s hs => hI s (hsub hs)) hname hends free,
    hT.isFollowing hZ short hR hmono hside hport (isTurnedAt_self m) continuous_const
      (CouponStrip.isSlow_const hZ.legError_pos.le _) hleg (fun s hs => hI s (hsub hs)) hname hends
      free⟩

omit hmono hside hport in
include hA in
/-- Below a coupon both layouts follow the turned legs. -/
theorem IsTracked.follows_below (hL : L.IsTurnedAt L' c Z r name φ)
    (hφ : Z.IsAngle r g μ m (L'.height (.inr c)) φ) :
    L.FollowsTurns L' (hT.isOpenBy hZ short hR) (S.label c).bottom.get
      (L'.eventAt (.inr c)).below
      (Ioo (L'.height (.inr c) - r) (L'.height (.inr c))) φ m := by
  obtain ⟨p, q, hp, -, -, hS⟩ := hT.exists_slab hZ hR
  obtain ⟨d, d'⟩ := abs_le.1 (le_refl |L'.height (.inr c)|)
  have := hZ.gap_lt
  have := hZ.gap_pos
  have := hT.radius_lt
  exact hT.followsTurns hZ short hR (port := Sum.inl) (fun _ _ h => centredPlace_inl_lt h)
    (fun _ _ => rfl) (fun _ => rfl) hL hφ hT.name_below hA (by linarith)
    (by linarith)
    (fun s hs => ⟨abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, hs.2.ne⟩)
    ⟨hp, hS.lt_height⟩ (hS.height_ne (left_mem_Icc.2 (hS.lt_height.le.trans hS.height_lt.le))
      hS.lt_height.ne)
    (belowEquiv hA hS) fun i => ⟨coe_belowEquiv hA hS i, acrossEnd_belowEquiv hA hS i⟩

omit hmono hside hport in
include hA in
/-- Above a coupon both layouts follow the turned legs. -/
theorem IsTracked.follows_above (hL : L.IsTurnedAt L' c Z r name φ)
    (hφ : Z.IsAngle r g μ m (L'.height (.inr c)) φ) :
    L.FollowsTurns L' (hT.isOpenBy hZ short hR) (S.label c).top.get
      (L'.eventAt (.inr c)).above
      (Ioo (L'.height (.inr c)) (L'.height (.inr c) + r)) φ m := by
  obtain ⟨p, q, -, hq, hq₁, hS⟩ := hT.exists_slab hZ hR
  obtain ⟨d, d'⟩ := abs_le.1 (le_refl |L'.height (.inr c)|)
  have := hZ.gap_lt
  have := hZ.gap_pos
  have := hT.radius_lt
  exact hT.followsTurns hZ short hR (port := Sum.inr) (fun _ _ h => centredPlace_inr_lt h)
    (fun _ _ => rfl) (fun _ => rfl) hL hφ hT.name_above hA (by linarith [hZ.gap_lt, hZ.gap_pos])
    (by linarith)
    (fun s hs => ⟨abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, hs.1.ne'⟩)
    ⟨hS.height_lt, hq⟩ (hS.height_ne (right_mem_Icc.2 (hS.lt_height.le.trans hS.height_lt.le))
      hS.height_lt.ne')
    (aboveEquiv hA hS hq₁) fun i => ⟨coe_aboveEquiv hA hS hq₁ i, acrossEnd_aboveEquiv hA hS hq₁ i⟩

/-- Close to the coupon legs that are not turned are near the spread legs. -/
private theorem IsTracked.mem_near_zero {s t : ℝ} (hs : |s - L'.height (.inr c)| < r)
    (ht : |t - L'.height (.inr c)| < r) (ht₀ : t ≠ L'.height (.inr c))
    {leg : Fin n → Fin S.numSegments}
    (hleg : ∀ j, L'.Reaches (leg j) s ∧ L'.Reaches (leg j) t ∧
      name (leg j) = some (.inr (port j)))
    (hk : ∀ k : L'.Crossing (L'.height (.inr c)), L'.Reaches k.1 s) :
    Sum.elim (fun k : L'.Crossing (L'.height (.inr c)) => L'.levelPoint k.1 s s)
        (fun j => L'.levelPoint (leg j) t s) ∈
      ((hT.isOpenBy hZ short hR).reference f).near 0 := by
  have h := hT.mem_near hZ short hR hmono hside hport (φ := fun _ => ((0 : ℤ) : ℝ))
    (isTurnedAt_self 0) (CouponStrip.isSlow_const hZ.legError_pos.le _)
    hs ht ht₀ rfl (other := Subtype.val) (fun k => ⟨hk k, rfl, rfl⟩) hleg
  simpa using h

omit hmono hside hport in
/-- Just below a coupon the legs are near the spread ones. -/
theorem IsTracked.mem_below {s t : ℝ} (ht : L'.height (.inr c) - 3 * g < t) (hts : t ≤ s)
    (hs : s ≤ L'.height (.inr c)) (ht₀ : t < L'.height (.inr c))
    (hj : ∀ j, L'.Reaches ((L'.eventAt (.inr c)).below j) t)
    (hk : ∀ k : L'.Crossing (L'.height (.inr c)), L'.Reaches k.1 s) :
    Sum.elim (fun k : L'.Crossing (L'.height (.inr c)) => L'.levelPoint k.1 s s)
        (fun j => L'.levelPoint ((L'.eventAt (.inr c)).below j) t s) ∈
      ((hT.isOpenBy hZ short hR).reference (S.label c).bottom.get).near 0 := by
  have := hZ.gap_lt
  have := hZ.gap_pos
  refine hT.mem_near_zero hZ short hR (port := Sum.inl) (fun _ _ h => centredPlace_inl_lt h)
    (fun _ _ => rfl) (fun _ => rfl) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
    (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) ht₀.ne (fun j => ⟨?_, hj j, hT.name_below j⟩) hk
  obtain ⟨b, hb⟩ := L'.exists_end_below (.inr c) j
  exact reaches_between hb (hj j) (Icc_subset_uIcc ⟨hts, hs⟩)

omit hmono hside hport in
/-- Just above a coupon the legs are near the spread ones. -/
theorem IsTracked.mem_above {s t : ℝ} (hs : L'.height (.inr c) ≤ s) (hst : s ≤ t)
    (ht : t < L'.height (.inr c) + 3 * g) (ht₀ : L'.height (.inr c) < t)
    (hj : ∀ j, L'.Reaches ((L'.eventAt (.inr c)).above j) t)
    (hk : ∀ k : L'.Crossing (L'.height (.inr c)), L'.Reaches k.1 s) :
    Sum.elim (fun k : L'.Crossing (L'.height (.inr c)) => L'.levelPoint k.1 s s)
        (fun j => L'.levelPoint ((L'.eventAt (.inr c)).above j) t s) ∈
      ((hT.isOpenBy hZ short hR).reference (S.label c).top.get).near 0 := by
  have := hZ.gap_lt
  have := hZ.gap_pos
  refine hT.mem_near_zero hZ short hR (port := Sum.inr) (fun _ _ h => centredPlace_inr_lt h)
    (fun _ _ => rfl) (fun _ => rfl) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
    (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) ht₀.ne' (fun j => ⟨?_, hj j, hT.name_above j⟩) hk
  obtain ⟨b, hb⟩ := L'.exists_end_above (.inr c) j
  exact reaches_between hb (hj j) (Icc_subset_uIcc' ⟨hs, hst⟩)

end Layout

end Canon.Skein.RibbonLevel

end
