import Canon.Sutured.Models.BallTwoHalves

/-!
# A ball cut along a disc through `R₊`

In the ball whose annulus lies below the equator, between the parameters `-2` and `-1`, the
equatorial disc has its boundary in `R₊`.  The two parts of the ball beyond the planes at the
heights `± c` are two balls with one annulus each: below, the old annulus; above, a band about the
circle in which the upper plane meets the sphere.

## Main definitions

* `Sutured.Test.lowBall`: the ball with the low annulus.
* `Sutured.Test.cornerPair`: the two balls.
* `Sutured.Test.cornerBand`: the band about the circle, in the ball.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

theorem neg_two_lt_neg_one : (-2 : ℝ) < -1 := by norm_num

/-- The ball with the annulus between the parameters `-2` and `-1`. -/
def lowBall : SuturedManifold (ClosedBall.orientation 3) := bandBall neg_two_lt_neg_one

theorem neg_sideWidth_lt_sideWidth : -sideWidth < sideWidth := by linarith [sideWidth_pos]

theorem neg_sqrt_three_lt : -Real.sqrt 3 < -sideWidth := by
  rw [neg_lt_neg_iff, sideWidth]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The two balls: the upper one with an annulus about the equator. -/
def cornerPair : SuturedManifold ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3)) :=
  bandPair neg_sideWidth_lt_sideWidth neg_sqrt_three_lt

theorem sq_bandHeight_sqrt_three : bandHeight (Real.sqrt 3) ^ 2 = 3 / 4 := by
  rw [sq_bandHeight, Real.sq_sqrt (by norm_num)]; norm_num

theorem sq_bandHeight_one : bandHeight 1 ^ 2 = 1 / 2 := by rw [sq_bandHeight]; norm_num

theorem sq_bandHeight_two : bandHeight 2 ^ 2 = 4 / 5 := by rw [sq_bandHeight]; norm_num

theorem bandHeight_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bandHeight t :=
  bandHeight_zero ▸ bandHeight_le_iff.2 ht

theorem cutHeight_lt_bandHeight_one : cutHeight < bandHeight 1 :=
  bandHeight_lt_iff.2 (by norm_num)

theorem cutHeight_lt_bandHeight_two : cutHeight < bandHeight 2 :=
  bandHeight_lt_iff.2 (by norm_num)

/-- A point of the sphere beyond a plane comes from a boundary point. -/
theorem norm_eq_one_of_halfMap {σ : ℤˣ} {p : ClosedBall 3}
    (h : ‖(halfMap σ p).val‖ = 1 ∨ (halfMap σ p).val 2 = signVal σ * cutHeight) : ‖p.val‖ = 1 := by
  rcases h with h | h
  · by_contra hne
    exact (norm_halfMap_lt (lt_of_le_of_ne p.norm_val_le hne)).ne h
  · have hm : halfMap σ p ∈ halfMap σ '' {p | ‖p.val‖ = 1 ∧ signVal σ * p.val 2 ≤ 0} := by
      rw [halfMap_image_plane]; exact h
    obtain ⟨q, hq, hqp⟩ := hm
    exact injective_halfMap σ hqp ▸ hq.1

/-- A boundary point strictly facing the disc goes to the plane off the sphere. -/
theorem halfMap_lower_off_sphere {σ : ℤˣ} {p : ClosedBall 3} (hp : ‖p.val‖ = 1)
    (h : signVal σ * p.val 2 < 0) : ‖(halfMap σ p).val‖ ≠ 1 := by
  intro hn
  have h1 := halfMap_lower hp h.le
  have h2 := sum_sq_of_norm_eq_one hn
  have h3 := axisSq_halfPoint σ p.val
  change halfPoint σ p.val 0 ^ 2 + halfPoint σ p.val 1 ^ 2 + (halfMap σ p).val 2 ^ 2 = 1 at h2
  rw [h3, h1, mul_pow, sq (signVal σ), signVal_mul_self, one_mul, sq_cutHeight, axisSq] at h2
  have h4 := sum_sq_of_norm_eq_one hp
  have h5 : p.val 2 = 0 := sq_eq_zero_iff.1 (by linarith)
  rw [h5, mul_zero] at h
  exact lt_irrefl _ h

/-- What of the upper ball goes to the surviving part of `R₊` and to the plane below. -/
theorem upper_mem_plus_iff {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    ((halfMap 1 p ∈ lowBall.rPlus ∧ cutHeight ≤ |(halfMap 1 p).val 2|) ∨
      (halfMap 1 p).val 2 = -cutHeight) ↔ 0 ≤ p.val 2 := by
  have hc := cutHeight_pos
  have hge := (signVal_mul_halfPoint_mem (σ := 1) p.norm_val_le).1
  rw [signVal_one, one_mul] at hge
  change cutHeight ≤ (halfMap 1 p).val 2 at hge
  constructor
  · rintro (⟨⟨hn, -⟩, -⟩ | h)
    · by_contra hlt
      exact halfMap_lower_off_sphere hp (by rw [signVal_one, one_mul]; exact not_le.1 hlt) hn
    · linarith
  · intro h
    obtain ⟨h1, -, -⟩ := halfMap_upper (σ := 1) hp (by rwa [signVal_one, one_mul])
    refine Or.inl ⟨⟨h1, ?_⟩, hge.trans (le_abs_self _)⟩
    rw [bandHeight_neg]
    linarith [bandHeight_nonneg zero_le_one]

/-- What of the upper ball goes to the surviving part of `R₋` and to the plane above. -/
theorem upper_mem_minus_iff {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    ((halfMap 1 p ∈ lowBall.rMinus ∧ cutHeight ≤ |(halfMap 1 p).val 2|) ∨
      (halfMap 1 p).val 2 = cutHeight) ↔ p.val 2 ≤ 0 := by
  have hc := cutHeight_pos
  have hge := (signVal_mul_halfPoint_mem (σ := 1) p.norm_val_le).1
  rw [signVal_one, one_mul] at hge
  change cutHeight ≤ (halfMap 1 p).val 2 at hge
  constructor
  · rintro (⟨⟨-, h⟩, -⟩ | h)
    · rw [bandHeight_neg] at h
      linarith [bandHeight_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    · by_contra hlt
      obtain ⟨-, -, h3⟩ := halfMap_upper (σ := 1) hp
        (by rw [signVal_one, one_mul]; exact (not_le.1 hlt).le)
      rw [h, sq_cutHeight] at h3
      nlinarith [not_le.1 hlt]
  · intro h
    have h1 := halfMap_lower (σ := 1) hp (by rwa [signVal_one, one_mul])
    rw [signVal_one, one_mul] at h1
    exact Or.inr h1

/-- The height of the image of a boundary point of the lower ball turned away from the disc. -/
theorem lower_height {p : ClosedBall 3} (hp : ‖p.val‖ = 1) (h : p.val 2 ≤ 0) :
    ‖(halfMap (-1) p).val‖ = 1 ∧ (halfMap (-1) p).val 2 ≤ -cutHeight ∧
      (halfMap (-1) p).val 2 ^ 2 = 1 / 5 + 4 / 5 * p.val 2 ^ 2 := by
  obtain ⟨h1, -, h3⟩ := halfMap_upper (σ := -1) hp (by rw [signVal_neg_one]; linarith)
  have hge := (signVal_mul_halfPoint_mem (σ := -1) p.norm_val_le).1
  rw [signVal_neg_one] at hge
  change cutHeight ≤ -1 * (halfMap (-1) p).val 2 at hge
  exact ⟨h1, by linarith, h3⟩

/-- What of the lower ball goes to the surviving part of `R₊` and to the plane below. -/
theorem lower_mem_plus_iff {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    ((halfMap (-1) p ∈ lowBall.rPlus ∧ cutHeight ≤ |(halfMap (-1) p).val 2|) ∨
      (halfMap (-1) p).val 2 = -cutHeight) ↔ bandHeight (-sideWidth) ≤ p.val 2 := by
  have hc := cutHeight_pos
  have hw := bandHeight_nonneg sideWidth_pos.le
  rw [bandHeight_neg]
  rcases le_or_gt 0 (p.val 2) with hz | hz
  · have h1 := halfMap_lower (σ := -1) hp (by rw [signVal_neg_one]; linarith)
    rw [signVal_neg_one, neg_one_mul] at h1
    exact iff_of_true (Or.inr h1) (by linarith)
  obtain ⟨h1, h2, h3⟩ := lower_height hp hz.le
  constructor
  · rintro (⟨⟨-, h⟩, -⟩ | h)
    · rw [bandHeight_neg] at h
      have h4 := pow_le_pow_left₀ (show (0 : ℝ) ≤ -(halfMap (-1) p).val 2 by linarith)
        (show -(halfMap (-1) p).val 2 ≤ bandHeight 1 by linarith) 2
      rw [neg_sq, h3, sq_bandHeight_one] at h4
      have h5 : (-p.val 2) ^ 2 ≤ bandHeight sideWidth ^ 2 := by
        rw [neg_sq, sq_bandHeight_sideWidth]; linarith
      linarith [le_of_pow_le_pow_left₀ two_ne_zero hw h5]
    · rw [h, neg_sq, sq_cutHeight] at h3
      nlinarith
  · intro h
    have h4 := pow_le_pow_left₀ (show (0 : ℝ) ≤ -p.val 2 by linarith)
      (show -p.val 2 ≤ bandHeight sideWidth by linarith) 2
    rw [neg_sq, sq_bandHeight_sideWidth] at h4
    have h5 : (-(halfMap (-1) p).val 2) ^ 2 ≤ bandHeight 1 ^ 2 := by
      rw [neg_sq, h3, sq_bandHeight_one]; linarith
    refine Or.inl ⟨⟨h1, ?_⟩, by rw [le_abs]; exact Or.inr (by linarith)⟩
    rw [bandHeight_neg]
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (bandHeight_nonneg zero_le_one) h5]

/-- What of the lower ball goes to the surviving part of `R₋` and to the plane above. -/
theorem lower_mem_minus_iff {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    ((halfMap (-1) p ∈ lowBall.rMinus ∧ cutHeight ≤ |(halfMap (-1) p).val 2|) ∨
      (halfMap (-1) p).val 2 = cutHeight) ↔ p.val 2 ≤ bandHeight (-Real.sqrt 3) := by
  have hc := cutHeight_pos
  have hw : 0 < bandHeight (Real.sqrt 3) :=
    bandHeight_zero ▸ bandHeight_lt_iff.2 (Real.sqrt_pos.2 (by norm_num))
  have h2c := cutHeight_lt_bandHeight_two
  have hge := (signVal_mul_halfPoint_mem (σ := -1) p.norm_val_le).1
  rw [signVal_neg_one] at hge
  change cutHeight ≤ -1 * (halfMap (-1) p).val 2 at hge
  rw [bandHeight_neg]
  rcases le_or_gt 0 (p.val 2) with hz | hz
  · have h1 := halfMap_lower (σ := -1) hp (by rw [signVal_neg_one]; linarith)
    rw [signVal_neg_one, neg_one_mul] at h1
    refine iff_of_false ?_ (by linarith)
    rintro (⟨⟨-, h⟩, -⟩ | h)
    · rw [bandHeight_neg] at h; linarith
    · linarith
  obtain ⟨h1, h2, h3⟩ := lower_height hp hz.le
  constructor
  · rintro (⟨⟨-, h⟩, -⟩ | h)
    · rw [bandHeight_neg] at h
      have h4 := pow_le_pow_left₀ (bandHeight_nonneg (show (0 : ℝ) ≤ 2 by norm_num))
        (show bandHeight 2 ≤ -(halfMap (-1) p).val 2 by linarith) 2
      rw [neg_sq, h3, sq_bandHeight_two] at h4
      have h5 : bandHeight (Real.sqrt 3) ^ 2 ≤ (-p.val 2) ^ 2 := by
        rw [neg_sq, sq_bandHeight_sqrt_three]; linarith
      linarith [le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h5]
    · linarith
  · intro h
    have h4 := pow_le_pow_left₀ hw.le (show bandHeight (Real.sqrt 3) ≤ -p.val 2 by linarith) 2
    rw [neg_sq, sq_bandHeight_sqrt_three] at h4
    have h5 : bandHeight 2 ^ 2 ≤ (-(halfMap (-1) p).val 2) ^ 2 := by
      rw [neg_sq, h3, sq_bandHeight_two]; linarith
    refine Or.inl ⟨⟨h1, ?_⟩, by rw [le_abs]; exact Or.inr (by linarith)⟩
    rw [bandHeight_neg]
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h5]

/-- The surviving part of one side with the plane of the same side pulls back to that side of the
two balls, up to their annuli. -/
theorem side_sdiff_eq_image {R : Set (ClosedBall 3)} {c : ℝ} (hc : c = cutHeight ∨ c = -cutHeight)
    (hR : ∀ q ∈ R, ‖q.val‖ = 1) {P P' : Set (ClosedBall 3)}
    (hu : ∀ p, ‖p.val‖ = 1 → ((halfMap 1 p ∈ R ∧ cutHeight ≤ |(halfMap 1 p).val 2|) ∨
      (halfMap 1 p).val 2 = c ↔ p ∈ P))
    (hl : ∀ p, ‖p.val‖ = 1 → ((halfMap (-1) p ∈ R ∧ cutHeight ≤ |(halfMap (-1) p).val 2|) ∨
      (halfMap (-1) p).val 2 = c ↔ p ∈ P'))
    (hP : ∀ p ∈ P, ‖p.val‖ = 1) (hP' : ∀ p ∈ P', ‖p.val‖ = 1) :
    {q | (q ∈ R ∧ cutHeight ≤ |q.val 2|) ∨ q.val 2 = c} =
      twoBallsMap '' (Sum.inl '' P ∪ Sum.inr '' P') := by
  ext q
  constructor
  · intro hq
    obtain ⟨r, rfl⟩ : q ∈ range twoBallsMap := by
      rw [range_twoBallsMap]
      rcases hq with ⟨-, h⟩ | h
      · exact h
      · show cutHeight ≤ |q.val 2|
        rcases hc with rfl | rfl <;> rw [h] <;> simp [abs_of_pos cutHeight_pos]
    refine ⟨r, ?_, rfl⟩
    have hmem : ∀ σ : ℤˣ, ∀ p : ClosedBall 3, (halfMap σ p ∈ R ∨ (halfMap σ p).val 2 = c) →
        ‖p.val‖ = 1 := fun σ p h => by
      rcases h with h | h
      · exact norm_eq_one_of_halfMap (Or.inl (hR _ h))
      · have h1 := (signVal_mul_halfPoint_mem (σ := σ) p.norm_val_le).1
        change cutHeight ≤ signVal σ * (halfMap σ p).val 2 at h1
        refine norm_eq_one_of_halfMap (σ := σ) (Or.inr ?_)
        rcases signVal_cases σ with hs | hs <;> rcases hc with rfl | rfl <;>
          rw [hs] at h1 ⊢ <;> linarith [cutHeight_pos]
    rcases r with p | p
    · exact Or.inl ⟨p, (hu p (hmem 1 p (hq.imp And.left id))).1 hq, rfl⟩
    · exact Or.inr ⟨p, (hl p (hmem (-1) p (hq.imp And.left id))).1 hq, rfl⟩
  · rintro ⟨r, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
    · exact (hu p (hP p hp)).2 hp
    · exact (hl p (hP' p hp)).2 hp

/-- A side of the ball with one annulus is the closure of its part off the annulus. -/
theorem closure_bandBall_rPlus {a e : ℝ} (h : a < e) :
    closure ((bandBall h).rPlus \ (bandBall h).annuli) = (bandBall h).rPlus := by
  refine subset_antisymm (closure_minimal sdiff_subset (bandBall h).isClosed_rPlus) fun q hq => ?_
  by_cases hA : q ∈ (bandBall h).annuli
  · rw [annuli_bandBall] at hA
    obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hq.1
      (by
        have := abs_lt.1 (abs_bandHeight_lt_one e)
        nlinarith [hq.2, hA.2.2])
    obtain rfl : t = e := strictMono_heightFun.injective (by
      have h1 := le_antisymm hA.2.2 hq.2
      rwa [val_band_two] at h1)
    refine mem_closure_of_tendsto (f := fun s : ℝ => band (z, s)) (b := 𝓝[>] t)
      (((band_isEmbedding.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
        t).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    refine ⟨⟨norm_bandPoint _, ?_⟩, fun hA' => ?_⟩
    · rw [val_band_two]; exact (bandHeight_lt_iff.2 hs).le
    · rw [annuli_bandBall] at hA'
      have h2 := hA'.2.2
      rw [val_band_two] at h2
      exact h2.not_gt (bandHeight_lt_iff.2 hs)
  · exact subset_closure ⟨hq, hA⟩

/-- The lower side of the ball with one annulus is the closure of its part off the annulus. -/
theorem closure_bandBall_rMinus {a e : ℝ} (h : a < e) :
    closure ((bandBall h).rMinus \ (bandBall h).annuli) = (bandBall h).rMinus := by
  refine subset_antisymm (closure_minimal sdiff_subset (bandBall h).isClosed_rMinus) fun q hq => ?_
  by_cases hA : q ∈ (bandBall h).annuli
  · rw [annuli_bandBall] at hA
    obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hq.1
      (by
        have := abs_lt.1 (abs_bandHeight_lt_one a)
        nlinarith [hq.2, hA.2.1])
    obtain rfl : t = a := strictMono_heightFun.injective (by
      have h1 := le_antisymm hq.2 hA.2.1
      rwa [val_band_two] at h1)
    refine mem_closure_of_tendsto (f := fun s : ℝ => band (z, s)) (b := 𝓝[<] t)
      (((band_isEmbedding.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
        t).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    refine ⟨⟨norm_bandPoint _, ?_⟩, fun hA' => ?_⟩
    · rw [val_band_two]; exact (bandHeight_lt_iff.2 hs).le
    · rw [annuli_bandBall] at hA'
      have h2 := hA'.2.1
      rw [val_band_two] at h2
      exact h2.not_gt (bandHeight_lt_iff.2 hs)
  · exact subset_closure ⟨hq, hA⟩

/-- A closed map commutes with the closure of the pieces of the two balls off their annuli. -/
theorem closure_image_sdiff {P P' A A' Q Q' B B' : Set (ClosedBall 3)}
    (hQ : P \ A = Q \ B) (hQ' : P' \ A' = Q' \ B') (hcl : closure (Q \ B) = Q)
    (hcl' : closure (Q' \ B') = Q') :
    closure (twoBallsMap '' (Sum.inl '' P ∪ Sum.inr '' P') \
        twoBallsMap '' (Sum.inl '' A ∪ Sum.inr '' A')) =
      twoBallsMap '' (Sum.inl '' Q ∪ Sum.inr '' Q') := by
  have he : Topology.IsClosedEmbedding twoBallsMap :=
    ((continuous_halfMap 1).sumElim (continuous_halfMap (-1))).isClosedEmbedding
      isEmbedding_twoBallsMap.injective
  rw [← image_sdiff he.injective, he.closure_image_eq]
  congr 1
  have e : (Sum.inl '' P ∪ Sum.inr '' P') \ (Sum.inl '' A ∪ Sum.inr '' A') =
      Sum.inl '' (P \ A) ∪ Sum.inr '' (P' \ A') := by
    ext (p | p) <;> simp
  rw [e, hQ, hQ', closure_union, Topology.IsClosedEmbedding.inl.closure_image_eq,
    Topology.IsClosedEmbedding.inr.closure_image_eq, hcl, hcl']

theorem cornerPair_rPlus_eq :
    closure ({q | (q ∈ lowBall.rPlus ∧ cutHeight ≤ |q.val 2|) ∨ q.val 2 = -cutHeight} \
      twoBallsMap '' cornerPair.annuli) = twoBallsMap '' cornerPair.rPlus := by
  rw [side_sdiff_eq_image (Or.inr rfl) (fun q hq => hq.1)
    (P := {p | ‖p.val‖ = 1 ∧ 0 ≤ p.val 2})
    (P' := (bandBall neg_sqrt_three_lt).rPlus)
    (fun p hp => (upper_mem_plus_iff hp).trans ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩)
    (fun p hp => (lower_mem_plus_iff hp).trans ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩)
    (fun p hp => hp.1) (fun p hp => hp.1),
    cornerPair, annuli_bandPair]
  refine closure_image_sdiff ?_ rfl (closure_bandBall_rPlus _) (closure_bandBall_rPlus _)
  have hw : 0 < bandHeight sideWidth := bandHeight_zero ▸ bandHeight_lt_iff.2 sideWidth_pos
  ext p
  simp only [annuli_bandBall, mem_sdiff, mem_ofPred_eq, bandHeight_neg]
  show _ ↔ (‖p.val‖ = 1 ∧ bandHeight sideWidth ≤ p.val 2) ∧ _
  constructor
  · rintro ⟨⟨hp, h0⟩, hA⟩
    refine ⟨⟨hp, ?_⟩, hA⟩
    by_contra hlt
    exact hA ⟨hp, by linarith, (not_le.1 hlt).le⟩
  · rintro ⟨⟨hp, h⟩, hA⟩
    exact ⟨⟨hp, hw.le.trans h⟩, hA⟩

theorem cornerPair_rMinus_eq :
    closure ({q | (q ∈ lowBall.rMinus ∧ cutHeight ≤ |q.val 2|) ∨ q.val 2 = cutHeight} \
      twoBallsMap '' cornerPair.annuli) = twoBallsMap '' cornerPair.rMinus := by
  rw [side_sdiff_eq_image (Or.inl rfl) (fun q hq => hq.1)
    (P := {p | ‖p.val‖ = 1 ∧ p.val 2 ≤ 0})
    (P' := (bandBall neg_sqrt_three_lt).rMinus)
    (fun p hp => (upper_mem_minus_iff hp).trans ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩)
    (fun p hp => (lower_mem_minus_iff hp).trans ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩)
    (fun p hp => hp.1) (fun p hp => hp.1),
    cornerPair, annuli_bandPair]
  refine closure_image_sdiff ?_ rfl (closure_bandBall_rMinus _) (closure_bandBall_rMinus _)
  have hw : 0 < bandHeight sideWidth := bandHeight_zero ▸ bandHeight_lt_iff.2 sideWidth_pos
  ext p
  simp only [annuli_bandBall, mem_sdiff, mem_ofPred_eq, bandHeight_neg]
  show _ ↔ (‖p.val‖ = 1 ∧ p.val 2 ≤ bandHeight (-sideWidth)) ∧ _
  rw [bandHeight_neg]
  constructor
  · rintro ⟨⟨hp, h0⟩, hA⟩
    refine ⟨⟨hp, ?_⟩, hA⟩
    by_contra hlt
    exact hA ⟨hp, (not_le.1 hlt).le, by linarith⟩
  · rintro ⟨⟨hp, h⟩, hA⟩
    exact ⟨⟨hp, by linarith⟩, hA⟩

/-- The lower ball's annulus goes onto the old annulus. -/
theorem halfMap_image_lowAnnulus :
    halfMap (-1) '' (bandBall neg_sqrt_three_lt).annuli = lowBall.annuli := by
  have hlo := bandHeight_nonneg sideWidth_pos.le
  have hhi : bandHeight sideWidth ≤ bandHeight (Real.sqrt 3) :=
    bandHeight_le_iff.2 (by linarith [neg_sqrt_three_lt])
  have e := halfMap_image_heights (-1) hlo hhi
  simp only [signVal_neg_one, neg_mul, one_mul, sq_bandHeight_sideWidth,
    sq_bandHeight_sqrt_three] at e
  have h1 := bandHeight_nonneg zero_le_one
  rw [annuli_bandBall, show {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ bandHeight (-Real.sqrt 3) ≤ x.val 2 ∧
      x.val 2 ≤ bandHeight (-sideWidth)} = {p | ‖p.val‖ = 1 ∧ bandHeight sideWidth ≤ -p.val 2 ∧
        -p.val 2 ≤ bandHeight (Real.sqrt 3)} by
    ext p; simp only [mem_ofPred_eq, bandHeight_neg]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, by linarith, by linarith⟩,
      fun ⟨a, b, c⟩ => ⟨a, by linarith, by linarith⟩⟩, e, lowBall, annuli_bandBall]
  ext q
  simp only [mem_ofPred_eq, bandHeight_neg]
  have hc := cutHeight_pos
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨a, ?_, ?_⟩
    · have : (-q.val 2) ^ 2 ≤ bandHeight 2 ^ 2 := by rw [neg_sq, sq_bandHeight_two]; linarith
      linarith [le_of_pow_le_pow_left₀ two_ne_zero (bandHeight_nonneg (by norm_num)) this]
    · have : bandHeight 1 ^ 2 ≤ (-q.val 2) ^ 2 := by rw [neg_sq, sq_bandHeight_one]; linarith
      linarith [le_of_pow_le_pow_left₀ two_ne_zero (by linarith) this]
  · rintro ⟨a, b, c⟩
    have h2 := cutHeight_lt_bandHeight_one
    have h3 := pow_le_pow_left₀ h1 (show bandHeight 1 ≤ -q.val 2 by linarith) 2
    have h4 := pow_le_pow_left₀ (show (0 : ℝ) ≤ -q.val 2 by linarith)
      (show -q.val 2 ≤ bandHeight 2 by linarith) 2
    rw [neg_sq, sq_bandHeight_one] at h3
    rw [neg_sq, sq_bandHeight_two] at h4
    exact ⟨a, by linarith, by linarith, by linarith⟩

/-- The circle in which the upper plane meets the sphere, as the band at parameter one half. -/
theorem range_band_half :
    range (fun z : Circle => band (z, 2⁻¹)) = {q | ‖q.val‖ = 1 ∧ q.val 2 = cutHeight} := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨norm_bandPoint _, val_band_two _⟩
  · rintro ⟨hn, h⟩
    obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn (by rw [h, sq_cutHeight]; norm_num)
    rw [val_band_two] at h
    obtain rfl : t = 2⁻¹ := strictMono_heightFun.injective h
    exact ⟨z, rfl⟩

/-- The longitude along that circle. -/
def rimLongitude : ↥{q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 = cutHeight} ≃ₜ Circle :=
  ((band_isEmbedding.comp (isEmbedding_prodMkLeft (2⁻¹ : ℝ))).toHomeomorph.trans
    (Homeomorph.setCongr range_band_half)).symm

theorem band_rimLongitude (q : ↥{q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 = cutHeight}) :
    band (rimLongitude q, 2⁻¹) = q :=
  congrArg Subtype.val (rimLongitude.symm_apply_apply q)

/-- The band about that circle, on the sphere on one side and on the plane on the other. -/
def cornerBand (a : ↥{q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 = cutHeight} × Icc (-1 : ℝ) 1) :
    ClosedBall 3 :=
  halfMap 1 (bandBetween (-sideWidth) sideWidth (rimLongitude a.1, (a.2 : ℝ)))

theorem isEmbedding_cornerBand : Topology.IsEmbedding cornerBand :=
  (isEmbedding_halfMap 1).comp ((isEmbedding_bandBetween neg_sideWidth_lt_sideWidth).comp
    (rimLongitude.isEmbedding.prodMap Topology.IsEmbedding.subtypeVal))

theorem cornerBand_zero (q : ↥{q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 = cutHeight}) :
    cornerBand (q, ⟨0, by norm_num⟩) = q := by
  conv_rhs => rw [← band_rimLongitude q]
  have e : bandBetween (-sideWidth) sideWidth (rimLongitude q, 0) = band (rimLongitude q, 0) := by
    simp [bandBetween]
  show halfMap 1 (bandBetween (-sideWidth) sideWidth (rimLongitude q, 0)) = _
  rw [e]
  have h0 : (band (rimLongitude q, (0 : ℝ))).val 2 = 0 := by rw [val_band_two]; exact bandHeight_zero
  have h2 := halfMap_lower (σ := 1) (norm_bandPoint (rimLongitude q, (0 : ℝ)))
    (p := band (rimLongitude q, 0)) (by rw [h0, mul_zero])
  refine ClosedBall.ext ?_
  ext i
  have hk : 2 * cutHeight = (Real.sqrt (1 + (2⁻¹ : ℝ) ^ 2))⁻¹ := by
    rw [cutHeight, bandHeight]; field_simp
  fin_cases i
  · simp [halfMap, halfPoint, band, bandPoint]
    exact Or.inl (by simpa using hk)
  · simp [halfMap, halfPoint, band, bandPoint]
    exact Or.inl (by simpa using hk)
  · refine h2.trans ?_
    rw [signVal_one, one_mul]
    exact (val_band_two (rimLongitude q, 2⁻¹)).symm

theorem range_cornerBand :
    range cornerBand = halfMap 1 '' (bandBall neg_sideWidth_lt_sideWidth).annuli := by
  ext q
  constructor
  · rintro ⟨⟨x, s⟩, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (rimLongitude x, (s : ℝ)), s.2, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, ⟨z, s⟩, hs, rfl⟩ := mem_iUnion.1 hp
    exact ⟨(rimLongitude.symm z, ⟨s, hs⟩), by simp [cornerBand, bandBall]⟩

/-- The map is smooth inside. -/
theorem contMDiffOn_twoBallsMap :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ twoBallsMap
      ((𝓡∂ 3).interior (ClosedBall 3 ⊕ ClosedBall 3)) := by
  intro p hp
  rw [ModelWithCorners.interior_disjointUnion, ClosedBall.interior_eq] at hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact contMDiffAt_sumElim_inl (contMDiffAt_halfMap 1 hx)
  · exact contMDiffAt_sumElim_inr (contMDiffAt_halfMap (-1) hx)

/-- The map keeps positive frames inside. -/
theorem isPositiveFrame_twoBallsMap {p : ClosedBall 3 ⊕ ClosedBall 3}
    (hp : p ∈ (𝓡∂ 3).interior (ClosedBall 3 ⊕ ClosedBall 3))
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (hv : IsPositiveFrame ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3)) p v) :
    IsPositiveFrame (ClosedBall.orientation 3) (twoBallsMap p)
      fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) twoBallsMap p (v k) := by
  rw [ModelWithCorners.interior_disjointUnion, ClosedBall.interior_eq] at hp
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact isPositiveFrame_sumElim_inl 1 hx hv
  · exact isPositiveFrame_sumElim_inr (-1) hx hv

end Sutured.Test
