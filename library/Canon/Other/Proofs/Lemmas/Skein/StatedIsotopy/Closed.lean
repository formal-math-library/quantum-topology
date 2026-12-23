import Canon.Other.Proofs.Lemmas.Skein.Stated.Circle
import Canon.Other.Proofs.Lemmas.Skein.Stated.Turnback
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The closed smoothings as stated tangles are made of round circles

Smooth families of vertically framed links in a slab are isotopies of the stated tangles they
give. So over the half plane one smoothing of the closed crossing and the circle that completes a
turnback are isotopic to the small circle, and the other smoothing to two circles, one of which
is a trivial loop added to the other.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

open Closure

/-- A smooth family of vertical links in the slab gives an isotopy of closed tangles. -/
lemma closedTangle_isotopyStep {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {hv : IsVertical L} {hz : ∀ i t, |(L.band i t).proj 2| < 1} {hv' : IsVertical L'}
    {hz' : ∀ i t, |(L'.band i t).proj 2| < 1} (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (r : Fin L.numComponents → Bool) (U W : Fin L.numComponents → ℝ × ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (hU : ∀ i, ContDiff ℝ ∞ (U i)) (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hZ : ContDiff ℝ ∞ Z)
    (hZ1 : ∀ p, |Z p| < 1)
    (hb : ∀ s, IsFramedLinkBand fun i =>
      vband (fun t => U i (s, t)) (fun t => W i (s, t)) fun t => Z (s, t))
    (h0 : ∀ i t, (L.band i t).proj = pt (U i (0, t)) (W i (0, t)) (Z (0, t)))
    (h1 : ∀ i t, pt (U i (1, t)) (W i (1, t)) (Z (1, t)) =
      (L'.band (e i) (if r i then -t else t)).proj) :
    (closedTangle L hv hz).IsotopyStep (closedTangle L' hv' hz') := by
  refine ⟨Equiv.refl (Fin 0), fun i => i.elim0, ⟨e, r,
    fun i p => spacePoint (pt (U i p) (W i p) (Z p)), fun i => i.elim0, fun i => ?_,
    fun i => i.elim0, fun s => ?_, fun i t => ?_, fun i => i.elim0, fun i t => ?_,
    fun i => i.elim0⟩, fun i => i.elim0⟩
  · refine ((contMDiff_spaceToThickening.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_vband (hU i) (hW i) hZ)).congr fun p => ?_
    exact (tangentMap_spaceToThickening _).symm
  · have h := (closedTangle ⟨L.numComponents, _, hb s⟩ (fun _ _ => rfl)
      (fun i t => by simpa [vband, lift] using hZ1 (s, t))).isTangleBand
    refine Eq.mp ?_ h
    congr 1
    funext i
    exact i.elim0
  · exact congrArg spacePoint (h0 i t).symm
  · exact congrArg spacePoint (h1 i t)

/-- Circles with centres `(a i, 0)` and radii `k i` in the coordinates `(u, w)`, started at the
turns `δ i`. -/
lemma isFramedLinkBand_round {n : ℕ} (a k δ : Fin n → ℝ) (hk : ∀ i, 0 < k i)
    (h : ∀ i j, i ≠ j → k i + k j < |a i - a j|) :
    IsFramedLinkBand fun i => vband (fun t => a i + k i * sn (t + δ i))
      (fun t => k i * cn (t + δ i)) fun _ => 0 := by
  refine isFramedLinkBand_vband
    (fun i => contDiff_const.add (contDiff_const.mul
      (contDiff_sn.comp (contDiff_id.add contDiff_const))))
    (fun i => contDiff_const.mul (contDiff_cn.comp (contDiff_id.add contDiff_const)))
    (fun _ => contDiff_const) (fun i t => by
      simp [show t + 1 + δ i = t + δ i + 1 by ring, sn_add_one, cn_add_one])
    (fun i j s t hu hw _ => ?_) fun i t => ?_
  · obtain rfl : i = j := by
      by_contra hne
      have := h i j hne
      have h₁ := abs_le.1 (abs_sin_le_one (2 * π * (s + δ i)))
      have h₂ := abs_le.1 (abs_sin_le_one (2 * π * (t + δ j)))
      rw [← sn] at h₁ h₂
      have : |a i - a j| ≤ k i + k j := by
        rw [abs_le]
        constructor <;> nlinarith [hk i, hk j]
      linarith
    obtain ⟨m, hm⟩ := exists_eq_add_int
      (show sn (s + δ i) = sn (t + δ i) from mul_left_cancel₀ (hk i).ne' (by linarith))
      (mul_left_cancel₀ (hk i).ne' hw)
    exact ⟨rfl, m, by linarith⟩
  · have hu : HasDerivAt (fun x => a i + k i * sn (x + δ i)) _ t :=
      (((hasDerivAt_sn (t + δ i)).comp_add_const t (δ i)).const_mul (k i)).const_add (a i)
    have hw : HasDerivAt (fun x => k i * cn (x + δ i)) _ t :=
      ((hasDerivAt_cn (t + δ i)).comp_add_const t (δ i)).const_mul (k i)
    rw [hu.deriv, hw.deriv]
    by_contra hne
    simp [pi_ne_zero, (hk i).ne'] at hne
    have := sn_sq_add_cn_sq (t + δ i)
    rw [hne.1, hne.2] at this
    norm_num at this

/-- Round circles in a horizontal plane, framed vertically. -/
def roundLink {n : ℕ} (a k δ : Fin n → ℝ) (hk : ∀ i, 0 < k i)
    (h : ∀ i j, i ≠ j → k i + k j < |a i - a j|) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := n
  band i := vband (fun t => a i + k i * sn (t + δ i)) (fun t => k i * cn (t + δ i)) fun _ => 0
  isFramedLinkBand := isFramedLinkBand_round a k δ hk h

lemma isVertical_roundLink {n : ℕ} (a k δ : Fin n → ℝ) (hk : ∀ i, 0 < k i)
    (h : ∀ i j, i ≠ j → k i + k j < |a i - a j|) : IsVertical (roundLink a k δ hk h) :=
  fun _ _ => rfl

/-- Round circles as a stated tangle. -/
def roundStated {n : ℕ} (a k δ : Fin n → ℝ) (hk : ∀ i, 0 < k i)
    (h : ∀ i j, i ≠ j → k i + k j < |a i - a j|) : StatedTangle (EuclideanHalfSpace 2) :=
  closedTangle (roundLink a k δ hk h) (isVertical_roundLink a k δ hk h) fun _ _ => by
    simp [roundLink, vband, lift]

/-- Round circles move linearly to round circles in the same order. -/
lemma roundStated_isotopyStep {n : ℕ} {a k δ a' k' δ' : Fin n → ℝ} {hk : ∀ i, 0 < k i}
    {h : ∀ i j, i ≠ j → k i + k j < |a i - a j|} {hk' : ∀ i, 0 < k' i}
    {h' : ∀ i j, i ≠ j → k' i + k' j < |a' i - a' j|}
    (hord : ∀ i j, a i < a j → a' i < a' j) :
    (roundStated a k δ hk h).IsotopyStep (roundStated a' k' δ' hk' h') := by
  let mid (x y : Fin n → ℝ) (s : ℝ) (i : Fin n) : ℝ :=
    (1 - smoothTransition s) * x i + smoothTransition s * y i
  have hmid : ∀ x y i, ContDiff ℝ ∞ fun p : ℝ × ℝ => mid x y p.1 i := fun x y i =>
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_const).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have hpos : ∀ s i, 0 < mid k k' s i := fun s i => by
    rcases (smoothTransition.nonneg s).lt_or_eq with hs | hs
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [smoothTransition.le_one s]) (hk i).le) (mul_pos hs (hk' i))
    · simp only [mid, ← hs]; simpa using hk i
  have hsep : ∀ s i j, a i < a j → mid k k' s i + mid k k' s j < mid a a' s j - mid a a' s i := by
    intro s i j hij
    have hne : i ≠ j := fun e => hij.ne (congrArg a e)
    have h1 := h i j hne
    have h2 := h' i j hne
    rw [abs_of_nonpos (by linarith)] at h1
    rw [abs_of_nonpos (by linarith [hord i j hij])] at h2
    simp only [mid]
    rcases (smoothTransition.nonneg s).lt_or_eq with hs | hs
    · nlinarith [smoothTransition.le_one s]
    · rw [← hs]; linarith
  unfold roundStated
  refine closedTangle_isotopyStep (Equiv.refl _) (fun _ => false)
    (fun i p => mid a a' p.1 i + mid k k' p.1 i * sn (p.2 + mid δ δ' p.1 i))
    (fun i p => mid k k' p.1 i * cn (p.2 + mid δ δ' p.1 i)) (fun _ => 0)
    (fun i => (hmid a a' i).add ((hmid k k' i).mul (contDiff_sn.comp
      (contDiff_snd.add (hmid δ δ' i)))))
    (fun i => (hmid k k' i).mul (contDiff_cn.comp (contDiff_snd.add (hmid δ δ' i))))
    contDiff_const (fun _ => by simp)
    (fun s => isFramedLinkBand_round (mid a a' s) (mid k k' s) (mid δ δ' s) (hpos s) fun i j hij =>
      ?_)
    (fun i t => ?_) fun i t => ?_
  · rcases lt_trichotomy (a i) (a j) with hl | hl | hl
    · have := hsep s i j hl
      rw [abs_of_nonpos (by linarith [hpos s i, hpos s j])]
      linarith
    · have := h i j hij
      rw [hl, sub_self, abs_zero] at this
      linarith [hk i, hk j]
    · have := hsep s j i hl
      rw [abs_of_nonneg (by linarith [hpos s i, hpos s j])]
      linarith
  · simp [roundLink, mid, vband, lift]
  · simp [roundLink, mid, vband, lift]
    rfl

/-- A round circle with centre `(a, 0)` and radius `k` in the coordinates `(u, w)`. -/
def roundCircle (a k δ : ℝ) (hk : 0 < k) : StatedTangle (EuclideanHalfSpace 2) :=
  roundStated (n := 1) (fun _ => a) (fun _ => k) (fun _ => δ) (fun _ => hk) fun i j h =>
    absurd (Subsingleton.elim i j) h

lemma roundCircle_isIsotopic_smallCircle (a k δ : ℝ) (hk : 0 < k) :
    (roundCircle a k δ hk).IsIsotopic smallCircleStated := by
  have h2 : (0 : ℝ) < 1 / √2 := by positivity
  refine Relation.EqvGen.trans _ (roundCircle 0 (1 / √2) (1 / 8) h2) _
    (.rel _ _ (roundStated_isotopyStep fun i j h => absurd h (lt_irrefl _))) (.rel _ _ ?_)
  unfold roundCircle roundStated smallCircleStated
  refine closedTangle_isotopyStep (Equiv.refl _) (fun _ => true)
    (fun _ p => 1 / √2 * sn (p.2 + 1 / 8)) (fun _ p => 1 / √2 * cn (p.2 + 1 / 8)) (fun _ => 0)
    (fun _ => contDiff_const.mul (contDiff_sn.comp (contDiff_snd.add contDiff_const)))
    (fun _ => contDiff_const.mul (contDiff_cn.comp (contDiff_snd.add contDiff_const)))
    contDiff_const (fun _ => by simp)
    (fun _ => ?_) (fun _ _ => ?_) fun _ t => ?_
  · have h := isFramedLinkBand_round (n := 1) (fun _ => 0) (fun _ => 1 / √2) (fun _ => 1 / 8)
      (fun _ => h2) fun i j h => absurd (Subsingleton.elim i j) h
    simp only [zero_add] at h
    exact h
  · simp [roundLink, vband, lift]
  · have e : 2 * π * (t + 1 / 8) = 2 * π * t + π / 4 := by ring
    simp only [smallCircle, vband, lift, if_true, pt_eq_iff, and_true, sn, cn, e, mul_neg,
      sin_neg, cos_neg, sin_add, cos_add, sin_pi_div_four, cos_pi_div_four]
    have h2' : √(2 : ℝ) ≠ 0 := by positivity
    constructor <;> field_simp <;> ring

/-- The single smoothing of the closed crossing is isotopic to a round circle. -/
lemma oneCircle_isIsotopic_smallCircle :
    (closedTangle oneCircle isVertical_oneCircle abs_height_oneCircle).IsIsotopic
      smallCircleStated := by
  refine Relation.EqvGen.trans _ _ _ (.rel _ _ ?_)
    (roundCircle_isIsotopic_smallCircle 0 4 0 four_pos)
  unfold roundCircle roundStated
  refine closedTangle_isotopyStep (Equiv.refl _) (fun _ => false)
    (fun _ p => oneU (smoothTransition p.1) p.2) (fun _ p => oneW (smoothTransition p.1) p.2)
    (fun _ => 0) (fun _ => ?_) (fun _ => ?_) contDiff_const (fun _ => by simp)
    (fun s => isFramedLinkBand_one (smoothTransition.nonneg s) (smoothTransition.le_one s))
    (fun _ _ => by simp [oneCircle, vband, lift]) fun _ t => ?_
  · exact ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_ucoord.comp contDiff_snd)).add ((smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_const.mul (contDiff_sn.comp contDiff_snd)))
  · exact (contDiff_cn.comp contDiff_snd).mul
      (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        (contDiff_mcoord.comp contDiff_snd)).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const))
  · simp [roundLink, vband, lift, oneU, oneW, mul_comm]

/-- A round circle far from the origin in the model box. -/
def farCircle : StatedTangle (EuclideanHalfSpace 2) := roundCircle 9 4 0 four_pos

/-- The far circle together with a circle of radius `1/2` about the origin. -/
def farPair : StatedTangle (EuclideanHalfSpace 2) :=
  roundStated ![9, 0] ![4, 1 / √2] ![0, 0]
    (fun i => by fin_cases i <;> simp)
    fun i j h => by
      have : 1 / √2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_sqrt.2 one_le_two)
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
        (simp only [one_div] at this; simp; linarith)

/-- The two smoothing circles of the closed crossing are isotopic to the pair. -/
lemma twoCircles_isIsotopic_farPair :
    (closedTangle twoCircles isVertical_twoCircles abs_height_twoCircles).IsIsotopic farPair := by
  have hs : ∀ i j : Fin 2, i ≠ j → ![(4 : ℝ), 4] i + ![(4 : ℝ), 4] j <
      |![(9 : ℝ), -9] i - ![(9 : ℝ), -9] j| := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num
  have hk : ∀ i : Fin 2, (0 : ℝ) < ![(4 : ℝ), 4] i := fun i => by fin_cases i <;> norm_num
  refine Relation.EqvGen.trans _ (roundStated ![9, -9] ![4, 4] ![-(1 / 4), 1 / 4] hk hs) _
    (.rel _ _ ?_) (.rel _ _ (roundStated_isotopyStep fun i j h => ?_))
  · unfold roundStated
    refine closedTangle_isotopyStep (Equiv.refl _) ![false, true]
      (fun i p => ![1, -1] i * twoU (smoothTransition p.1) p.2) (fun _ p => 4 * sn p.2)
      (fun _ => 0) (fun _ => contDiff_const.mul (((contDiff_const.sub
        (smoothTransition.contDiff.comp contDiff_fst)).mul
        ((contDiff_twoSq.comp contDiff_snd).sqrt fun p => (twoSq_pos p.2).ne')).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul
          (contDiff_const.sub (contDiff_const.mul (contDiff_cn.comp contDiff_snd))))))
      (fun _ => contDiff_const.mul (contDiff_sn.comp contDiff_snd)) contDiff_const
      (fun _ => by simp)
      (fun s => isFramedLinkBand_two (smoothTransition.nonneg s) (smoothTransition.le_one s))
      (fun i t => by simp [twoCircles, vband, lift]) fun i t => ?_
    simp only [roundLink, vband, lift]
    revert i
    refine Fin.forall_fin_two.2 ⟨pt_eq_iff.2 ⟨?_, ?_, rfl⟩, pt_eq_iff.2 ⟨?_, ?_, rfl⟩⟩
    · change (1 : ℝ) * twoU (smoothTransition 1) t = 9 + 4 * sn (t + -(1 / 4))
      rw [smoothTransition.one, sn_sub_quarter, twoU]; ring
    · change 4 * sn t = 4 * cn (t + -(1 / 4))
      rw [cn_sub_quarter]
    · change (-1 : ℝ) * twoU (smoothTransition 1) t = -9 + 4 * sn (-t + 1 / 4)
      rw [smoothTransition.one, sn_quarter_sub, twoU]; ring
    · change 4 * sn t = 4 * cn (-t + 1 / 4)
      rw [cn_quarter_sub]
  · revert h; fin_cases i <;> fin_cases j <;> norm_num

/-- The pair is a trivial loop added to the far circle. -/
lemma isStatedTrivialLoop_farPair :
    IsStatedTrivialLoop (ManifoldOrientation.halfSpace 2) farCircle farPair := by
  refine ⟨expChart, 1 / 2, 1 / 2, isPositivePlaneChart_expChart, isColumn_expChart ?_, ?_, ?_⟩
  · rw [farCircle, roundCircle, roundStated, support_closedTangle, Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, e⟩
    obtain rfl : q = p := spaceToThickening_injective e
    rw [FramedLink.mem_image] at hp
    obtain ⟨i, t, rfl⟩ := hp
    have := (abs_lt_two_of_mem_modelBox (u := 9 + 4 * sn (t + 0)) (w := 4 * cn (t + 0)) (z := 0)
      hq).1
    have h₁ := abs_le.1 (abs_sin_le_one (2 * π * (t + 0)))
    rw [← sn] at h₁
    rw [abs_lt] at this
    linarith
  · rw [farPair, farCircle, roundCircle, roundStated, roundStated, support_closedTangle,
      support_closedTangle, columnPiece_expChart, ← image_union]
    congr 1
    have hU : (roundLink (n := 1) (fun _ => 0) (fun _ => 1 / √2) (fun _ => 0)
        (fun _ => by positivity) fun i j h => absurd (Subsingleton.elim i j) h).image =
        unknotModel ∩ modelBox := by
      have hsub : unknotModel ⊆ modelBox := fun q ⟨hq, hq2⟩ i => by
        fin_cases i
        · show |q 0| < 1
          exact abs_lt.2 ⟨by nlinarith [sq_nonneg (q 1)], by nlinarith [sq_nonneg (q 1)]⟩
        · show |q 1| < 1
          exact abs_lt.2 ⟨by nlinarith [sq_nonneg (q 0)], by nlinarith [sq_nonneg (q 0)]⟩
        · show |q 2| < 1
          rw [hq2]
          norm_num
      rw [inter_eq_left.2 hsub]
      ext p
      simp only [FramedLink.mem_image, roundLink, vband, lift]
      have h2 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
      have hne : √(2 : ℝ) ≠ 0 := by positivity
      constructor
      · rintro ⟨i, t, rfl⟩
        refine ⟨?_, by simp⟩
        simp only [pt_zero, pt_one]
        field_simp
        nlinarith [sn_sq_add_cn_sq (t + 0)]
      · rintro ⟨h, hz⟩
        obtain ⟨t, hs, hc⟩ := exists_sn_cn (S := √2 * (p 0 - p 1)) (C := √2 * (p 0 + p 1))
          (by nlinarith)
        refine ⟨⟨0, Nat.one_pos⟩, t, ?_⟩
        rw [exists_pt p, pt_eq_iff, add_zero, hs, hc, hz]
        refine ⟨?_, ?_, rfl⟩ <;> field_simp
        ring
    rw [← hU]
    ext p
    simp [FramedLink.mem_image, roundLink, Fin.exists_fin_two]
  · rw [farPair, farCircle, roundCircle, roundStated, roundStated, statedEnds_closedTangle,
      statedEnds_closedTangle]
    simp [columnEnds]

/-- The closed crossing and its closed smoothings form a triple over the half plane. -/
lemma isStatedKauffmanTriple_closure :
    IsStatedKauffmanTriple (ManifoldOrientation.halfSpace 2)
      (closedTangle kink isVertical_kink abs_height_kink)
      (closedTangle twoCircles isVertical_twoCircles abs_height_twoCircles)
      (closedTangle oneCircle isVertical_oneCircle abs_height_oneCircle) := by
  have agrees : ∀ {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hv : IsVertical L)
      (hz : ∀ i t, |(L.band i t).proj 2| < 1) {S : Set (EuclideanSpace ℝ (Fin 3))},
      L.image \ modelBox = outer → L.image ∩ modelBox = S ∩ modelBox →
      AgreesInColumn (expChart ∘ Canon.Skein.planePoint) modelBox (1 / 2) (1 / 2)
        (spacePoint '' outer) ∅ S ∅ (closedTangle L hv hz) := fun hv hz S ho hi => by
    refine ⟨?_, ?_⟩
    · rw [support_closedTangle, columnPiece_expChart, ← image_union, ← ho,
        ← hi, sdiff_union_inter]
    · rw [statedEnds_closedTangle]
      simp [columnEnds]
  refine ⟨expChart, 1 / 2, 1 / 2, spacePoint '' outer, ∅, isPositivePlaneChart_expChart, ?_,
    agrees _ _ kink_image_diff_modelBox kink_image_inter_modelBox,
    agrees _ _ twoCircles_image_diff_modelBox twoCircles_image_inter_modelBox,
    agrees _ _ oneCircle_image_diff_modelBox oneCircle_image_inter_modelBox⟩
  refine isColumn_expChart ?_
  rw [image_image]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
  obtain rfl : p = q := spaceToThickening_injective e
  rw [← kink_image_diff_modelBox] at hq
  exact hq.2 hp

/-- The horizontal coordinates of the circle that completes a turnback, at stage `σ` of its
rounding. -/
def turnX (σ t : ℝ) : ℝ :=
  (1 - σ) * Real.log (1 - cos (2 * π * t) / 2) - σ * (cos (2 * π * t) / √2)

/-- The second horizontal coordinate of that circle. -/
def turnV (σ t : ℝ) : ℝ := (1 - σ) * turnY (2 * π * t) + σ * (sin (2 * π * t) / √2)

lemma contDiff_turnAngle : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π * p.2 :=
  contDiff_const.mul contDiff_snd

lemma contDiff_turnX : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnX (smoothTransition p.1) p.2 :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
    ((contDiff_const.sub ((contDiff_cos.comp contDiff_turnAngle).div_const 2)).log
      fun p => (by linarith [cos_le_one (2 * π * p.2)] :
        (0 : ℝ) < 1 - cos (2 * π * p.2) / 2).ne')).sub
    ((smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_cos.comp contDiff_turnAngle).div_const _))

lemma contDiff_turnV : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnV (smoothTransition p.1) p.2 :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
    (contDiff_turnY.comp contDiff_turnAngle)).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_sin.comp contDiff_turnAngle).div_const _))

lemma turnV_pos_iff {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (t : ℝ) :
    (0 < sin (2 * π * t) → 0 < turnV σ t) ∧ (sin (2 * π * t) < 0 → turnV σ t < 0) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  constructor <;> intro h <;> rcases h₀.lt_or_eq with hs | hs
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith)
      (turnWidth_pos (by linarith)).le) (mul_pos hs (div_pos h h2))
  · simpa [turnV, turnY, ← hs] using turnWidth_pos (show 0 < 2 * sin (2 * π * t) by linarith)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (turnWidth_neg (by linarith)).le) (mul_neg_of_pos_of_neg hs (div_neg_of_neg_of_pos h h2))
  · simpa [turnV, turnY, ← hs] using turnWidth_neg (show 2 * sin (2 * π * t) < 0 by linarith)

lemma turnX_lt {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {s t : ℝ}
    (h : cos (2 * π * s) < cos (2 * π * t)) : turnX σ t < turnX σ s := by
  have hl : Real.log (1 - cos (2 * π * t) / 2) < Real.log (1 - cos (2 * π * s) / 2) :=
    Real.log_lt_log (by linarith [cos_le_one (2 * π * t)]) (by linarith)
  have hd : cos (2 * π * s) / √2 < cos (2 * π * t) / √2 :=
    div_lt_div_of_pos_right h (by positivity)
  simp only [turnX]
  rcases h₀.lt_or_eq with hs | hs
  · nlinarith
  · rw [← hs]; linarith

lemma isFramedLinkBand_turn {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (z : ℝ → ℝ)
    (hz : ContDiff ℝ ∞ z) (hzp : ∀ t, z (t + 1) = z t) :
    IsFramedLinkBand fun _ : Fin 1 => vband (fun t => turnX σ t - turnV σ t)
      (fun t => turnX σ t + turnV σ t) z := by
  have hX : ContDiff ℝ ∞ (turnX σ) := (contDiff_const.mul
    ((contDiff_const.sub ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 2)).log
      fun t => (by linarith [cos_le_one (2 * π * t)] :
        (0 : ℝ) < 1 - cos (2 * π * t) / 2).ne')).sub
    (contDiff_const.mul ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _))
  have hV : ContDiff ℝ ∞ (turnV σ) := (contDiff_const.mul
    (contDiff_turnY.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul ((contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _))
  refine isFramedLinkBand_vband (fun _ => hX.sub hV) (fun _ => hX.add hV) (fun _ => hz)
    (fun _ t => ?_) (fun i j s t hu hw _ => ⟨Subsingleton.elim i j, ?_⟩) fun _ t => ?_
  · simp [turnX, turnV, turnY, mul_add, cos_add_two_pi, sin_add_two_pi, hzp]
  · have hXe : turnX σ s = turnX σ t := by linarith
    have hVe : turnV σ s = turnV σ t := by linarith
    have hc : cos (2 * π * s) = cos (2 * π * t) := by
      rcases lt_trichotomy (cos (2 * π * s)) (cos (2 * π * t)) with h | h | h
      exacts [absurd hXe (turnX_lt h₀ h₁ h).ne', h, absurd hXe (turnX_lt h₀ h₁ h).ne]
    refine exists_eq_add_int ?_ hc
    have hsq : sn s ^ 2 = sn t ^ 2 := by
      simp only [sn]
      rw [sin_sq, sin_sq, hc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    have ps := turnV_pos_iff h₀ h₁ s
    have pt' := turnV_pos_iff h₀ h₁ t
    simp only [sn] at e ⊢
    rcases lt_trichotomy (sin (2 * π * t)) 0 with h | h | h
    · linarith [pt'.2 h, ps.1 (by linarith)]
    · linarith
    · linarith [pt'.1 h, ps.2 (by linarith)]
  · have hθ : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t :=
      ((hasDerivAt_id' t).const_mul (2 * π)).congr_deriv (by ring)
    have hpos : 0 < 1 - cos (2 * π * t) / 2 := by linarith [cos_le_one (2 * π * t)]
    have dX : HasDerivAt (turnX σ) (sin (2 * π * t) * (2 * π) *
        ((1 - σ) / (2 * (1 - cos (2 * π * t) / 2)) + σ / √2)) t := by
      refine ((((((hasDerivAt_cos _).comp t hθ).div_const 2).const_sub 1).log hpos.ne').const_mul
        (1 - σ)).sub ((((hasDerivAt_cos _).comp t hθ).div_const √2).const_mul σ) |>.congr_deriv ?_
      simp only [Function.comp_apply]
      field_simp
      ring
    have hfac : 0 < (1 - σ) / (2 * (1 - cos (2 * π * t) / 2)) + σ / √2 := by
      have : (0 : ℝ) < √2 := by positivity
      rcases h₀.lt_or_eq with hs | hs
      · exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith) (by linarith)) (div_pos hs this)
      · rw [← hs]; simpa using div_pos one_pos (mul_pos two_pos hpos)
    have hd := (hV.differentiable (by simp) t).hasDerivAt
    have d1 : HasDerivAt (fun t => turnX σ t - turnV σ t) _ t := dX.sub hd
    have d2 : HasDerivAt (fun t => turnX σ t + turnV σ t) _ t := dX.add hd
    rw [d1.deriv, d2.deriv]
    by_contra hne
    push Not at hne
    have hX0 : sin (2 * π * t) = 0 := by
      by_contra h
      exact mul_ne_zero (mul_ne_zero h (show 2 * π ≠ 0 by positivity)) hfac.ne' (by linarith)
    have dV : HasDerivAt (turnV σ) (cos (2 * π * t) * (2 * π) * ((1 - σ) + σ / √2)) t :=
      ((((hasDerivAt_turnY hX0).comp t hθ).const_mul (1 - σ)).add
        ((((hasDerivAt_sin _).comp t hθ).div_const √2).const_mul σ)).congr_deriv (by ring)
    rw [dV.deriv, hX0, zero_mul, zero_mul] at hne
    have hc : cos (2 * π * t) ≠ 0 := fun hc => by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [hX0, hc] at this
      norm_num at this
    suffices (1 - σ) + σ / √2 ≠ 0 from
      mul_ne_zero (mul_ne_zero hc (show 2 * π ≠ 0 by positivity)) this (by linarith [hne.2])
    have : (0 : ℝ) < √2 := by positivity
    rcases h₁.lt_or_eq with hs | hs
    · exact (add_pos_of_pos_of_nonneg (by linarith) (div_nonneg h₀ this.le)).ne'
    · rw [hs]; simp [this.ne']

/-- The circle that completes a turnback, as a link in space. -/
def turnLink : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := 1
  band _ := vband (fun t => turnX 0 t - turnV 0 t) (fun t => turnX 0 t + turnV 0 t)
    fun t => -turnY (2 * π * t)
  isFramedLinkBand := isFramedLinkBand_turn le_rfl zero_le_one _
    (contDiff_turnY.comp (contDiff_const.mul contDiff_id)).neg
    fun t => by simp [turnY, mul_add, sin_add_two_pi]

lemma abs_turnY_lt (θ : ℝ) : |turnY θ| < 1 :=
  (abs_turnWidth_le _).trans_lt (by norm_num)

lemma turnStated_eq : turnStated = closedTangle turnLink (fun _ _ => rfl)
    (fun _ t => by simpa [turnLink, vband, lift] using abs_turnY_lt (2 * π * t)) := by
  unfold turnStated closedTangle
  congr 2
  funext _ t
  have hpos : 0 < 1 - cos (2 * π * t) / 2 := by linarith [cos_le_one (2 * π * t)]
  refine framedPoint_ext (Prod.ext (Subtype.ext ?_) ?_) rfl
  · show (halfPlanePoint !₂[1 - cos (2 * π * t) / 2, turnY (2 * π * t), 0]).1 =
      (expChart (planePoint (turnLink.band _ t).proj)).1
    rw [val_halfPlanePoint (by simpa using hpos.le), val_expChart]
    ext i
    fin_cases i <;> simp [turnLink, vband, lift, planePoint, turnX, turnV, Real.exp_log hpos]
  · show 1 / 2 - turnY (2 * π * t) / 2 = 1 / 2 + 1 / 2 * (turnLink.band _ t).proj 2
    simp [turnLink, vband, lift]
    ring

/-- The circle that completes a turnback is isotopic to the small circle. -/
lemma turnStated_isIsotopic_smallCircle : turnStated.IsIsotopic smallCircleStated := by
  rw [turnStated_eq]
  refine Relation.EqvGen.trans _ (roundCircle 0 1 (5 / 8) one_pos) _ (.rel _ _ ?_)
    (roundCircle_isIsotopic_smallCircle 0 1 (5 / 8) one_pos)
  unfold roundCircle roundStated
  refine closedTangle_isotopyStep (Equiv.refl _) (fun _ => false)
    (fun _ p => turnX (smoothTransition p.1) p.2 - turnV (smoothTransition p.1) p.2)
    (fun _ p => turnX (smoothTransition p.1) p.2 + turnV (smoothTransition p.1) p.2)
    (fun p => -((1 - smoothTransition p.1) * turnY (2 * π * p.2)))
    (fun _ => contDiff_turnX.sub contDiff_turnV) (fun _ => contDiff_turnX.add contDiff_turnV)
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_turnY.comp contDiff_turnAngle)).neg (fun p => ?_) (fun s => ?_)
    (fun _ t => by simp [turnLink, vband, lift]) fun _ t => ?_
  · have h := abs_turnY_lt (2 * π * p.2)
    rw [abs_neg, abs_mul, abs_of_nonneg (by linarith [smoothTransition.le_one p.1])]
    nlinarith [smoothTransition.nonneg p.1, abs_nonneg (turnY (2 * π * p.2))]
  · exact isFramedLinkBand_turn (smoothTransition.nonneg s) (smoothTransition.le_one s)
      (fun t => -((1 - smoothTransition s) * turnY (2 * π * t)))
      (contDiff_const.mul (contDiff_turnY.comp (contDiff_const.mul contDiff_id))).neg
      fun t => by simp [turnY, mul_add, sin_add_two_pi]
  · have e : 2 * π * (t + 5 / 8) = 2 * π * t + π / 4 + π := by ring
    simp only [roundLink, vband, lift, pt_eq_iff, turnX, turnV, smoothTransition.one, sn, cn, e,
      Bool.false_eq_true, if_false, sin_add, cos_add, sin_pi_div_four,
      cos_pi_div_four, sin_pi, cos_pi]
    have h2 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
    have hne : √(2 : ℝ) ≠ 0 := by positivity
    refine ⟨?_, ?_, by simp⟩ <;> field_simp <;> ring_nf <;> rw [h2] <;> ring

end Canon.Skein

end
