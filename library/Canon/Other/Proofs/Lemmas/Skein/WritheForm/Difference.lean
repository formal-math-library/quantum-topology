import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Collapse
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Matching
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Shift

/-!
# Writhes of a link and of a flat link that differ in a chart

A link whose model lies between the floor and height one sixteenth and one whose model lies on
the floor, equal outside a slab, link the same with the shifts of either, but for what the first
has above the floor.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Skein.WritheForm

open FrameParity

lemma vertical_apply : vertical 0 = 0 ∧ vertical 1 = 0 ∧ vertical 2 = 1 := by
  simp [vertical]

/-- The linking number with a constant loop vanishes. -/
lemma linkingNumber_const {γ : ℝ → E3} {x : E3} (h : AreDisjointLoops γ fun _ => x) :
    linkingNumber h = 0 :=
  linkingNumber_eq_of_eq_intCast h (by simp [gaussLinkingIntegral, Matrix.det_fin_three])

lemma apply_smul_add_sub (q c : E3) (a : ℝ) (i : Fin 3) :
    (q + a • (c - q)) i = (1 - a) * q i + a * c i := by
  simp; ring

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3} {χ : E3 → ℝ} {ε : ℝ}
  {K : Set (TangentBundle (𝓡 3) E3)} {S S' : Set E3} {L N : FramedLink (𝓡 3) E3}
  {σ : Fin L.numComponents → ℤˣ} {σ' : Fin N.numComponents → ℤˣ}

/-- The factor that is one over the middle of the chart and zero beyond. -/
def overMiddle (q : E3) : ℝ := plateau (3 / 4) (7 / 8) (q 0) * plateau (3 / 4) (7 / 8) (q 1)

lemma contDiff_overMiddle : ContDiff ℝ ∞ overMiddle :=
  ((contDiff_plateau _ _).comp (by fun_prop)).mul ((contDiff_plateau _ _).comp (by fun_prop))

lemma overMiddle_mem_Icc (q : E3) : overMiddle q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (plateau_nonneg _ _ _) (plateau_nonneg _ _ _),
    mul_le_one₀ (plateau_le_one _ _ _) (plateau_nonneg _ _ _) (plateau_le_one _ _ _)⟩

/-- The cutoff round the floor of the chart. -/
def floorCutoff (ε : ℝ) (q : E3) : ℝ := overMiddle q * plateau (ε / 4) (ε / 2) (q 2)

/-- The cutoff round the height `ε` of the chart, zero up to `ε / 2`. -/
def shelfCutoff (ε : ℝ) (q : E3) : ℝ :=
  overMiddle q * (plateau (1 / 4) (3 / 8) (q 2) * Real.smoothTransition (4 * q 2 / ε - 2))

lemma contDiff_floorCutoff (ε : ℝ) : ContDiff ℝ ∞ (floorCutoff ε) :=
  contDiff_overMiddle.mul ((contDiff_plateau _ _).comp (by fun_prop))

lemma contDiff_shelfCutoff (ε : ℝ) : ContDiff ℝ ∞ (shelfCutoff ε) :=
  contDiff_overMiddle.mul (((contDiff_plateau _ _).comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma abs_lt_of_overMiddle_ne_zero {q : E3} (h : overMiddle q ≠ 0) :
    |q 0| < 7 / 8 ∧ |q 1| < 7 / 8 :=
  ⟨abs_lt_of_plateau_ne_zero (by norm_num) (by norm_num) (left_ne_zero_of_mul h),
    abs_lt_of_plateau_ne_zero (by norm_num) (by norm_num) (right_ne_zero_of_mul h)⟩

lemma overMiddle_eq_one {q : E3} (h0 : |q 0| ≤ 3 / 4) (h1 : |q 1| ≤ 3 / 4) : overMiddle q = 1 := by
  rw [overMiddle, plateau_eq_one (by norm_num) (by norm_num) h0,
    plateau_eq_one (by norm_num) (by norm_num) h1, one_mul]

lemma segment_mem_slab {q c : E3} {a h : ℝ} (hq : q ∈ slab a h) (hc : c ∈ slab a h) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) : q + w • (c - q) ∈ slab a h := by
  have key : ∀ i b, |q i| ≤ b → |c i| ≤ b → |(q + w • (c - q)) i| ≤ b := fun i b h1 h2 => by
    rw [apply_smul_add_sub]
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨c1, c2⟩ := abs_le.1 h2
    exact abs_le.2 ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩
  exact ⟨key 0 a hq.1 hc.1, key 1 a hq.2.1 hc.2.1, key 2 h hq.2.2 hc.2.2⟩

/-- The shifts of a link above the floor miss the flat link. -/
lemma ne_modifiedPush (hφ : IsPositiveEmbedding o φ) (hN : AgreesWith φ K S' N)
    (hL : AgreesWith φ K S L) (hz : ∀ q ∈ S ∩ modelBox, 0 ≤ q 2)
    (hz' : ∀ q ∈ S' ∩ modelBox, q 2 = 0)
    (hd : (S ∩ modelBox) \ slab (3 / 4) (1 / 2) = (S' ∩ modelBox) \ slab (3 / 4) (1 / 2))
    (hgL : IsGoodShift φ χ (S := S) L ε) {x : E3} (hx : x ∈ N.image)
    (j : Fin L.numComponents) (t : ℝ) : x ≠ modifiedPush φ χ ε (L.band j t) := by
  intro e
  by_cases hC : x ∈ φ '' slab (3 / 4) (1 / 2)
  · obtain ⟨q, hq, rfl⟩ := hC
    obtain ⟨p, hp, hpS, -, hqp⟩ :=
      hgL.chart j t q (slab_mono (by norm_num) le_rfl hq) e.symm
    have h1 := hz' q ⟨mem_piece_of_mem hφ hN (slab_subset_modelBox (by norm_num) (by norm_num) hq)
      hx, slab_subset_modelBox (by norm_num) (by norm_num) hq⟩
    have h2 := hz p ⟨hpS, slab_subset_modelBox (by norm_num) (by norm_num) hp⟩
    rw [hqp] at h1
    simp [vertical_apply.2.2] at h1
    linarith [hgL.pos]
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((mem_support_iff_of_agreesWith hL hN hd hC).2 hz)
    exact (hgL.linking i j).choose.apply_ne s t ((congrArg (·.proj) hs).trans e)

variable (hφ : IsPositiveEmbedding o φ) (hχ1 : ∀ q ∈ slab (9 / 10) (6 / 10), χ (φ q) = 1)
  (hL : AgreesWith φ K S L) (hN : AgreesWith φ K S' N)
  (hz : ∀ q ∈ S ∩ modelBox, 0 ≤ q 2 ∧ q 2 ≤ 1 / 16) (hz' : ∀ q ∈ S' ∩ modelBox, q 2 = 0)
  (hd : (S ∩ modelBox) \ slab (3 / 4) (1 / 2) = (S' ∩ modelBox) \ slab (3 / 4) (1 / 2))
  (hdir : ∀ p ∈ N.image, p ∉ φ '' slab (3 / 4) (1 / 2) →
    0 < ⟪velocityField L σ p, velocityField N σ' p⟫)
  (hgL : IsGoodShift φ χ (S := S) L ε)

include hφ hL hN hz hz' hd hdir hgL in
/-- The links of the components of the link with one shift exceed those of the flat link by the
linking of any loop in the slab through what the link has off the floor. -/
theorem sum_linkingMatrix_eq_add_loop (j : Fin L.numComponents)
    (hNj : ∀ k, AreDisjointLoops (N.curve k) fun t => modifiedPush φ χ ε (L.band j t))
    {d : ℝ → E3} (hdC : ∀ s, d s ∈ slab (3 / 4) (1 / 2))
    (hDj : AreDisjointLoops (fun s => φ (d s)) fun t => modifiedPush φ χ ε (L.band j t)) (e : ℤˣ)
    (hLd : ∀ i t q, q ∈ slab (3 / 4) (1 / 2) → φ q = L.curve i t → q 2 ≠ 0 →
      ∃ u : ℝ → ℝ, φ (d (u t)) = L.curve i t ∧ DifferentiableAt ℝ u t ∧
        (∀ᶠ x in 𝓝 t, L.curve i x = φ (d (u x))) ∧
        0 < ((σ i : ℤ) : ℝ) * ((e : ℤ) : ℝ) * deriv u t)
    (hdL : ∀ s, d s 2 ≠ 0 → φ (d s) ∈ L.image) (hdp : Periodic d 1)
    (hdinj : ∀ s s', d s 2 ≠ 0 → d s = d s' → ∃ n : ℤ, s' = s + n) :
    ∑ i, (σ i : ℤ) * (toSpatial L).linkingMatrix i j =
      (∑ k, (σ' k : ℤ) * linkingNumber (hNj k)) + (e : ℤ) * linkingNumber hDj := by
  have hC := isClosed_image_slab hφ (3 / 4) (1 / 2)
  set δ := fun t => modifiedPush φ χ ε (L.band j t)
  have hε := hgL.pos
  have havoid : ∀ (η : ℝ → E3) u q, floorCutoff ε q ≠ 0 → φ q = η u → ∀ w ∈ Icc (0 : ℝ) 1, ∀ t,
      δ t ≠ φ (q + (w * floorCutoff ε q) • (0 - q)) := by
    intro η u q hb _ w hw t he
    obtain ⟨h0, h1⟩ := abs_lt_of_overMiddle_ne_zero (left_ne_zero_of_mul hb)
    have h2 := abs_lt_of_plateau_ne_zero (by linarith) (by linarith) (right_ne_zero_of_mul hb)
    have hb01 : floorCutoff ε q ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (overMiddle_mem_Icc q).1 (plateau_nonneg _ _ _),
        mul_le_one₀ (overMiddle_mem_Icc q).2 (plateau_nonneg _ _ _) (plateau_le_one _ _ _)⟩
    have hmem := segment_mem_slab (a := 7 / 8) (h := ε / 2) (c := 0) ⟨h0.le, h1.le, h2.le⟩
      ⟨by norm_num, by norm_num, by simp; linarith⟩
      ⟨mul_nonneg hw.1 hb01.1, mul_le_one₀ hw.2 hb01.1 hb01.2⟩
    obtain ⟨p, hp, hpS, -, hqp⟩ := hgL.chart j t _ (slab_mono le_rfl (by linarith [hgL.lt]) hmem) he
    have h3 := (abs_le.1 hmem.2.2).2
    rw [hqp] at h3
    simp [vertical_apply.2.2] at h3
    linarith [(hz p ⟨hpS, slab_subset_modelBox (by norm_num) (by norm_num) hp⟩).1]
  have hcol : ∀ {η : ℝ → E3} (h : AreDisjointLoops η δ),
      ∃ h' : AreDisjointLoops δ fun u => collapse φ (floorCutoff ε) 0 (η u),
        linkingNumber h' = linkingNumber h := fun {η} h => by
    obtain ⟨h', e'⟩ := linkingNumber_collapse hφ h.symm h.contDiff_left (contDiff_floorCutoff ε)
      (isCompact_slab (7 / 8) (ε / 2)) (fun q hq => by
        by_contra hb
        obtain ⟨h0, h1⟩ := abs_lt_of_overMiddle_ne_zero (left_ne_zero_of_mul hb)
        exact hq ⟨h0.le, h1.le,
          (abs_lt_of_plateau_ne_zero (by linarith) (by linarith) (right_ne_zero_of_mul hb)).le⟩)
      (c := 0) (havoid η)
    exact ⟨h', e'.trans (linkingNumber_comm h)⟩
  choose hα hαe using fun i => hcol (hgL.linking i j).choose
  choose hβ hβe using fun k => hcol (hNj k)
  obtain ⟨hD, hDe⟩ := hcol hDj
  have hone : ∀ q ∈ slab (3 / 4) (1 / 2), q 2 = 0 →
      collapse φ (floorCutoff ε) 0 (φ q) = φ 0 := fun q hq h2 => by
    refine collapse_of_eq_one hφ.1.injective ?_
    rw [floorCutoff, overMiddle_eq_one hq.1 hq.2.1, one_mul,
      plateau_eq_one (by linarith) (by linarith) (by rw [h2, abs_zero]; linarith)]
  let D : ℝ → TangentBundle (𝓡 3) E3 := fun s => tangentMap (𝓡 3) (𝓡 3) φ ⟨d s, vertical⟩
  have hband : ∀ s i t, φ (d s) = L.curve i t → L.band i t = D s := fun s i t he =>
    (eq_tangentMap_of_mem_support hφ.1 hL (mem_iUnion.2 ⟨i, t, rfl⟩)
      (slab_subset_modelBox (by norm_num) (by norm_num) (hdC s)) he.symm).2
  have key := sum_linkingNumber_eq_add_loop (σ := σ) (σ' := σ') (c := φ 0) hC
    (fun z hz => mem_support_iff_of_agreesWith hL hN hd hz) hdir
    (P := fun z => collapse φ (floorCutoff ε) 0 z.proj) hα hβ (D := D)
    (fun s => congrArg (fun p : E3 => tangentMap (𝓡 3) (𝓡 3) φ ⟨p, vertical⟩) (hdp s))
    (fun s => ⟨d s, hdC s, rfl⟩) hD e
    (fun k s hC' => by
      obtain ⟨q, hq, hqe⟩ := hC'
      have hqb := slab_subset_modelBox (by norm_num) (by norm_num) hq
      show collapse φ _ 0 (N.curve k s) = _
      rw [← hqe]
      exact hone q hq (hz' q ⟨mem_piece_of_mem hφ hN hqb
        (hqe ▸ FramedLink.mem_image.2 ⟨k, s, rfl⟩), hqb⟩))
    (fun i t hC' hne => by
      obtain ⟨q, hq, hqe⟩ := hC'
      obtain ⟨u, hu, hud, hev, hsgn⟩ := hLd i t q hq hqe fun h2 => hne (by
        show collapse φ _ 0 (L.curve i t) = _
        rw [← hqe]; exact hone q hq h2)
      exact ⟨u, (hband _ i t hu).symm, hud, hev.mono fun x hx => congrArg _ hx, hsgn⟩)
    (fun s hne => by
      obtain ⟨i, t, ht⟩ := exists_curve_eq (hdL s fun h2 => hne (hone _ (hdC s) h2))
      exact ⟨i, t, hband s i t ht.symm⟩)
    (fun s hne hmem => hne (hone _ (hdC s) (hz' _ ⟨mem_piece_of_mem hφ hN
      (slab_subset_modelBox (by norm_num) (by norm_num) (hdC s)) hmem,
      slab_subset_modelBox (by norm_num) (by norm_num) (hdC s)⟩)))
    (fun s s' hne he => hdinj s s' (fun h2 => hne (hone _ (hdC s) h2)) (hφ.1.injective he))
  refine (Finset.sum_congr rfl fun i _ => congrArg ((σ i : ℤ) * ·)
    ((hgL.linking i j).choose_spec.symm.trans (hαe i).symm)).trans (key.trans ?_)
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => congrArg ((σ' k : ℤ) * ·) (hβe k))
    (congrArg ((e : ℤ) * ·) hDe)

include hφ hχ1 hL hN hz hz' hd hdir hgL in
/-- A component of the flat link links the shifts of either link the same. -/
theorem sum_linkingNumber_shift_eq (hgN : IsGoodShift φ χ (S := S') N ε)
    (k : Fin N.numComponents)
    (hkL : ∀ j, AreDisjointLoops (N.curve k) fun t => modifiedPush φ χ ε (L.band j t)) :
    ∑ j, (σ j : ℤ) * linkingNumber (hkL j) =
      ∑ l, (σ' l : ℤ) * (toSpatial N).linkingMatrix k l := by
  have hC := isClosed_image_slab hφ (3 / 4) (1 / 2)
  have hε := hgL.pos
  have hε' := hgL.lt
  have hb01 : ∀ q, shelfCutoff ε q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨mul_nonneg (overMiddle_mem_Icc q).1
        (mul_nonneg (plateau_nonneg _ _ _) (Real.smoothTransition.nonneg _)),
      mul_le_one₀ (overMiddle_mem_Icc q).2
        (mul_nonneg (plateau_nonneg _ _ _) (Real.smoothTransition.nonneg _))
        (mul_le_one₀ (plateau_le_one _ _ _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _))⟩
  have hsupp : ∀ q, shelfCutoff ε q ≠ 0 → q ∈ slab (7 / 8) (3 / 8) ∧ ε / 2 < q 2 := fun q hb => by
    obtain ⟨h0, h1⟩ := abs_lt_of_overMiddle_ne_zero (left_ne_zero_of_mul hb)
    refine ⟨⟨h0.le, h1.le, (abs_lt_of_plateau_ne_zero (by norm_num) (by norm_num)
      (left_ne_zero_of_mul (right_ne_zero_of_mul hb))).le⟩, ?_⟩
    by_contra hle
    refine right_ne_zero_of_mul (right_ne_zero_of_mul hb) (Real.smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, div_le_iff₀ hε]
    linarith
  set c : E3 := ε • vertical
  have hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = ε := by simp [c, vertical]
  have havoid : ∀ (η : ℝ → E3) u q, shelfCutoff ε q ≠ 0 → φ q = η u → ∀ w ∈ Icc (0 : ℝ) 1, ∀ t,
      N.curve k t ≠ φ (q + (w * shelfCutoff ε q) • (c - q)) := by
    intro η u q hb _ w hw t he
    obtain ⟨hmem, h2⟩ := hsupp q hb
    have ha : w * shelfCutoff ε q ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hw.1 (hb01 q).1, mul_le_one₀ hw.2 (hb01 q).1 (hb01 q).2⟩
    have hmem' := segment_mem_slab (c := c) hmem
      ⟨by norm_num [hc], by norm_num [hc], by rw [hc.2.2, abs_of_pos hε]; linarith⟩ ha
    have hbox := slab_subset_modelBox (by norm_num) (by norm_num) hmem'
    have h0 := hz' _ ⟨mem_piece_of_mem hφ hN hbox (he ▸ FramedLink.mem_image.2 ⟨k, t, rfl⟩), hbox⟩
    rw [apply_smul_add_sub, hc.2.2] at h0
    rcases eq_or_lt_of_le ha.2 with h1 | h1 <;> nlinarith [ha.1]
  have hcol : ∀ {η : ℝ → E3} (h : AreDisjointLoops (N.curve k) η),
      ∃ h' : AreDisjointLoops (N.curve k) fun u => collapse φ (shelfCutoff ε) c (η u),
        linkingNumber h' = linkingNumber h := fun {η} h =>
    linkingNumber_collapse hφ h h.contDiff_right (contDiff_shelfCutoff ε)
      (isCompact_slab (7 / 8) (3 / 8)) (fun q hq => by_contra fun hb => hq (hsupp q hb).1)
      (havoid η)
  have hone : ∀ p ∈ slab (3 / 4) (1 / 2), 0 ≤ p 2 → p 2 ≤ 1 / 16 →
      collapse φ (shelfCutoff ε) c (φ (p + ε • vertical)) = φ c := fun p hp h0 h1 => by
    refine collapse_of_eq_one hφ.1.injective ?_
    have e0 : (p + ε • vertical) 0 = p 0 := by simp [vertical]
    have e1 : (p + ε • vertical) 1 = p 1 := by simp [vertical]
    have e2 : (p + ε • vertical) 2 = p 2 + ε := by simp [vertical]
    rw [shelfCutoff, overMiddle_eq_one (e0.symm ▸ hp.1) (e1.symm ▸ hp.2.1), one_mul, e2,
      plateau_eq_one (by norm_num) (by norm_num) (by rw [abs_of_nonneg] <;> linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith),
      one_mul]
  have hin : ∀ {S₀ : Set E3} {L₀ : FramedLink (𝓡 3) E3}, AgreesWith φ K S₀ L₀ →
      (∀ q ∈ S₀ ∩ modelBox, 0 ≤ q 2 ∧ q 2 ≤ 1 / 16) → ∀ i t,
      L₀.curve i t ∈ φ '' slab (3 / 4) (1 / 2) →
        collapse φ (shelfCutoff ε) c (modifiedPush φ χ ε (L₀.band i t)) = φ c := by
    intro S₀ L₀ h₀ hz₀ i t ⟨p, hp, hpe⟩
    have hpb := slab_subset_modelBox (by norm_num) (by norm_num) hp
    obtain ⟨h1, h2⟩ := hz₀ p ⟨mem_piece_of_mem hφ h₀ hpb
      (hpe ▸ FramedLink.mem_image.2 ⟨i, t, rfl⟩), hpb⟩
    rw [modifiedPush_chart hφ hχ1 (slab_mono (by norm_num) (by norm_num) hp) ε hpe.symm]
    exact hone p hp h1 h2
  choose hα hαe using fun j => hcol (hkL j)
  choose hβ hβe using fun l => hcol (hgN.linking k l).choose
  set z₀ : TangentBundle (𝓡 3) E3 := tangentMap (𝓡 3) (𝓡 3) φ ⟨0, vertical⟩
  have hz₀ : collapse φ (shelfCutoff ε) c (modifiedPush φ χ ε z₀) = φ c := by
    have h := hone 0 ⟨by norm_num, by norm_num, by norm_num⟩ (by simp) (by simp)
    rwa [← modifiedPush_chart hφ hχ1 (p := 0) ⟨by norm_num, by norm_num, by norm_num⟩ ε
      (x := z₀) rfl] at h
  have hD : AreDisjointLoops (N.curve k)
      fun _ : ℝ => collapse φ (shelfCutoff ε) c (modifiedPush φ χ ε z₀) := by
    refine ⟨(contDiff_curve N k).of_le (by simp), contDiff_const, N.periodic_curve k, fun _ => rfl,
      fun t _ => ?_⟩
    rw [hz₀]
    intro he
    have hbox : c ∈ modelBox := slab_subset_modelBox (a := 1 / 2) (h := 1 / 2) (by norm_num)
      (by norm_num) ⟨by norm_num [hc], by norm_num [hc], by rw [hc.2.2, abs_of_pos hε]; linarith⟩
    have := hz' c ⟨mem_piece_of_mem hφ hN hbox (he ▸ FramedLink.mem_image.2 ⟨k, t, rfl⟩), hbox⟩
    linarith [hc.2.2]
  have key := sum_linkingNumber_eq_add_loop (σ := σ) (σ' := σ') (c := φ c) hC
    (fun z hz => mem_support_iff_of_agreesWith hL hN hd hz) hdir
    (P := fun z => collapse φ (shelfCutoff ε) c (modifiedPush φ χ ε z)) hα hβ (D := fun _ => z₀)
    (fun _ => rfl) (fun _ => ⟨0, ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩) hD 1
    (hin hN fun q hq => by rw [hz' q hq]; norm_num)
    (fun i t hC' hne => absurd (hin hL hz i t hC') hne)
    (fun _ h => absurd hz₀ h) (fun _ h => absurd hz₀ h) (fun _ _ h => absurd hz₀ h)
  simp only [hαe, hβe, linkingNumber_const hD, mul_zero, add_zero] at key
  rw [key]
  exact Finset.sum_congr rfl fun l _ => by rw [(hgN.linking k l).choose_spec]

end Canon.Skein.WritheForm

end
