import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Straightening cross-cuts of a convex body in the plane

Finitely many disjoint cross-cuts of a convex body, no two with the same pair of ends and none
with both ends on a segment of the frontier, are carried onto straight segments by one
homeomorphism of the plane that is the identity outside the interior of the body; two such families
with the same ends thus differ by such a homeomorphism, also if ends lie on a segment of the
frontier. By the Alexander trick it is isotopic to the identity through others of the same kind.
-/

noncomputable section

open Set Metric Bornology Function Topology
open scoped Real unitInterval ComplexConjugate

namespace Canon

/-- A cross-cut of a plane set: an arc with its ends on the frontier and its other points in the
interior. -/
structure IsConvexCrossCut (K : Set ℂ) (γ : ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  zero_mem : γ 0 ∈ frontier K
  one_mem : γ 1 ∈ frontier K
  mapsTo : MapsTo γ (Ioo 0 1) (interior K)

/-- Two cross-cuts of a convex body with the same ends differ by a homeomorphism of the plane that
is the identity outside the interior of the body. -/
theorem exists_homeomorph_crossCut {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) {γ δ : ℝ → ℂ} (hγ : IsConvexCrossCut K γ)
      (hδ : IsConvexCrossCut K δ)
    (h₀ : γ 0 = δ 0) (h₁ : γ 1 = δ 1) :
    ∃ χ : ℂ ≃ₜ ℂ, (∀ x, x ∉ interior K → χ x = x) ∧ ∀ t ∈ Icc (0 : ℝ) 1, χ (γ t) = δ t := by
  obtain ⟨h, hi, -, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hKi hKc.isBounded
  have push : ∀ {η : ℝ → ℂ}, IsConvexCrossCut K η → IsDiscArc (h ∘ η) := by
    intro η hη
    refine ⟨h.continuous.comp_continuousOn hη.continuousOn, h.injective.comp_injOn hη.injOn,
      mem_sphere_zero_iff_norm.1 ?_, mem_sphere_zero_iff_norm.1 ?_, fun t ht => ?_⟩
    · rw [← hf]; exact mem_image_of_mem _ hη.zero_mem
    · rw [← hf]; exact mem_image_of_mem _ hη.one_mem
    · rw [← hi]; exact mem_image_of_mem _ (hη.mapsTo ht)
  obtain ⟨χ, hχ, hχγ⟩ := exists_homeomorph_discArc (push hγ) (push hδ)
    (congrArg h h₀) (congrArg h h₁)
  refine ⟨(h.trans χ).trans h.symm, fun x hx => ?_, fun t ht => ?_⟩
  · show h.symm (χ (h x)) = x
    rw [hχ _ (not_lt.1 fun hlt => hx (h.injective.mem_set_image.1
      (hi.symm ▸ mem_ball_zero_iff.2 hlt))), h.symm_apply_apply]
  · show h.symm (χ ((h ∘ γ) t)) = δ t
    rw [hχγ t ht]; exact h.symm_apply_apply _

/-- The straight arc between two points. -/
def segmentArc (p q : ℂ) (t : ℝ) : ℂ := (1 - t) • p + t • q

lemma segmentArc_image_Ioo (p q : ℂ) : segmentArc p q '' Ioo 0 1 = openSegment ℝ p q :=
  (openSegment_eq_image ℝ p q).symm

lemma isConvexCrossCut_segmentArc {K : Set ℂ} {p q : ℂ} (hp : p ∈ frontier K) (hq : q ∈ frontier K)
    (hne : p ≠ q) (hseg : openSegment ℝ p q ⊆ interior K) :
      IsConvexCrossCut K (segmentArc p q) := by
  refine ⟨by unfold segmentArc; fun_prop, fun s _ t _ h => ?_, by simpa [segmentArc],
    by simpa [segmentArc], fun t ht => hseg (segmentArc_image_Ioo p q ▸ mem_image_of_mem _ ht)⟩
  have : (s - t) • (q - p) = 0 := by
    have e : ∀ u, segmentArc p q u = p + u • (q - p) := fun u => by
      rw [segmentArc, smul_sub, sub_smul, one_smul]; abel
    rw [e, e, add_right_inj] at h
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne.symm))

/-- The signed distance from the line through `a` and `b`, up to a positive factor. -/
def lineHeight (a b x : ℂ) : ℝ := ((x - a) * conj (b - a)).im

lemma lineHeight_combo (a b p q : ℂ) (t : ℝ) :
    lineHeight a b ((1 - t) • p + t • q) =
      (1 - t) * lineHeight a b p + t * lineHeight a b q := by
  simp only [lineHeight, Complex.real_smul, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma continuous_lineHeight (a b : ℂ) : Continuous (lineHeight a b) := by
  unfold lineHeight; fun_prop

lemma eq_segmentArc_of_lineHeight_eq_zero {a b x : ℂ} (hne : a ≠ b)
    (h : lineHeight a b x = 0) : x = segmentArc a b ((x - a) / (b - a)).re := by
  have hne' : b - a ≠ 0 := sub_ne_zero.2 hne.symm
  have him : ((x - a) / (b - a)).im = 0 := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.im_mul_ofReal]
    rw [show ((x - a) * conj (b - a)).im = 0 from h, zero_mul]
  have hr : (((x - a) / (b - a)).re : ℂ) = (x - a) / (b - a) :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
  simp only [segmentArc, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, hr]
  field_simp
  ring

lemma convex_lineHeight_nonneg (a b : ℂ) (sg : ℝ) : Convex ℝ {x | 0 ≤ sg * lineHeight a b x} := by
  intro p hp q hq u v hu hv huv
  simp only [mem_ofPred_eq] at hp hq ⊢
  rw [show u = 1 - v by linarith, lineHeight_combo]
  nlinarith [mul_nonneg hu hp, mul_nonneg hv hq]

lemma lineHeight_pos_of_mem_interior {a b : ℂ} (hne : a ≠ b) {sg : ℝ} (hσ : sg ≠ 0) {x : ℂ}
    (hx : x ∈ interior {y | 0 ≤ sg * lineHeight a b y}) : 0 < sg * lineHeight a b x := by
  refine (interior_subset hx : x ∈ {y | 0 ≤ sg * lineHeight a b y}).lt_of_ne fun h0 => ?_
  set n : ℂ := Complex.I * (b - a) with hn
  have hc : Continuous fun s : ℝ => x - (s * sg : ℝ) • n := by fun_prop
  have hev := (hc.tendsto 0).eventually (by
    simpa using isOpen_interior.mem_nhds hx :
      ∀ᶠ y in 𝓝 (x - ((0 : ℝ) * sg) • n), y ∈ interior {y | 0 ≤ sg * lineHeight a b y})
  obtain ⟨s, hs, hs0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have hle : 0 ≤ sg * lineHeight a b (x - (s * sg) • n) :=
    (interior_subset hs : _ ∈ {y | 0 ≤ sg * lineHeight a b y})
  have hd : 0 < Complex.normSq (b - a) := Complex.normSq_pos.2 (sub_ne_zero.2 hne.symm)
  have e : lineHeight a b (x - (s * sg) • n) =
      lineHeight a b x - s * sg * Complex.normSq (b - a) := by
    simp only [hn, lineHeight, Complex.normSq_apply, Complex.real_smul, Complex.mul_im,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e, mul_sub, ← h0] at hle
  nlinarith [mul_pos (mem_Ioi.1 hs0) (mul_pos (mul_self_pos.2 hσ) hd)]

/-- Finitely many disjoint cross-cuts of a convex body are straightened by one homeomorphism. -/
theorem exists_homeomorph_crossCuts_segments {ι : Type*} (s : Finset ι) {K : Set ℂ}
    (hK : Convex ℝ K) (hKc : IsCompact K) {γ : ι → ℝ → ℂ} (hγ : ∀ i ∈ s, IsConvexCrossCut K (γ i))
    (hseg : ∀ i ∈ s, openSegment ℝ (γ i 0) (γ i 1) ⊆ interior K)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬(γ i 0 = γ j 0 ∧ γ i 1 = γ j 1) ∧
      ¬(γ i 0 = γ j 1 ∧ γ i 1 = γ j 0)) :
    ∃ χ : ℂ ≃ₜ ℂ, (∀ x, x ∉ interior K → χ x = x) ∧
      ∀ i ∈ s, χ '' (γ i '' Ioo 0 1) = openSegment ℝ (γ i 0) (γ i 1) := by
  classical
  induction s using Finset.strongInduction generalizing K γ with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨Homeomorph.refl _, fun _ _ => rfl, by simp⟩
    set a := γ i 0 with ha
    set b := γ i 1 with hb
    have hab : a ≠ b := fun h => zero_ne_one
      ((hγ i hi).injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
    have hmid : segmentArc a b (1 / 2) ∈ interior K :=
      hseg i hi (segmentArc_image_Ioo a b ▸ mem_image_of_mem _ ⟨by norm_num, by norm_num⟩)
    have hKcl : IsClosed K := hKc.isClosed
    have hfront : ∀ {z}, z ∈ frontier K → z ∈ K ∧ z ∉ interior K := fun hz => by
      rwa [hKcl.frontier_eq] at hz
    obtain ⟨χ₀, hχ₀, hχ₀γ⟩ := exists_homeomorph_crossCut hK hKc ⟨_, hmid⟩ (hγ i hi)
      (isConvexCrossCut_segmentArc (hγ i hi).zero_mem (hγ i hi).one_mem hab (hseg i hi))
      (by simp [segmentArc]) (by simp [segmentArc])
    have hmapsInt : ∀ {x}, x ∈ interior K → χ₀ x ∈ interior K := fun {x} hx => by
      by_contra h
      have := hχ₀ _ h
      rw [χ₀.injective this] at h
      exact h hx
    have himage_i : χ₀ '' (γ i '' Ioo 0 1) = openSegment ℝ a b := by
      rw [image_image, ← segmentArc_image_Ioo]
      exact image_congr fun t ht => hχ₀γ t (Ioo_subset_Icc_self ht)
    -- the points of the body on the line lie on the segment
    have hline : ∀ x ∈ K, lineHeight a b x = 0 → x ∈ openSegment ℝ a b ∨ x = a ∨ x = b := by
      intro x hx h0
      have hxe := eq_segmentArc_of_lineHeight_eq_zero hab h0
      set u := ((x - a) / (b - a)).re
      rcases lt_trichotomy u 0 with hu | hu | hu
      · refine absurd ?_ (hfront (hγ i hi).zero_mem).2
        refine hK.openSegment_interior_self_subset_interior hmid hx ?_
        set θ := (1 / 2) / (1 / 2 - u) with hθd
        have hθ : θ * (1 / 2 - u) = 1 / 2 := div_mul_cancel₀ _ (by linarith)
        have hθ0 : 0 < θ := div_pos (by norm_num) (by linarith)
        have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
        refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
        have hθ' : (θ : ℂ) * (1 / 2 - (u : ℂ)) = 1 / 2 := by
          have := congrArg ((↑) : ℝ → ℂ) hθ
          push_cast at this
          exact this
        rw [hxe]; simp only [segmentArc, Complex.real_smul, ← ha]
        push_cast
        linear_combination (a - b) * hθ'
      · right; left; rw [hxe, hu]; simp [segmentArc]
      rcases lt_trichotomy u 1 with hu1 | hu1 | hu1
      · left; rw [hxe, ← segmentArc_image_Ioo]; exact mem_image_of_mem _ ⟨hu, hu1⟩
      · right; right; rw [hxe, hu1]; simp [segmentArc]
      · refine absurd ?_ (hfront (hγ i hi).one_mem).2
        refine hK.openSegment_interior_self_subset_interior hmid hx ?_
        set θ := (1 / 2) / (u - 1 / 2) with hθd
        have hθ : θ * (u - 1 / 2) = 1 / 2 := div_mul_cancel₀ _ (by linarith)
        have hθ0 : 0 < θ := div_pos (by norm_num) (by linarith)
        have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
        refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
        have hθ' : (θ : ℂ) * ((u : ℂ) - 1 / 2) = 1 / 2 := by
          have := congrArg ((↑) : ℝ → ℂ) hθ
          push_cast at this
          exact this
        rw [hxe]; simp only [segmentArc, Complex.real_smul, ← hb]
        push_cast
        linear_combination (b - a) * hθ'
    set γ' : ι → ℝ → ℂ := fun j => χ₀ ∘ γ j
    have hend : ∀ j ∈ s, γ' j 0 = γ j 0 ∧ γ' j 1 = γ j 1 := fun j hj =>
      ⟨hχ₀ _ (hfront (hγ j hj).zero_mem).2, hχ₀ _ (hfront (hγ j hj).one_mem).2⟩
    -- each other cross-cut stays on one side of the line
    have hside : ∀ j ∈ s, j ≠ i → ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 0 < sg * lineHeight a b (γ' j t) := by
      intro j hj hji
      have hne : ∀ t ∈ Ioo (0 : ℝ) 1, lineHeight a b (γ' j t) ≠ 0 := by
        intro t ht h0
        have hint : χ₀ (γ j t) ∈ interior K := hmapsInt ((hγ j hj).mapsTo ht)
        rcases hline _ (interior_subset hint) h0 with h | h | h
        · change χ₀ (γ j t) ∈ openSegment ℝ a b at h
          rw [← himage_i, χ₀.injective.mem_set_image] at h
          exact disjoint_left.1 (hd j hj i hi hji) (mem_image_of_mem _ ht) h
        · exact (hfront (hγ i hi).zero_mem).2 (show a ∈ interior K from h ▸ hint)
        · exact (hfront (hγ i hi).one_mem).2 (show b ∈ interior K from h ▸ hint)
      have hpre : IsPreconnected ((fun t => lineHeight a b (γ' j t)) '' Ioo 0 1) :=
        isPreconnected_Ioo.image _ ((continuous_lineHeight a b).comp_continuousOn
          (χ₀.continuous.comp_continuousOn ((hγ j hj).continuousOn.mono Ioo_subset_Icc_self)))
      rcases hpre.subset_or_subset isOpen_Ioi isOpen_Iio
          (Set.disjoint_left.2 fun x (hx : (0:ℝ) < x) (hx' : x < 0) => lt_asymm hx hx') (by
            rintro _ ⟨t, ht, rfl⟩
            exact (hne t ht).lt_or_gt.symm) with h | h
      · exact ⟨1, .inl rfl, fun t ht => by rw [one_mul]; exact h (mem_image_of_mem _ ht)⟩
      · exact ⟨-1, .inr rfl, fun t ht => by
          rw [neg_one_mul]; exact neg_pos.2 (h (mem_image_of_mem _ ht))⟩
    -- straighten the cross-cuts on one side
    have half : ∀ sg : ℝ, sg ≠ 0 → ∀ r : Finset ι, r ⊂ s → (∀ j ∈ r, j ≠ i) →
        (∀ j ∈ r, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < sg * lineHeight a b (γ' j t)) →
        ∃ χ : ℂ ≃ₜ ℂ, (∀ x, ¬(x ∈ interior K ∧ 0 < sg * lineHeight a b x) → χ x = x) ∧
          ∀ j ∈ r, χ '' (γ' j '' Ioo 0 1) = openSegment ℝ (γ j 0) (γ j 1) := by
      intro sg hσ r hrs hri hpos
      set K' := K ∩ {x | 0 ≤ sg * lineHeight a b x} with hK'
      have hint' : interior K' ⊆ {x | x ∈ interior K ∧ 0 < sg * lineHeight a b x} := by
        rw [hK', interior_inter]
        exact fun x hx => ⟨hx.1, lineHeight_pos_of_mem_interior hab hσ hx.2⟩
      have hint : {x | x ∈ interior K ∧ 0 < sg * lineHeight a b x} ⊆ interior K' :=
        interior_maximal (fun x hx => ⟨interior_subset hx.1, le_of_lt hx.2⟩)
          (isOpen_interior.inter
            (isOpen_lt continuous_const ((continuous_lineHeight a b).const_smul sg)))
      have hK'c : IsCompact K' :=
        hKc.inter_right (isClosed_le continuous_const ((continuous_lineHeight a b).const_smul sg))
      have hnn : ∀ j ∈ r, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ sg * lineHeight a b (γ' j t) := by
        intro j hj t ht
        have hc : ContinuousOn (fun t => sg * lineHeight a b (γ' j t)) (Icc 0 1) :=
          continuousOn_const.mul ((continuous_lineHeight a b).comp_continuousOn
            (χ₀.continuous.comp_continuousOn (hγ j (hrs.subset hj)).continuousOn))
        rw [← closure_Ioo zero_ne_one] at ht hc
        exact le_on_closure (f := fun _ => 0) (fun u hu => (hpos j hj u hu).le)
          continuousOn_const hc ht
      have hfr' : ∀ z, z ∈ K → z ∉ interior K → 0 ≤ sg * lineHeight a b z → z ∈ frontier K' := by
        intro z hz hzi hpos
        rw [hK'c.isClosed.frontier_eq]
        exact ⟨⟨hz, hpos⟩, fun h => hzi (hint' h).1⟩
      obtain ⟨χ, hχ, hχγ⟩ := ih r hrs (hK.inter (convex_lineHeight_nonneg a b sg)) hK'c
        (γ := γ') (fun j hj => by
          obtain ⟨e0, e1⟩ := hend j (hrs.subset hj)
          have hjc := hγ j (hrs.subset hj)
          refine ⟨χ₀.continuous.comp_continuousOn hjc.continuousOn,
            χ₀.injective.comp_injOn hjc.injOn, ?_, ?_,
            fun t ht => hint ⟨hmapsInt (hjc.mapsTo ht), hpos j hj t ht⟩⟩
          · rw [e0]
            exact hfr' _ (hfront hjc.zero_mem).1 (hfront hjc.zero_mem).2
              (e0 ▸ hnn j hj 0 (left_mem_Icc.2 zero_le_one))
          · rw [e1]
            exact hfr' _ (hfront hjc.one_mem).1 (hfront hjc.one_mem).2
              (e1 ▸ hnn j hj 1 (right_mem_Icc.2 zero_le_one)))
        (fun j hj => by
          obtain ⟨e0, e1⟩ := hend j (hrs.subset hj)
          have hjc := hγ j (hrs.subset hj)
          have h0 := hnn j hj 0 (left_mem_Icc.2 zero_le_one)
          have h1 := hnn j hj 1 (right_mem_Icc.2 zero_le_one)
          rw [e0] at h0; rw [e1] at h1; rw [e0, e1]
          rintro z hz
          refine hint ⟨hseg j (hrs.subset hj) hz, ?_⟩
          rw [← segmentArc_image_Ioo] at hz
          obtain ⟨u, hu, rfl⟩ := hz
          rw [segmentArc, lineHeight_combo]
          by_contra hle
          push Not at hle
          have hz0 : sg * lineHeight a b (γ j 0) = 0 := by nlinarith [hu.1, hu.2]
          have hz1 : sg * lineHeight a b (γ j 1) = 0 := by nlinarith [hu.1, hu.2]
          have hends : ∀ z ∈ frontier K, lineHeight a b z = 0 → z = a ∨ z = b := fun z hz h =>
            (hline z (hfront hz).1 h).resolve_left fun h' => (hfront hz).2 (hseg i hi h')
          have q0 := hends _ hjc.zero_mem ((mul_eq_zero.1 hz0).resolve_left hσ)
          have q1 := hends _ hjc.one_mem ((mul_eq_zero.1 hz1).resolve_left hσ)
          have hjne : γ j 0 ≠ γ j 1 := fun h => zero_ne_one
            (hjc.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
          obtain ⟨p0, p1⟩ := hpair j (hrs.subset hj) i hi (hri j hj)
          rcases q0 with q0 | q0 <;> rcases q1 with q1 | q1
          · exact hjne (q0.trans q1.symm)
          · exact p0 ⟨q0, q1⟩
          · exact p1 ⟨q0, q1⟩
          · exact hjne (q0.trans q1.symm))
        (fun j hj k hk hne => by
          simp only [γ', image_comp]
          exact disjoint_image_of_injective χ₀.injective
            (hd j (hrs.subset hj) k (hrs.subset hk) hne))
        (fun j hj k hk hne => by
          obtain ⟨e0, e1⟩ := hend j (hrs.subset hj)
          obtain ⟨f0, f1⟩ := hend k (hrs.subset hk)
          rw [e0, e1, f0, f1]
          exact hpair j (hrs.subset hj) k (hrs.subset hk) hne)
      refine ⟨χ, fun x hx => hχ x fun h => hx (hint' h), fun j hj => ?_⟩
      obtain ⟨e0, e1⟩ := hend j (hrs.subset hj)
      rw [← e0, ← e1]
      exact hχγ j hj
    let P : ι → Prop := fun j => ∀ t ∈ Ioo (0 : ℝ) 1, 0 < lineHeight a b (γ' j t)
    have hsub : ∀ Q : ι → Prop, (s.erase i).filter Q ⊂ s := fun Q =>
      lt_of_le_of_lt (Finset.filter_subset Q _) (Finset.erase_ssubset hi)
    obtain ⟨χp, hp, hpγ⟩ := half 1 one_ne_zero _ (hsub P)
      (fun j hj => Finset.ne_of_mem_erase (Finset.mem_filter.1 hj).1)
      (fun j hj t ht => by rw [one_mul]; exact (Finset.mem_filter.1 hj).2 t ht)
    obtain ⟨χm, hm, hmγ⟩ := half (-1) (by norm_num) (s.erase i \ (s.erase i).filter P)
      (lt_of_le_of_lt Finset.sdiff_subset (Finset.erase_ssubset hi))
      (fun j hj => Finset.ne_of_mem_erase (Finset.mem_sdiff.1 hj).1)
      (fun j hj => by
        obtain ⟨hje, hnot⟩ := Finset.mem_sdiff.1 hj
        have hnP : ¬P j := fun h => hnot (Finset.mem_filter.2 ⟨hje, h⟩)
        obtain ⟨sg, hσ | hσ, h⟩ :=
          hside j (Finset.mem_of_mem_erase hje) (Finset.ne_of_mem_erase hje)
        · exact absurd (fun t ht => by simpa [hσ] using h t ht) hnP
        · exact hσ ▸ h)
    refine ⟨(χ₀.trans χp).trans χm, fun x hx => ?_, fun j hj => ?_⟩
    · show χm (χp (χ₀ x)) = x
      rw [hχ₀ x hx, hp x fun h => hx h.1, hm x fun h => hx h.1]
    show (χm ∘ χp ∘ χ₀) '' (γ j '' Ioo 0 1) = _
    rw [image_comp, image_comp]
    have hfixseg : ∀ {sg : ℝ} {z}, z ∈ openSegment ℝ a b → ¬(z ∈ interior K ∧
        0 < sg * lineHeight a b z) := fun {sg z} hz h => by
      rw [← segmentArc_image_Ioo] at hz
      obtain ⟨u, -, rfl⟩ := hz
      have : lineHeight a b (segmentArc a b u) = 0 := by
        rw [segmentArc, lineHeight_combo]
        simp only [lineHeight, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
          Complex.sub_im]
        ring
      rw [this, mul_zero] at h
      exact lt_irrefl _ h.2
    by_cases hji : j = i
    · subst hji
      rw [himage_i]
      rw [EqOn.image_eq_self fun z hz => hp z (hfixseg hz),
        EqOn.image_eq_self fun z hz => hm z (hfixseg hz)]
    · have hje : j ∈ s.erase i := Finset.mem_erase.2 ⟨hji, hj⟩
      have hmem : ∀ (χ : ℂ ≃ₜ ℂ) {sg : ℝ}, (∀ x, ¬(x ∈ interior K ∧ 0 < sg * lineHeight a b x) →
          χ x = x) → ∀ z, ¬(0 < sg * lineHeight a b z) → χ z = z :=
        fun χ sg h z hz => h z fun h' => hz h'.2
      by_cases hP : P j
      · have hjp : j ∈ (s.erase i).filter P := Finset.mem_filter.2 ⟨hje, hP⟩
        rw [show χ₀ '' (γ j '' Ioo 0 1) = γ' j '' Ioo 0 1 from image_image _ _ _, hpγ j hjp]
        refine EqOn.image_eq_self fun z hz => hmem χm hm z fun hlt => ?_
        rw [← hpγ j hjp] at hz
        obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
        have hfix : χp (χp (γ' j t)) = χp (γ' j t) := hmem χp hp _ (by linarith)
        rw [χp.injective hfix] at hlt
        linarith [hP t ht]
      · rw [show χ₀ '' (γ j '' Ioo 0 1) = γ' j '' Ioo 0 1 from image_image _ _ _]
        obtain ⟨sg, hσ | hσ, h⟩ := hside j hj hji
        · exact absurd (fun t ht => by simpa [hσ] using h t ht) hP
        · rw [EqOn.image_eq_self (f := χp) fun z hz => by
            obtain ⟨t, ht, rfl⟩ := hz
            refine hmem χp hp _ ?_
            have := h t ht
            rw [hσ] at this
            linarith]
          exact hmγ j (Finset.mem_sdiff.2 ⟨hje, fun h => hP (Finset.mem_filter.1 h).2⟩)

/-- Two families of disjoint cross-cuts of a convex body with the same ends, no two in a family
with the same pair of ends, differ by a homeomorphism of the plane that is the identity outside
the interior of the body. -/
theorem exists_homeomorph_crossCuts {ι : Type*} (s : Finset ι) {K : Set ℂ} (hK : Convex ℝ K)
    (hKc : IsCompact K) (hKi : (interior K).Nonempty) {γ δ : ι → ℝ → ℂ}
    (hγ : ∀ i ∈ s, IsConvexCrossCut K (γ i)) (hδ : ∀ i ∈ s, IsConvexCrossCut K (δ i))
    (h₀ : ∀ i ∈ s, γ i 0 = δ i 0) (h₁ : ∀ i ∈ s, γ i 1 = δ i 1)
    (hdγ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1))
    (hdδ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (δ i '' Ioo 0 1) (δ j '' Ioo 0 1))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬(γ i 0 = γ j 0 ∧ γ i 1 = γ j 1) ∧
      ¬(γ i 0 = γ j 1 ∧ γ i 1 = γ j 0)) :
    ∃ χ : ℂ ≃ₜ ℂ, (∀ x, x ∉ interior K → χ x = x) ∧
      ∀ i ∈ s, χ '' (γ i '' Ioo 0 1) = δ i '' Ioo 0 1 := by
  obtain ⟨h, hi, -, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hKi hKc.isBounded
  set B : Set ℂ := closedBall 0 1
  have hBi : interior B = ball 0 1 := interior_closedBall _ one_ne_zero
  have hBf : frontier B = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have push : ∀ {η : ι → ℝ → ℂ}, (∀ i ∈ s, IsConvexCrossCut K (η i)) →
      (∀ i ∈ s, γ i 0 = η i 0) → (∀ i ∈ s, γ i 1 = η i 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (η i '' Ioo 0 1) (η j '' Ioo 0 1)) →
      ∃ χ : ℂ ≃ₜ ℂ, (∀ x, x ∉ interior B → χ x = x) ∧
        ∀ i ∈ s, χ '' (h '' (η i '' Ioo 0 1)) = openSegment ℝ (h (γ i 0)) (h (γ i 1)) := by
    intro η hη e₀ e₁ hd
    obtain ⟨χ, hχ, hχη⟩ := exists_homeomorph_crossCuts_segments s (convex_closedBall (0 : ℂ) 1)
      (isCompact_closedBall _ _) (γ := fun i => h ∘ η i)
      (fun i his => ⟨h.continuous.comp_continuousOn (hη i his).continuousOn,
        h.injective.comp_injOn (hη i his).injOn, hBf ▸ hf ▸ mem_image_of_mem _ (hη i his).zero_mem,
        hBf ▸ hf ▸ mem_image_of_mem _ (hη i his).one_mem,
        fun t ht => hBi ▸ hi ▸ mem_image_of_mem _ ((hη i his).mapsTo ht)⟩)
      (fun i his => by
        rw [hBi]
        refine openSegment_subset_ball_of_ne (sphere_subset_closedBall ?_)
          (sphere_subset_closedBall ?_) fun e => zero_ne_one ((hη i his).injOn
            (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (h.injective e))
        · exact hf ▸ mem_image_of_mem _ (hη i his).zero_mem
        · exact hf ▸ mem_image_of_mem _ (hη i his).one_mem)
      (fun i his j hjs hne => by
        simp only [image_comp]
        exact disjoint_image_of_injective h.injective (hd i his j hjs hne))
      (fun i his j hjs hne => by
        simp only [comp_apply, ← e₀ i his, ← e₁ i his, ← e₀ j hjs, ← e₁ j hjs,
          h.injective.eq_iff]
        exact hpair i his j hjs hne)
    refine ⟨χ, hχ, fun i his => ?_⟩
    have := hχη i his
    simp only [comp_apply, ← e₀ i his, ← e₁ i his] at this
    rwa [← image_comp h]
  obtain ⟨χ₁, hχ₁, hγ'⟩ := push hγ (fun _ _ => rfl) (fun _ _ => rfl) hdγ
  obtain ⟨χ₂, hχ₂, hδ'⟩ := push hδ h₀ h₁ hdδ
  refine ⟨((h.trans χ₁).trans χ₂.symm).trans h.symm, fun x hx => ?_, fun i his => ?_⟩
  · have hxB : h x ∉ interior B := by rwa [hBi, ← hi, h.injective.mem_set_image]
    show h.symm (χ₂.symm (χ₁ (h x))) = x
    rw [hχ₁ _ hxB, χ₂.symm_apply_eq.2 (hχ₂ _ hxB).symm, h.symm_apply_apply]
  · show (h.symm ∘ χ₂.symm ∘ χ₁ ∘ h) '' _ = _
    simp only [image_comp]
    rw [hγ' i his, ← hδ' i his]
    simp [image_image]

/-- The Alexander trick in a convex body: a homeomorphism that is the identity outside the
interior is isotopic to the identity through bijections of the same kind. -/
theorem exists_alexander_convex {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (χ : ℂ ≃ₜ ℂ) (hfix : ∀ x, x ∉ interior K → χ x = x) :
    ∃ H : I → ℂ → ℂ, Continuous (fun p : I × ℂ => H p.1 p.2) ∧ (∀ t, Bijective (H t)) ∧
      (∀ x, H 0 x = x) ∧ (∀ x, H 1 x = χ x) ∧ ∀ t x, x ∉ interior K → H t x = x := by
  obtain ⟨h, hi, -, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hKi hKc.isBounded
  obtain ⟨H, hH, hb, h0, h1, hout⟩ := exists_alexander ((h.symm.trans χ).trans h)
    fun x hx => by
      show h (χ (h.symm x)) = x
      rw [hfix _ fun h' => hx.not_gt
        (mem_ball_zero_iff.1 (hi ▸ ⟨_, h', h.apply_symm_apply x⟩)), h.apply_symm_apply]
  refine ⟨fun t x => h.symm (H t (h x)),
    h.symm.continuous.comp (hH.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd))),
    fun t => h.symm.bijective.comp ((hb t).comp h.bijective), fun x => ?_, fun x => ?_,
    fun t x hx => ?_⟩
  · show h.symm (H 0 (h x)) = x
    rw [h0, h.symm_apply_apply]
  · show h.symm (H 1 (h x)) = χ x
    rw [h1]
    show h.symm (h (χ (h.symm (h x)))) = χ x
    simp
  · show h.symm (H t (h x)) = x
    rw [hout _ _ (not_lt.1 fun hlt => hx (h.injective.mem_set_image.1
      (hi.symm ▸ mem_ball_zero_iff.2 hlt))), h.symm_apply_apply]

end Canon
