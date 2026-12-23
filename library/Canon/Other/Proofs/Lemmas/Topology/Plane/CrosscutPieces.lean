import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarImage
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts

/-!
# The pieces of a convex body cut along cross-cuts

Finitely many disjoint cross-cuts of a convex body cut its interior into finitely many Jordan
domains, whose closures cover the body.

## Main results

* `Canon.isJordanDomain_image_interior`: plane images of interiors of convex bodies.
* `Canon.exists_crosscutPieces`: the pieces.
-/

noncomputable section

open Set Metric Bornology Function Topology

namespace Canon

/-- The image of the interior of a convex body under a homeomorphism of the plane is a Jordan
domain. -/
theorem isJordanDomain_image_interior {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (χ : ℂ ≃ₜ ℂ) : IsJordanDomain (χ '' interior K) := by
  have hkey : ∀ f : ℂ → ℂ, ContinuousOn f (χ '' interior K) →
      (∀ z ∈ χ '' interior K, f z ≠ 0) → HasLogOn f (χ '' interior K) := fun f hf h0 =>
    ((hasLogOn_of_convex hK.interior (hf.comp χ.continuous.continuousOn (mapsTo_image _ _))
      fun x hx => h0 _ (mem_image_of_mem _ hx)).comp (s := χ '' interior K)
        χ.symm.continuous.continuousOn fun z hz => show χ.symm z ∈ interior K by
          obtain ⟨x, hx, rfl⟩ := hz
          rwa [χ.symm_apply_apply]).congr fun z _ => by simp
  obtain ⟨h, -, -, hfr⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_closedBall) hK hKi
    ((NormedSpace.isVonNBounded_iff ℝ).2 hKc.isBounded)
  refine ⟨χ.isOpenMap _ isOpen_interior,
    ⟨hKi.image _, hK.interior.isPreconnected.image _ χ.continuous.continuousOn⟩,
    (hKc.image χ.continuous).isBounded.subset (image_mono interior_subset),
    fun f hf => hkey f hf.continuousOn, fun z => χ (h z),
    χ.continuous.comp (h.continuous.comp continuous_subtype_val),
    χ.injective.comp (h.injective.comp Subtype.val_injective), ?_⟩
  have hfi : frontier (interior K) = frontier K := by
    rw [isOpen_interior.frontier_eq, hK.closure_interior_eq_closure_of_nonempty_interior hKi,
      hKc.isClosed.closure_eq, hKc.isClosed.frontier_eq]
  rw [← χ.image_frontier, hfi, ← hfr, frontier_closedBall _ one_ne_zero,
    range_comp' (fun z => χ (h z)), ← image_image χ h]
  exact congrArg (fun s => χ '' (h '' s)) Subtype.range_coe.symm

/-- The points of a line through two frontier points of a convex body which lie in its interior
lie between the two. -/
lemma mem_openSegment_of_lineHeight_eq_zero {K : Set ℂ} (hK : Convex ℝ K) {a b x : ℂ}
    (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hne : a ≠ b) (hx : x ∈ interior K)
    (h0 : lineHeight a b x = 0) : x ∈ openSegment ℝ a b := by
  have hxe := eq_segmentArc_of_lineHeight_eq_zero hne h0
  set u := ((x - a) / (b - a)).re
  rw [segmentArc] at hxe
  rcases lt_trichotomy u 0 with hu | hu | hu
  · refine absurd (hK.openSegment_interior_closure_subset_interior hx
      (frontier_subset_closure hb) ?_) ha.2
    refine ⟨1 / (1 - u), -u / (1 - u), one_div_pos.2 (by linarith),
      div_pos (by linarith) (by linarith), ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq (by linarith)]
      ring
    rw [hxe]
    have h1 : 1 - u ≠ 0 := by linarith
    simp only [Complex.real_smul]
    push_cast
    have h2 : (1 : ℂ) - u ≠ 0 := by exact_mod_cast h1
    field_simp
    ring
  · rw [hxe, hu] at hx
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hx
    exact absurd hx ha.2
  rcases lt_trichotomy u 1 with hu' | hu' | hu'
  · exact ⟨1 - u, u, by linarith, hu, by ring, hxe.symm⟩
  · rw [hxe, hu'] at hx
    simp only [sub_self, one_smul, zero_smul, zero_add] at hx
    exact absurd hx hb.2
  · refine absurd (hK.openSegment_interior_closure_subset_interior hx
      (frontier_subset_closure ha) ?_) hb.2
    refine ⟨1 / u, (u - 1) / u, one_div_pos.2 (by linarith), div_pos (by linarith) (by linarith),
      by field_simp; ring, ?_⟩
    rw [hxe]
    simp only [Complex.real_smul]
    push_cast
    have h2 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    field_simp
    ring

/-- Finitely many disjoint cross-cuts of a convex body cut its interior into Jordan domains with
frontier in the frontier of the body and on the cross-cuts; their closures cover the body. -/
theorem exists_crosscutPieces {ι : Type*} [Fintype ι] {K : Set ℂ} (hK : Convex ℝ K)
    (hKc : IsCompact K) (hKi : (interior K).Nonempty) {γ : ι → ℝ → ℂ}
    (hγ : ∀ i, IsConvexCrossCut K (γ i))
    (hseg : ∀ i, openSegment ℝ (γ i 0) (γ i 1) ⊆ interior K)
    (hd : ∀ i j, i ≠ j → Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1))
    (hpair : ∀ i j, i ≠ j → ¬(γ i 0 = γ j 0 ∧ γ i 1 = γ j 1) ∧
      ¬(γ i 0 = γ j 1 ∧ γ i 1 = γ j 0)) :
    ∃ W : (ι → Bool) → Set ℂ, Pairwise (fun s t => Disjoint (W s) (W t)) ∧
      (∀ s, IsOpen (W s) ∧ W s ⊆ interior K ∧ ((W s).Nonempty → IsJordanDomain (W s)) ∧
        (∀ i, Disjoint (W s) (γ i '' Ioo 0 1)) ∧
        frontier (W s) ⊆ frontier K ∪ ⋃ i, γ i '' Ioo 0 1) ∧
      interior K \ (⋃ i, γ i '' Ioo 0 1) ⊆ (⋃ s, W s) ∧ K ⊆ ⋃ s, closure (W s) := by
  classical
  obtain ⟨χ, hχ, hχγ⟩ := exists_homeomorph_crossCuts_segments Finset.univ hK hKc
    (fun i _ => hγ i) (fun i _ => hseg i) (fun i _ j _ => hd i j) (fun i _ j _ => hpair i j)
  have hKcl : IsClosed K := hKc.isClosed
  have hint : ∀ {x}, χ x ∈ interior K ↔ x ∈ interior K := fun {x} => by
    constructor
    · intro h
      by_contra hx
      rw [hχ x hx] at h
      exact hx h
    · intro h
      by_contra hx
      exact hx (by rw [χ.injective (hχ _ hx)]; exact h)
  let a : ι → ℂ := fun i => γ i 0
  let b : ι → ℂ := fun i => γ i 1
  have hab : ∀ i, a i ≠ b i := fun i h => zero_ne_one
    ((hγ i).injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  let sg : Bool → ℝ := fun v => if v then 1 else -1
  have hsg : ∀ v, sg v ≠ 0 := fun v => by cases v <;> simp [sg]
  let P : (ι → Bool) → Set ℂ := fun s =>
    K ∩ ⋂ i, {x | 0 ≤ sg (s i) * lineHeight (a i) (b i) x}
  have hPconv : ∀ s, Convex ℝ (P s) := fun s =>
    hK.inter (convex_iInter fun i => convex_lineHeight_nonneg _ _ _)
  have hPclosed : ∀ s, IsClosed (P s) := fun s => hKcl.inter (isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_const.mul (continuous_lineHeight _ _)))
  have hPc : ∀ s, IsCompact (P s) := fun s => hKc.of_isClosed_subset (hPclosed s) inter_subset_left
  have hPint : ∀ s x, x ∈ interior (P s) → x ∈ interior K ∧
      ∀ i, 0 < sg (s i) * lineHeight (a i) (b i) x := fun s x hx =>
    ⟨interior_mono inter_subset_left hx, fun i => lineHeight_pos_of_mem_interior (hab i) (hsg _)
      (interior_mono (inter_subset_right.trans (iInter_subset _ i)) hx)⟩
  have hPint' : ∀ s x, x ∈ interior K → (∀ i, 0 < sg (s i) * lineHeight (a i) (b i) x) →
      x ∈ interior (P s) := fun s x hx hpos => by
    refine mem_interior.2 ⟨interior K ∩ ⋂ i, {y | 0 < sg (s i) * lineHeight (a i) (b i) y},
      fun y hy => ⟨interior_subset hy.1, mem_iInter.2 fun i =>
        (show 0 < sg (s i) * lineHeight (a i) (b i) y from mem_iInter.1 hy.2 i).le⟩,
      isOpen_interior.inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        (continuous_const.mul (continuous_lineHeight _ _))), hx, mem_iInter.2 hpos⟩
  -- a point of the body off the lines has a sign vector
  have hsign : ∀ x ∈ interior K, (∀ i, lineHeight (a i) (b i) x ≠ 0) →
      ∃ s, x ∈ interior (P s) := fun x hx hne =>
    ⟨fun i => decide (0 < lineHeight (a i) (b i) x), hPint' _ x hx fun i => by
      rcases (hne i).lt_or_gt with h | h
      · simp [sg, not_lt.2 h.le, h]
      · simp [sg, h]⟩
  have hseg' : ∀ i, openSegment ℝ (a i) (b i) = χ '' (γ i '' Ioo 0 1) := fun i =>
    (hχγ i (Finset.mem_univ i)).symm
  have hline : ∀ i x, x ∈ interior K → lineHeight (a i) (b i) x = 0 →
      x ∈ χ '' (γ i '' Ioo 0 1) := fun i x hx h0 =>
    hseg' i ▸ mem_openSegment_of_lineHeight_eq_zero hK (hγ i).zero_mem (hγ i).one_mem (hab i) hx h0
  have hzero : ∀ i y, y ∈ γ i '' Ioo 0 1 → lineHeight (a i) (b i) (χ y) = 0 := fun i y hy => by
    have h : χ y ∈ openSegment ℝ (a i) (b i) := hseg' i ▸ mem_image_of_mem χ hy
    rw [← segmentArc_image_Ioo] at h
    obtain ⟨t, -, ht⟩ := h
    have ha0 : lineHeight (a i) (b i) (a i) = 0 := by simp [lineHeight]
    have hb0 : lineHeight (a i) (b i) (b i) = 0 := by simp [lineHeight]; ring
    rw [← ht, segmentArc, lineHeight_combo, ha0, hb0, mul_zero, mul_zero, add_zero]
  refine ⟨fun s => χ.symm '' interior (P s), fun s t hst => ?_, fun s => ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · refine (disjoint_image_iff χ.symm.injective).2 (disjoint_left.2 fun x hs ht => hst ?_)
    funext i
    have h1 := (hPint s x hs).2 i
    have h2 := (hPint t x ht).2 i
    cases hs' : s i <;> cases ht' : t i <;> simp [sg, hs', ht'] at h1 h2 ⊢ <;> linarith
  · exact χ.symm.isOpenMap _ isOpen_interior
  · rintro _ ⟨x, hx, rfl⟩
    exact hint.1 (by rw [χ.apply_symm_apply]; exact (hPint s x hx).1)
  · exact fun hne => isJordanDomain_image_interior (hPconv s) (hPc s)
      (image_nonempty.1 hne) χ.symm
  · refine fun i => disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hy
    have h0 := hzero i _ hy
    rw [χ.apply_symm_apply] at h0
    have := (hPint s x hx).2 i
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  · rcases (interior (P s)).eq_empty_or_nonempty with he | hne
    · simp [he]
    have hfi : frontier (interior (P s)) = P s \ interior (P s) := by
      rw [isOpen_interior.frontier_eq,
        (hPconv s).closure_interior_eq_closure_of_nonempty_interior hne, (hPclosed s).closure_eq]
    rw [← χ.symm.image_frontier, hfi]
    rintro _ ⟨x, ⟨hxP, hxi⟩, rfl⟩
    by_cases hxK : x ∈ interior K
    · obtain ⟨i, hi⟩ := not_forall.1 fun h => hxi (hPint' s x hxK h)
      have h0 : lineHeight (a i) (b i) x = 0 := by
        have := le_antisymm (not_lt.1 hi) (mem_iInter.1 hxP.2 i)
        exact (mul_eq_zero.1 this).resolve_left (hsg _)
      obtain ⟨y, hy, rfl⟩ := hline i x hxK h0
      exact Or.inr (mem_iUnion.2 ⟨i, by rwa [χ.symm_apply_apply]⟩)
    · refine Or.inl ?_
      have e : χ.symm x = x := χ.symm_apply_eq.2 (hχ x hxK).symm
      rw [e, hKcl.frontier_eq]
      exact ⟨hxP.1, hxK⟩
  · rintro y ⟨hy, hyγ⟩
    obtain ⟨s, hs⟩ := hsign (χ y) (hint.2 hy) fun i h0 => hyγ (mem_iUnion.2 ⟨i, by
      obtain ⟨z, hz, hzy⟩ := hline i (χ y) (hint.2 hy) h0
      exact χ.injective hzy ▸ hz⟩)
    exact mem_iUnion.2 ⟨s, χ y, hs, χ.symm_apply_apply y⟩
  · -- the lines have dense complement
    have hdense : ∀ i, Dense {x | lineHeight (a i) (b i) x ≠ 0} := fun i x => by
      set n : ℂ := Complex.I * (b i - a i) with hn
      have hn0 : lineHeight (a i) (b i) (x + n) - lineHeight (a i) (b i) x =
          Complex.normSq (b i - a i) := by
        simp [hn, lineHeight, Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
        ring
      by_cases h0 : lineHeight (a i) (b i) x ≠ 0
      · exact subset_closure h0
      rw [not_not] at h0
      have ht : Filter.Tendsto (fun t : ℝ => (1 - t) • x + t • (x + n)) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous fun t : ℝ => (1 - t) • x + t • (x + n) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => ?_)
      show lineHeight (a i) (b i) ((1 - t) • x + t • (x + n)) ≠ 0
      rw [lineHeight_combo, h0, mul_zero, zero_add]
      rw [h0, sub_zero] at hn0
      rw [hn0]
      exact mul_ne_zero (mem_Ioi.1 ht).ne' (Complex.normSq_pos.2 (sub_ne_zero.2 (hab i).symm)).ne'
    have hD : Dense (⋂ i, {x | lineHeight (a i) (b i) x ≠ 0}) :=
      dense_iInter_of_isOpen (fun i => isOpen_ne_fun (continuous_lineHeight _ _) continuous_const)
        hdense
    intro y hy
    have hx : χ y ∈ closure (interior K ∩ ⋂ i, {x | lineHeight (a i) (b i) x ≠ 0}) := by
      refine closure_minimal (Dense.open_subset_closure_inter hD isOpen_interior)
        isClosed_closure ?_
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi, hKcl.closure_eq]
      by_cases hyi : y ∈ interior K
      · exact interior_subset (hint.2 hyi)
      · rwa [hχ y hyi]
    have hsub : interior K ∩ ⋂ i, {x | lineHeight (a i) (b i) x ≠ 0} ⊆ ⋃ s, interior (P s) :=
      fun x hx => mem_iUnion.2 (hsign x hx.1 fun i => mem_iInter.1 hx.2 i)
    have hxs := closure_mono hsub hx
    rw [closure_iUnion_of_finite] at hxs
    obtain ⟨s, hs⟩ := mem_iUnion.1 hxs
    refine mem_iUnion.2 ⟨s, ?_⟩
    rw [← χ.symm.image_closure]
    exact ⟨χ y, hs, χ.symm_apply_apply y⟩

end Canon

end
