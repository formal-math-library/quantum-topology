import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Arcs that change colour where they meet a curve

Let two closed colours of the plane meet in a set that has charts in which it is the real axis and
the colours are the two closed half planes. Then any two points of a connected open set off it are
joined there by an arc that meets it finitely often, changing colour each time. So a ring contains
a Jordan curve of that kind which goes round its hole.

Route: no general position is used; arcs are continued by segments of the charts, cut short at
their first meeting, and a segment is shifted along the axis to miss the crossings made before.

## Main definitions

* `Canon.IsColourChangingArc`

## Main results

* `Canon.exists_isColourChangingArc`
* `Canon.exists_colourChangingCircle`
-/

noncomputable section

open Set Metric Function Filter Topology

namespace Canon

/-- An arc on `[0, 1]` with ends off the common points of two colours, which meets them finitely
often and near each of them leaves either colour. -/
structure IsColourChangingArc {X : Type*} [TopologicalSpace X] (A B : Set X) (f : ℝ → X) :
  Prop where
  continuousOn : ContinuousOn f (Icc 0 1)
  injOn : InjOn f (Icc 0 1)
  notMem_zero : f 0 ∉ A ∩ B
  notMem_one : f 1 ∉ A ∩ B
  finite : (f '' Icc 0 1 ∩ (A ∩ B)).Finite
  change : ∀ x ∈ f '' Icc 0 1 ∩ (A ∩ B),
    x ∈ closure (f '' Icc 0 1 \ A) ∧ x ∈ closure (f '' Icc 0 1 \ B)

namespace IsColourChangingArc

variable {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X} {f g : ℝ → X}

/-- A piece of a colour changing arc with ends off the common points is one. -/
theorem subArc (hf : IsColourChangingArc A B f) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hfc : f c ∉ A ∩ B) (hfd : f d ∉ A ∩ B) :
    IsColourChangingArc A B (fun t => f (c + t * (d - c))) ∧
      (fun t => f (c + t * (d - c))) '' Icc 0 1 = f '' Icc c d := by
  have hI : Icc c d ⊆ Icc 0 1 := Icc_subset_Icc hc hd
  have hm : (fun t : ℝ => c + t * (d - c)) '' Icc 0 1 = Icc c d := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor <;> nlinarith [ht.1, ht.2]
    · intro hs
      exact ⟨(s - c) / (d - c), ⟨div_nonneg (by linarith [hs.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hs.2])⟩,
        show c + (s - c) / (d - c) * (d - c) = s by rw [div_mul_cancel₀ _ (by linarith)]; ring⟩
  have himg : (fun t => f (c + t * (d - c))) '' Icc 0 1 = f '' Icc c d := by
    rw [← hm, image_image]
  refine ⟨⟨hf.continuousOn.comp (by fun_prop) fun t ht => hI (hm ▸ mem_image_of_mem _ ht),
    fun s hs t ht e => ?_, by simpa using hfc, by simpa using hfd,
    himg ▸ hf.finite.subset (inter_subset_inter_left _ (image_mono hI)), ?_⟩, himg⟩
  · have := hf.injOn (hI (hm ▸ mem_image_of_mem _ hs)) (hI (hm ▸ mem_image_of_mem _ ht)) e
    exact mul_right_cancel₀ (sub_ne_zero.2 hcd.ne') (add_left_cancel this)
  · rw [himg]
    rintro x ⟨⟨t, ht, rfl⟩, hx⟩
    -- the rest of the arc stays away from the point
    set R := f '' (Icc 0 1 \ Ioo c d)
    have hR : IsClosed R :=
      ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
        (hf.continuousOn.mono sdiff_subset)).isClosed
    have htR : f t ∉ R := by
      rintro ⟨s, hs, e⟩
      obtain rfl := hf.injOn hs.1 (hI ht) e
      rcases ht.1.lt_or_eq with h1 | rfl
      · rcases ht.2.lt_or_eq with h2 | rfl
        · exact hs.2 ⟨h1, h2⟩
        · exact hfd hx
      · exact hfc hx
    have key : ∀ U : Set X, f t ∈ closure (f '' Icc 0 1 \ U) → f t ∈ closure (f '' Icc c d \ U) :=
      fun U hU => by
        have hsub : f '' Icc 0 1 \ U ⊆ (f '' Icc c d \ U) ∪ R := by
          rintro _ ⟨⟨s, hs, rfl⟩, hsU⟩
          by_cases h : s ∈ Ioo c d
          · exact .inl ⟨mem_image_of_mem f (Ioo_subset_Icc_self h), hsU⟩
          · exact .inr ⟨s, ⟨hs, h⟩, rfl⟩
        have := closure_mono hsub hU
        rw [closure_union, hR.closure_eq] at this
        exact this.resolve_right htR
    exact (hf.change _ ⟨mem_image_of_mem f (hI ht), hx⟩).imp (key A) (key B)

omit [T2Space X] in
/-- Two colour changing arcs that meet just where one ends and the other begins make one. -/
theorem concat (hf : IsColourChangingArc A B f) (hg : IsColourChangingArc A B g) (h : f 1 = g 0)
    (hfg : f '' Icc 0 1 ∩ g '' Icc 0 1 ⊆ {f 1}) :
    ∃ k, IsColourChangingArc A B k ∧ k 0 = f 0 ∧ k 1 = g 1 ∧
      k '' Icc 0 1 = f '' Icc 0 1 ∪ g '' Icc 0 1 := by
  let k : ℝ → X := fun t => if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)
  have hkl : ∀ t, t ≤ 1 / 2 → k t = f (2 * t) := fun t ht => if_pos ht
  have hkr : ∀ t, 1 / 2 ≤ t → k t = g (2 * t - 1) := fun t ht => by
    rcases ht.lt_or_eq with ht | rfl
    · exact if_neg (not_le.2 ht)
    · rw [hkl _ le_rfl]
      norm_num [h]
  have himg : k '' Icc 0 1 = f '' Icc 0 1 ∪ g '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total t (1 / 2) with h' | h'
      · exact .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (hkl t h').symm⟩
      · exact .inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, (hkr t h').symm⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hkl _ (by linarith [ht.2])]
        congr 1
        ring
      · refine ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hkr _ (by linarith [ht.1])]
        congr 1
        ring
  refine ⟨k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, himg⟩
  · rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hf.continuousOn.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => hkl t ht.2
    · exact (hg.continuousOn.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => hkr t ht.1
  · have key : ∀ {s t}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t → k s = k t → s = t := by
      intro s t hs ht hst e
      rcases le_total t (1 / 2) with h2 | h2
      · rw [hkl s (hst.trans h2), hkl t h2] at e
        linarith [hf.injOn ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ e]
      · rcases le_total s (1 / 2) with h1 | h1
        · rw [hkl s h1, hkr t h2] at e
          have h3 : f (2 * s) = f 1 := hfg ⟨mem_image_of_mem f ⟨by linarith [hs.1], by linarith⟩,
            e ▸ mem_image_of_mem g ⟨by linarith, by linarith [ht.2]⟩⟩
          have h4 := hf.injOn ⟨by linarith [hs.1], by linarith⟩ (right_mem_Icc.2 zero_le_one) h3
          have h5 := hg.injOn ⟨by linarith, by linarith [ht.2]⟩ (left_mem_Icc.2 zero_le_one)
            (e.symm.trans (h3.trans h))
          linarith
        · rw [hkr s h1, hkr t h2] at e
          linarith [hg.injOn ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ e]
    intro s hs t ht e
    rcases le_total s t with hst | hst
    exacts [key hs ht hst e, (key ht hs hst e.symm).symm]
  · rw [hkl 0 (by norm_num)]
    simpa using hf.notMem_zero
  · rw [hkr 1 (by norm_num)]
    norm_num
    simpa using hg.notMem_one
  · rw [himg, union_inter_distrib_right]
    exact hf.finite.union hg.finite
  · rw [himg]
    rintro x ⟨hx | hx, hxC⟩
    · exact (hf.change x ⟨hx, hxC⟩).imp (fun h => closure_mono
        (sdiff_subset_sdiff_left subset_union_left) h)
        fun h => closure_mono (sdiff_subset_sdiff_left subset_union_left) h
    · exact (hg.change x ⟨hx, hxC⟩).imp (fun h => closure_mono
        (sdiff_subset_sdiff_left subset_union_right) h)
        fun h => closure_mono (sdiff_subset_sdiff_left subset_union_right) h
  · rw [hkl 0 (by norm_num)]
    norm_num
  · rw [hkr 1 (by norm_num)]
    norm_num

/-- An arc is continued by another up to the latter's end: the first is cut short where it first
meets the second. -/
theorem splice (hf : IsColourChangingArc A B f) (hg : IsColourChangingArc A B g) (h : f 1 = g 0)
    (hne : f 0 ≠ g 1) (hC : f '' Icc 0 1 ∩ g '' Icc 0 1 ∩ (A ∩ B) = ∅) :
    ∃ k, IsColourChangingArc A B k ∧ k 0 = f 0 ∧ k 1 = g 1 ∧
      k '' Icc 0 1 ⊆ f '' Icc 0 1 ∪ g '' Icc 0 1 := by
  have hG : IsClosed (g '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hg.continuousOn).isClosed
  obtain ⟨t, ⟨ht, htg⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    (hf.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hG)
      inter_subset_left).exists_isLeast
      ⟨1, right_mem_Icc.2 zero_le_one, 0, left_mem_Icc.2 zero_le_one, h.symm⟩
  obtain ⟨u, hu, hut⟩ := htg
  have htC : f t ∉ A ∩ B := fun hm =>
    (eq_empty_iff_forall_notMem.1 hC) (f t) ⟨⟨mem_image_of_mem f ht, u, hu, hut⟩, hm⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · -- the second alone
    have hu1 : u < 1 := hu.2.lt_of_ne fun e => hne (e ▸ hut).symm
    obtain ⟨hk, hkI⟩ := hg.subArc hu.1 hu1 le_rfl (hut ▸ htC) hg.notMem_one
    exact ⟨_, hk, by simpa using hut, by simp, hkI.subset.trans
      ((image_mono (Icc_subset_Icc hu.1 le_rfl)).trans subset_union_right)⟩
  obtain ⟨hk, hkI⟩ := hf.subArc le_rfl ht0 ht.2 hf.notMem_zero htC
  rcases hu.2.eq_or_lt with rfl | hu1
  · exact ⟨_, hk, by simp, by simpa using hut.symm, hkI.subset.trans
      ((image_mono (Icc_subset_Icc le_rfl ht.2)).trans subset_union_left)⟩
  obtain ⟨hl, hlI⟩ := hg.subArc hu.1 hu1 le_rfl (hut ▸ htC) hg.notMem_one
  obtain ⟨j, hj, hj0, hj1, hjI⟩ := hk.concat hl (by simpa using hut.symm) (by
    rw [hkI, hlI]
    rintro x ⟨⟨s, hs, rfl⟩, hx⟩
    have hle := hmin ⟨⟨hs.1, hs.2.trans ht.2⟩, image_mono (Icc_subset_Icc hu.1 le_rfl) hx⟩
    simp [le_antisymm hs.2 hle])
  refine ⟨j, hj, by simpa using hj0, by simpa using hj1, hjI.subset.trans ?_⟩
  rw [hkI, hlI]
  exact union_subset_union (image_mono (Icc_subset_Icc le_rfl ht.2))
    (image_mono (Icc_subset_Icc hu.1 le_rfl))

omit [T2Space X] in
/-- The reverse of a colour changing arc is one. -/
theorem reverse (hf : IsColourChangingArc A B f) :
    IsColourChangingArc A B (fun t => f (1 - t)) ∧
      (fun t => f (1 - t)) '' Icc 0 1 = f '' Icc 0 1 := by
  have himg : (fun t => f (1 - t)) '' Icc 0 1 = f '' Icc 0 1 := by
    rw [← image_image f fun t : ℝ => 1 - t, image_const_sub_Icc]
    norm_num
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨⟨hf.continuousOn.comp (by fun_prop) hm,
    fun s hs t ht e => by linarith [hf.injOn (hm s hs) (hm t ht) e],
    by simpa using hf.notMem_one, by simpa using hf.notMem_zero, himg.symm ▸ hf.finite,
    himg.symm ▸ hf.change⟩, himg⟩

omit [T2Space X] in
/-- A segment, in a chart with the colours as half planes, from a point off the axis to another. -/
theorem of_segment {φ : ℂ → X} (hc : Continuous φ) (hi : Injective φ)
    (hA : ∀ z, φ z ∈ A ↔ 0 ≤ z.im) (hB : ∀ z, φ z ∈ B ↔ z.im ≤ 0) {z w : ℂ} (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) (hzw : z ≠ w) :
    IsColourChangingArc A B (fun t : ℝ => φ (z + (t : ℂ) * (w - z))) := by
  set f : ℝ → X := fun t => φ (z + (t : ℂ) * (w - z))
  have him : ∀ t : ℝ, (z + (t : ℂ) * (w - z)).im = z.im + t * (w.im - z.im) := fun t => by simp
  have hC : ∀ t, f t ∈ A ∩ B ↔ z.im + t * (w.im - z.im) = 0 := fun t => by
    rw [← him]
    exact ⟨fun h => le_antisymm ((hB _).1 h.2) ((hA _).1 h.1),
      fun h => ⟨(hA _).2 h.ge, (hB _).2 h.le⟩⟩
  have hfi : Injective f := fun s t e => by
    have := mul_right_cancel₀ (sub_ne_zero.2 hzw.symm) (add_left_cancel (hi e))
    exact_mod_cast this
  refine ⟨(hc.comp (by fun_prop)).continuousOn, hfi.injOn, fun h => hz (by simpa using (hC 0).1 h),
    fun h => hw (by simpa using (hC 1).1 h), ?_, ?_⟩
  · refine Subsingleton.finite ?_
    rintro _ ⟨⟨s, -, rfl⟩, hs⟩ _ ⟨⟨t, -, rfl⟩, ht⟩
    have h1 := (hC s).1 hs
    have h2 := (hC t).1 ht
    have : w.im - z.im ≠ 0 := fun e => hz (by rwa [e, mul_zero, add_zero] at h1)
    rw [show s = t from mul_right_cancel₀ this (by linarith)]
  · rintro _ ⟨⟨t, ht, rfl⟩, htC⟩
    have h1 := (hC t).1 htC
    have hd : w.im - z.im ≠ 0 := fun e => hz (by rwa [e, mul_zero, add_zero] at h1)
    have ht0 : 0 < t := ht.1.lt_of_ne fun e => hz (by simpa [← e] using h1)
    have ht1 : t < 1 := ht.2.lt_of_ne fun e => hw (by simpa [e] using h1)
    -- nearby points on either side
    have key : ∀ σ : ℝ, σ ≠ 0 → ∀ U : Set X,
        (∀ s : ℝ, 0 < σ * (z.im + s * (w.im - z.im)) → f s ∉ U) →
        f t ∈ closure (f '' Icc 0 1 \ U) := fun σ hσ U hU => by
      set κ := σ * (w.im - z.im)
      have hκ : κ ≠ 0 := mul_ne_zero hσ hd
      have hcont : Continuous fun ε : ℝ => f (t + ε * κ) := by fun_prop
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        ((hcont.tendsto' 0 (f t) (by simp)).mono_left nhdsWithin_le_nhds) ?_
      have hnear : ∀ᶠ ε : ℝ in 𝓝 0, t + ε * κ ∈ Icc (0 : ℝ) 1 :=
        ((by fun_prop : Continuous fun ε : ℝ => t + ε * κ).tendsto' 0 t (by simp)).eventually_mem
          (Icc_mem_nhds ht0 ht1)
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hpos
      refine ⟨mem_image_of_mem f hε, hU _ ?_⟩
      have e : σ * (z.im + (t + ε * κ) * (w.im - z.im)) = ε * (κ * κ) := by
        simp only [κ]
        linear_combination σ * h1
      rw [e]
      exact mul_pos hpos (mul_self_pos.2 hκ)
    exact ⟨key (-1) (by norm_num) A fun s hs h => by
        have := (hA _).1 h
        rw [him] at this
        linarith,
      key 1 one_ne_zero B fun s hs h => by
        have := (hB _).1 h
        rw [him] at this
        linarith⟩

omit [T2Space X] in
/-- A segment off the common points. -/
theorem of_segment_compl {A B : Set ℂ} {z w : ℂ} (hzw : z ≠ w)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∉ A ∩ B) :
    IsColourChangingArc A B (fun t : ℝ => z + (t : ℂ) * (w - z)) := by
  have hnone : (fun t : ℝ => z + (t : ℂ) * (w - z)) '' Icc 0 1 ∩ (A ∩ B) = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨⟨t, ht, e⟩, hx⟩ => h t ht (by subst e; exact hx)
  exact ⟨by fun_prop, fun s _ t _ e => by
      have := mul_right_cancel₀ (sub_ne_zero.2 hzw.symm) (add_left_cancel e)
      exact_mod_cast this,
    h 0 (left_mem_Icc.2 zero_le_one), h 1 (right_mem_Icc.2 zero_le_one), hnone ▸ finite_empty,
    fun x hx => absurd hx (by rw [hnone]; exact notMem_empty x)⟩

end IsColourChangingArc

/-- A segment in a ball. -/
private theorem add_mul_mem_ball {c z w : ℂ} {r : ℝ} (hz : z ∈ ball c r) (hw : w ∈ ball c r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z + (t : ℂ) * (w - z) ∈ ball c r := by
  simpa [Complex.real_smul] using (convex_ball c r).add_smul_sub_mem hz hw ht

/-- Two points of a connected open set of the plane off the common points of two colours are
joined in it by a colour changing arc, if these points have charts to the half planes. -/
theorem exists_isColourChangingArc {A B Ω : Set ℂ} (hA : IsClosed A) (hB : IsClosed B)
    (hΩo : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (hchart : ∀ x ∈ A ∩ B ∩ Ω, ∃ φ : ℂ → ℂ, IsOpenEmbedding φ ∧ φ 0 = x ∧ range φ ⊆ Ω ∧
      (∀ z, φ z ∈ A ↔ 0 ≤ z.im) ∧ ∀ z, φ z ∈ B ↔ z.im ≤ 0)
    {a b : ℂ} (ha : a ∈ Ω) (haC : a ∉ A ∩ B) (hb : b ∈ Ω) (hbC : b ∉ A ∩ B) (hab : a ≠ b) :
    ∃ f, IsColourChangingArc A B f ∧ f 0 = a ∧ f 1 = b ∧ f '' Icc 0 1 ⊆ Ω := by
  set G : Set ℂ := {y | y = a ∨
    ∃ f, IsColourChangingArc A B f ∧ f 0 = a ∧ f 1 = y ∧ f '' Icc 0 1 ⊆ Ω}
  -- a short arc off the crossings made before continues an arc
  have hext : ∀ {f g : ℝ → ℂ}, IsColourChangingArc A B f → f 0 = a → f '' Icc 0 1 ⊆ Ω →
      IsColourChangingArc A B g → f 1 = g 0 → g '' Icc 0 1 ⊆ Ω → g 1 ≠ a →
      f '' Icc 0 1 ∩ g '' Icc 0 1 ∩ (A ∩ B) = ∅ → g 1 ∈ G := by
    intro f g hf hf0 hfΩ hg hfg hgΩ hga he
    obtain ⟨k, hk, hk0, hk1, hkI⟩ := hf.splice hg hfg (hf0 ▸ hga.symm) he
    exact .inr ⟨k, hk, hk0.trans hf0, hk1, hkI.trans (union_subset hfΩ hgΩ)⟩
  have hfree : ∀ {g : ℝ → ℂ}, g 0 ∈ G → IsColourChangingArc A B g → g '' Icc 0 1 ⊆ Ω → g 1 ≠ a →
      g '' Icc 0 1 ∩ (A ∩ B) = ∅ → g 1 ∈ G := by
    intro g hy hg hgΩ hga he
    rcases hy with hya | ⟨f, hf, hf0, hf1, hfΩ⟩
    · exact .inr ⟨g, hg, hya, rfl, hgΩ⟩
    · exact hext hf hf0 hfΩ hg hf1 hgΩ hga (by rw [inter_assoc, he, inter_empty])
  -- near each point the set is all or nothing
  have hloc : ∀ x ∈ Ω, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ((G ∩ (V \ (A ∩ B))).Nonempty → V \ (A ∩ B) ⊆ G) := by
    intro x hx
    by_cases hxC : x ∈ A ∩ B
    swap
    · obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1
        (hΩo.inter (hA.inter hB).isOpen_compl) x ⟨hx, hxC⟩
      refine ⟨ball x r, isOpen_ball, mem_ball_self hr, fun v hv => (hrs hv).1, ?_⟩
      rintro ⟨y, hyG, hy, -⟩ z ⟨hz, -⟩
      by_cases hzy : y = z
      · exact hzy ▸ hyG
      by_cases hza : z = a
      · exact .inl hza
      have hg := IsColourChangingArc.of_segment_compl (A := A) (B := B) hzy fun t ht =>
        (hrs (add_mul_mem_ball hy hz ht)).2
      have hgΩ : (fun t : ℝ => y + (t : ℂ) * (z - y)) '' Icc 0 1 ⊆ Ω :=
        image_subset_iff.2 fun t ht => (hrs (add_mul_mem_ball hy hz ht)).1
      simpa using hfree (by simpa using hyG) hg hgΩ (by simpa using hza)
        (eq_empty_of_forall_notMem fun v ⟨⟨t, ht, e⟩, hv⟩ =>
          (hrs (add_mul_mem_ball hy hz ht)).2 (by subst e; exact hv))
    -- in a chart at a common point
    obtain ⟨φ, hφ, hφ0, hφΩ, hφA, hφB⟩ := hchart x ⟨hxC, hx⟩
    have hφC : ∀ z, φ z ∈ A ∩ B ↔ z.im = 0 := fun z => by
      rw [mem_inter_iff, hφA, hφB]
      exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
    refine ⟨range φ, hφ.isOpen_range, ⟨0, hφ0⟩, hφΩ, ?_⟩
    rintro ⟨_, hyG, ⟨y, rfl⟩, hyC⟩ _ ⟨⟨z, rfl⟩, hzC⟩
    rw [hφC] at hyC hzC
    have hseg : ∀ u v : ℂ, u.im ≠ 0 → v.im ≠ 0 → u ≠ v →
        IsColourChangingArc A B (fun t : ℝ => φ (u + (t : ℂ) * (v - u))) ∧
          (fun t : ℝ => φ (u + (t : ℂ) * (v - u))) '' Icc 0 1 ⊆ Ω := fun u v hu hv huv =>
      ⟨.of_segment hφ.continuous hφ.injective hφA hφB hu hv huv,
        image_subset_iff.2 fun t _ => hφΩ (mem_range_self _)⟩
    by_cases hza : φ z = a
    · exact .inl hza
    -- points on one line parallel to the axis
    have hlevel : ∀ u : ℂ, u.im = z.im → φ u ∈ G → φ z ∈ G := by
      intro u hu hG
      by_cases huz : u = z
      · exact huz ▸ hG
      obtain ⟨hg, hgΩ⟩ := hseg u z (hu ▸ hzC) hzC huz
      simpa using hfree (by simpa using hG) hg hgΩ (by simpa using hza)
        (eq_empty_of_forall_notMem fun v ⟨⟨t, ht, e⟩, hv⟩ => hzC (by
          have := (hφC (u + (t : ℂ) * (z - u))).1 (by subst e; exact hv)
          simpa [hu] using this))
    by_cases hside : 0 < y.im * z.im
    · by_cases hyz : y = z
      · exact hyz ▸ hyG
      obtain ⟨hg, hgΩ⟩ := hseg y z hyC hzC hyz
      simpa using hfree (by simpa using hyG) hg hgΩ (by simpa using hza)
        (eq_empty_of_forall_notMem fun v ⟨⟨t, ht, e⟩, hv⟩ => by
          have h0 := (hφC (y + (t : ℂ) * (z - y))).1 (by subst e; exact hv)
          simp at h0
          have h1 : y.im * (y.im + t * (z.im - y.im)) = 0 := mul_eq_zero_of_right _ h0
          rcases ht.1.eq_or_lt with rfl | ht0
          · exact hyC (by simpa using h0)
          · nlinarith [mul_pos ht0 hside,
              mul_nonneg (sub_nonneg.2 ht.2) (mul_self_nonneg y.im)])
    -- the crossing is shifted along the axis
    have hopp : y.im * z.im < 0 :=
      lt_of_le_of_ne (not_lt.1 hside) (mul_ne_zero hyC hzC)
    have hd : z.im - y.im ≠ 0 := fun e => by nlinarith [sub_eq_zero.1 e ▸ hopp]
    set τ := -y.im / (z.im - y.im)
    have hτ : τ ≠ 0 := div_ne_zero (neg_ne_zero.2 hyC) hd
    let w : ℝ → ℂ := fun s => z + (s : ℂ)
    let cross : ℝ → ℂ := fun s => φ (y + (τ : ℂ) * (w s - y))
    have hci : Injective cross := fun s s' e => by
      have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hτ) (add_left_cancel (hφ.injective e))
      simpa [w] using h1
    have hwi : Injective fun s => φ (w s) := fun s s' e => by simpa [w] using hφ.injective e
    have hwim : ∀ s, (w s).im = z.im := fun s => by simp [w]
    have hwy : ∀ s, y ≠ w s := fun s e => hd (by rw [e, hwim, sub_self])
    have hmove : ∀ F : Set ℂ, F.Finite → ∃ s, cross s ∉ F ∧ φ (w s) ≠ a := fun F hF => by
      obtain ⟨s, hs⟩ := ((hF.preimage hci.injOn).union
        ((finite_singleton a).preimage hwi.injOn)).infinite_compl.nonempty
      simp only [mem_compl_iff, Set.mem_union, mem_preimage, mem_singleton_iff, not_or] at hs
      exact ⟨s, hs⟩
    obtain ⟨s, hne, hsG⟩ : ∃ s, φ (w s) ≠ a ∧ φ (w s) ∈ G := by
      rcases hyG with hya | ⟨f, hf, hf0, hf1, hfΩ⟩
      · obtain ⟨s, -, hsa⟩ := hmove ∅ finite_empty
        obtain ⟨hg, hgΩ⟩ := hseg y (w s) hyC (by rwa [hwim]) (hwy s)
        exact ⟨s, hsa, .inr ⟨_, hg, by simpa using hya, by simp, hgΩ⟩⟩
      · obtain ⟨s, hs, hsa⟩ := hmove _ hf.finite
        obtain ⟨hg, hgΩ⟩ := hseg y (w s) hyC (by rwa [hwim]) (hwy s)
        refine ⟨s, hsa, ?_⟩
        simpa using hext hf hf0 hfΩ hg (by simpa using hf1) hgΩ (by simpa using hsa)
          (eq_empty_of_forall_notMem fun v ⟨⟨hvf, t, ht, e⟩, hv⟩ => hs (by
            have h0 := (hφC (y + (t : ℂ) * (w s - y))).1 (by subst e; exact hv)
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero, Complex.sub_im, hwim] at h0
            have hτt : τ = t := by
              simp only [τ]
              rw [div_eq_iff hd]
              linarith
            show φ (y + (τ : ℂ) * (w s - y)) ∈ f '' Icc 0 1 ∩ (A ∩ B)
            rw [hτt]
            subst e
            exact ⟨hvf, hv⟩))
    exact hlevel (w s) (hwim s) hsG
  -- connectedness
  set H : Set ℂ := {x | ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ V \ (A ∩ B) ⊆ G}
  have hHo : IsOpen H := isOpen_iff_forall_mem_open.2 fun x ⟨V, hV, hxV, h⟩ =>
    ⟨V, fun v hv => ⟨V, hV, hv, h⟩, hV, hxV⟩
  set H' : Set ℂ := {x | ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ G ∩ (V \ (A ∩ B)) = ∅}
  have hH'o : IsOpen H' := isOpen_iff_forall_mem_open.2 fun x ⟨V, hV, hxV, h⟩ =>
    ⟨V, fun v hv => ⟨V, hV, hv, h⟩, hV, hxV⟩
  have hcov : Ω ⊆ H ∪ H' := fun x hx => by
    obtain ⟨V, hV, hxV, hVΩ, h⟩ := hloc x hx
    rcases (G ∩ (V \ (A ∩ B))).eq_empty_or_nonempty with he | hne
    · exact .inr ⟨V, hV, hxV, hVΩ, he⟩
    · exact .inl ⟨V, hV, hxV, hVΩ, h hne⟩
  have hdisj : Disjoint H H' := by
    refine disjoint_left.2 fun x ⟨V, hV, hxV, hVΩ, h⟩ ⟨V', hV', hxV', _, h'⟩ => ?_
    -- a point off the common points near any point
    obtain ⟨v, hv, hvC⟩ : ((V ∩ V') \ (A ∩ B)).Nonempty := by
      by_cases hxC : x ∈ A ∩ B
      swap
      · exact ⟨x, ⟨hxV, hxV'⟩, hxC⟩
      obtain ⟨φ, hφ, hφ0, -, hφA, -⟩ := hchart x ⟨hxC, hVΩ hxV⟩
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 ((hV.inter hV').preimage hφ.continuous) 0
        (show φ 0 ∈ V ∩ V' from hφ0 ▸ ⟨hxV, hxV'⟩)
      refine ⟨φ (-((r / 2 : ℝ) : ℂ) * Complex.I), hrs ?_, fun hm => ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · have := (hφA _).1 hm.1
        simp at this
        linarith
    exact eq_empty_iff_forall_notMem.1 h' v ⟨h ⟨hv.1, hvC⟩, hv.2, hvC⟩
  have haH : a ∈ H := (hcov ha).resolve_right fun ⟨V, _, hxV, _, he⟩ =>
    eq_empty_iff_forall_notMem.1 he a ⟨.inl rfl, hxV, haC⟩
  obtain ⟨V, -, hbV, -, hVG⟩ := hΩ.subset_left_of_subset_union hHo hH'o hdisj hcov ⟨a, ha, haH⟩ hb
  exact (hVG ⟨hbV, hbC⟩).resolve_left (Ne.symm hab)

/-- The plane is squashed into a disc about the origin keeping the axis and its two sides. -/
theorem exists_squash_plane {e : ℝ} (he : 0 < e) :
    ∃ s : ℂ → ℂ, IsOpenEmbedding s ∧ s 0 = 0 ∧ range s ⊆ ball 0 e ∧
      ∀ z, (0 ≤ (s z).im ↔ 0 ≤ z.im) ∧ ((s z).im ≤ 0 ↔ z.im ≤ 0) := by
  let c : ℂ → ℝ := fun z => e / (1 + ‖z‖)
  have hc : ∀ z, 0 < c z := fun z => div_pos he (by positivity)
  let s : ℂ → ℂ := fun z => c z • z
  have hs : Continuous s :=
    ((continuous_const (y := e)).div (continuous_const.add continuous_norm)
      fun z : ℂ => (by positivity : (1 : ℝ) + ‖z‖ ≠ 0)).smul continuous_id
  have hn : ∀ z, ‖s z‖ = e * ‖z‖ / (1 + ‖z‖) := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (hc z).le, div_mul_eq_mul_div]
  have hi : Injective s := fun z w h => by
    have h1 := congrArg (fun v : ℂ => ‖v‖) h
    simp only [hn] at h1
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 : ‖z‖ = ‖w‖ := mul_left_cancel₀ he.ne' (by linarith)
    have h3 : c z = c w := by simp only [c, h2]
    simp only [s, h3] at h
    exact smul_right_injective ℂ (hc w).ne' h
  refine ⟨s, .of_continuous_injective_isOpenMap hs hi fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hs.continuousOn hi.injOn, smul_zero _, ?_, fun z => ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [mem_ball_zero_iff, hn, div_lt_iff₀ (by positivity)]
    linarith
  · simp only [s, Complex.smul_im, smul_eq_mul]
    exact ⟨mul_nonneg_iff_of_pos_left (hc z),
      ⟨fun h => nonpos_of_mul_nonpos_right h (hc z),
        fun h => mul_nonpos_of_nonneg_of_nonpos (hc z).le h⟩⟩

/-- The half of a ring on one side of the line through a point is connected. -/
private theorem isPreconnected_halfRing {p : ℂ} (hp : p ≠ 0) {R₁ R₂ : ℝ} (hR : 0 ≤ R₁) :
    IsPreconnected {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂ ∧ 0 < (z / p).im} := by
  have hpn : (0 : ℝ) < ‖p‖ := norm_pos_iff.2 hp
  convert ((isPreconnected_Ioo (a := R₁) (b := R₂)).prod
    (isPreconnected_Ioo (a := (0 : ℝ)) (b := Real.pi))).image
      (fun x : ℝ × ℝ => ((x.1 / ‖p‖ : ℝ) : ℂ) * Complex.exp (x.2 * Complex.I) * p)
      (by fun_prop) using 1
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(‖z‖, Complex.arg (z / p)), ⟨⟨h1, h2⟩,
      lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h3.le) fun e => ?_,
      lt_of_le_of_ne (Complex.arg_le_pi _) fun e => ?_⟩, ?_⟩
    · exact h3.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · exact h3.ne' (Complex.arg_eq_pi_iff.1 e).2
    · show ((‖z‖ / ‖p‖ : ℝ) : ℂ) * _ * p = z
      rw [← norm_div, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hp]
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ1, hθ2⟩, rfl⟩
    have hn : ‖((r / ‖p‖ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) * p‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (div_nonneg (by linarith) hpn.le), div_mul_cancel₀ _ hpn.ne']
    refine ⟨by rw [hn]; exact hr1, by rw [hn]; exact hr2, ?_⟩
    rw [mul_div_cancel_right₀ _ hp, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
    exact mul_pos (div_pos (by linarith) hpn) (Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2)

/-- Two opposite points of a ring are joined through the half of the ring on one side of their
line by a colour changing arc. -/
private theorem exists_halfArc {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) {R₁ R₂ : ℝ}
    (hR : 0 ≤ R₁)
    (hchart : ∀ x ∈ A ∩ B, R₁ < ‖x‖ → ‖x‖ < R₂ → ∃ φ : ℂ → ℂ, IsOpenEmbedding φ ∧ φ 0 = x ∧
      (∀ z, φ z ∈ A ↔ 0 ≤ z.im) ∧ ∀ z, φ z ∈ B ↔ z.im ≤ 0)
    {p : ℂ} (hp1 : R₁ < ‖p‖) (hp2 : ‖p‖ < R₂) (hpC : p ∉ A ∩ B) (hpC' : -p ∉ A ∩ B) :
    ∃ f, IsColourChangingArc A B f ∧ f 0 = p ∧ f 1 = -p ∧
      ∀ x ∈ f '' Icc 0 1,
        x = p ∨ x = -p ∨ x ∈ {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂ ∧ 0 < (z / p).im} := by
  have hp : p ≠ 0 := norm_pos_iff.1 (hR.trans_lt hp1)
  set Ω := {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂ ∧ 0 < (z / p).im}
  have him : Continuous fun z : ℂ => (z / p).im := by fun_prop
  have hΩo : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const him))
  have hring : IsOpen ({z : ℂ | R₁ < ‖z‖} ∩ {z | ‖z‖ < R₂} ∩ (A ∩ B)ᶜ) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter (hA.inter hB).isOpen_compl
  obtain ⟨r, hr, hrp, hrq⟩ : ∃ r > 0,
      ball p r ⊆ {z : ℂ | R₁ < ‖z‖} ∩ {z | ‖z‖ < R₂} ∩ (A ∩ B)ᶜ ∧
      ball (-p) r ⊆ {z : ℂ | R₁ < ‖z‖} ∩ {z | ‖z‖ < R₂} ∩ (A ∩ B)ᶜ := by
    obtain ⟨r₁, h1, h1'⟩ := Metric.isOpen_iff.1 hring p ⟨⟨hp1, hp2⟩, hpC⟩
    obtain ⟨r₂, h2, h2'⟩ := Metric.isOpen_iff.1 hring (-p)
      ⟨⟨show R₁ < ‖-p‖ by rwa [norm_neg], show ‖-p‖ < R₂ by rwa [norm_neg]⟩, hpC'⟩
    exact ⟨min r₁ r₂, lt_min h1 h2, (ball_subset_ball (min_le_left _ _)).trans h1',
      (ball_subset_ball (min_le_right _ _)).trans h2'⟩
  have hpn := norm_pos_iff.2 hp
  set η : ℝ := r / 2 / ‖p‖ with hη
  have hη0 : 0 < η := div_pos (half_pos hr) hpn
  set d : ℂ := (η : ℂ) * Complex.I * p with hd
  have hdn : ‖d‖ < r := by
    rw [hd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hη0.le, hη, div_mul_cancel₀ _ hpn.ne']
    linarith
  have hd0 : d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hη0.ne') Complex.I_ne_zero) hp
  have hdiv : ∀ t : ℝ, ((t : ℂ) * d / p).im = t * η := fun t => by
    rw [hd, mul_div_assoc, mul_div_cancel_right₀ _ hp]
    simp
  have hball : ∀ (c : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → c + (t : ℂ) * d ∈ ball c r := fun c t ht => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt hdn
  have h1 : IsColourChangingArc A B (fun t : ℝ => p + (t : ℂ) * (p + d - p)) :=
    .of_segment_compl (by simpa using hd0) fun t ht => by
      rw [add_sub_cancel_left]
      exact (hrp (hball p t ht)).2
  have h3' : IsColourChangingArc A B (fun t : ℝ => -p + (t : ℂ) * (-p + d - -p)) :=
    .of_segment_compl (by simpa using hd0) fun t ht => by
      rw [add_sub_cancel_left]
      exact (hrq (hball (-p) t ht)).2
  obtain ⟨h3, h3I⟩ := h3'.reverse
  have hin : ∀ c : ℂ, (c = p ∨ c = -p) → ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 →
      c + (t : ℂ) * d ∈ Ω ∧ c + (t : ℂ) * d ∉ A ∩ B := by
    intro c hc t ht ht0
    have him : (c / p).im = 0 := by rcases hc with rfl | rfl <;> simp [neg_div, div_self hp]
    have hm : c + (t : ℂ) * d ∈ {z : ℂ | R₁ < ‖z‖} ∩ {z | ‖z‖ < R₂} ∩ (A ∩ B)ᶜ := by
      rcases hc with rfl | rfl
      exacts [hrp (hball _ t ht), hrq (hball _ t ht)]
    refine ⟨⟨hm.1.1, hm.1.2, ?_⟩, hm.2⟩
    rw [add_div, Complex.add_im, him, hdiv, zero_add]
    exact mul_pos (ht.1.lt_of_ne (Ne.symm ht0)) hη0
  obtain ⟨ha, haC⟩ := hin p (.inl rfl) 1 (by norm_num) one_ne_zero
  obtain ⟨hb, hbC⟩ := hin (-p) (.inr rfl) 1 (by norm_num) one_ne_zero
  simp only [Complex.ofReal_one, one_mul] at ha haC hb hbC
  have hne : p + d ≠ -p + d := fun e => hp (self_eq_neg.1 (add_right_cancel e))
  obtain ⟨f, hf, hf0, hf1, hfI⟩ := exists_isColourChangingArc hA hB hΩo
    (isPreconnected_halfRing hp hR) (fun x hx => by
      obtain ⟨φ, hφ, hφ0, hφA, hφB⟩ := hchart x hx.1 hx.2.1 hx.2.2.1
      -- the chart is cut down to the half
      obtain ⟨e, he, hes⟩ := Metric.isOpen_iff.1 (hΩo.preimage hφ.continuous) 0
        (show φ 0 ∈ Ω from hφ0 ▸ hx.2)
      obtain ⟨q, hq, hq0, hqe, hqs⟩ := exists_squash_plane he
      exact ⟨φ ∘ q, hφ.comp hq, by simp [hq0, hφ0],
        range_subset_iff.2 fun z => hes (hqe (mem_range_self z)),
        fun z => (hφA _).trans (hqs z).1, fun z => (hφB _).trans (hqs z).2⟩) ha haC hb hbC hne
  have hnone : ∀ {c : ℂ}, (∀ t ∈ Icc (0 : ℝ) 1, c + (t : ℂ) * d ∉ A ∩ B) →
      (fun t : ℝ => c + (t : ℂ) * (c + d - c)) '' Icc 0 1 ∩ (A ∩ B) = ∅ := fun {c} h =>
    eq_empty_of_forall_notMem fun x ⟨⟨t, ht, e⟩, hx⟩ =>
      h t ht (by subst e; simpa only [add_sub_cancel_left] using hx)
  have he3 := hnone fun t ht => (hrq (hball (-p) t ht)).2
  have he1 := hnone fun t ht => (hrp (hball p t ht)).2
  have hfne : f 0 ≠ (fun t : ℝ => -p + ((1 - t : ℝ) : ℂ) * (-p + d - -p)) 1 := by
    rw [hf0]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero]
    intro e
    have h := ha.2.2
    rw [e, neg_div, div_self hp] at h
    simp at h
  obtain ⟨g, hg, hg0, hg1, hgI⟩ := hf.splice h3 (by rw [hf1]; simp) hfne
    (by rw [h3I, inter_assoc, he3, inter_empty])
  obtain ⟨k, hk, hk0, hk1, hkI⟩ := h1.splice hg (by simpa [hg0] using hf0.symm)
    (by rw [hg1]; simpa using fun e => hp (self_eq_neg.1 e))
    (by rw [inter_right_comm, he1, empty_inter])
  refine ⟨k, hk, by simpa using hk0, by simp [hk1, hg1], fun x hx => ?_⟩
  rcases hkI hx with ⟨t, ht, rfl⟩ | hx
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact .inl (by simp)
    · simp only [add_sub_cancel_left]
      exact .inr (.inr (hin p (.inl rfl) t ht ht0).1)
  rcases hgI hx with hx | hx
  · exact .inr (.inr (hfI hx))
  rw [h3I] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rcases eq_or_ne t 0 with rfl | ht0
  · exact .inr (.inl (by simp))
  · simp only [add_sub_cancel_left]
    exact .inr (.inr (hin (-p) (.inr rfl) t ht ht0).1)

/-- Two colour changing arcs with the same ends, meeting in these alone, make a Jordan curve
which changes colour where it meets the common points. -/
private theorem exists_circle_of_arcs {A B : Set ℂ} {f g : ℝ → ℂ} (hf : IsColourChangingArc A B f)
    (hg : IsColourChangingArc A B g) (hfg : f 1 = g 0) (hgf : g 1 = f 0)
    (hmeet : f '' Icc 0 1 ∩ g '' Icc 0 1 ⊆ {f 0, f 1}) :
    ∃ κ : Circle → ℂ, Continuous κ ∧ Injective κ ∧
      range κ = f '' Icc 0 1 ∪ g '' Icc 0 1 ∧ (A ∩ B ∩ range κ).Finite ∧
      ∀ x ∈ A ∩ B ∩ range κ, x ∈ closure (range κ \ A) ∧ x ∈ closure (range κ \ B) := by
  let k : ℝ → ℂ := fun t => if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)
  have hkl : ∀ t, t ≤ 1 / 2 → k t = f (2 * t) := fun t ht => if_pos ht
  have hkr : ∀ t, 1 / 2 ≤ t → k t = g (2 * t - 1) := fun t ht => by
    rcases ht.lt_or_eq with ht | rfl
    · exact if_neg (not_le.2 ht)
    · rw [hkl _ le_rfl]
      norm_num [hfg]
  have hk01 : k 0 = k 1 := by
    rw [hkl 0 (by norm_num), hkr 1 (by norm_num)]
    norm_num [hgf]
  have hkc : ContinuousOn k (Icc 0 1) := by
    rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    exact ((hf.continuousOn.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => hkl t ht.2).union_of_isClosed
      ((hg.continuousOn.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => hkr t ht.1)
      isClosed_Icc isClosed_Icc
  have hkimg : k '' Ico 0 1 = f '' Icc 0 1 ∪ g '' Icc 0 1 := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      rcases le_total t (1 / 2) with h | h
      · exact .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (hkl t h).symm⟩
      · exact .inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, (hkr t h).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hkl _ (by linarith [ht.2])]
      congr 1
      ring
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h1 | rfl
      · refine ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        rw [hkr _ (by linarith [ht.1])]
        congr 1
        ring
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [hkl 0 (by norm_num)]; norm_num [hgf]⟩
  have hki : InjOn k (Ico 0 1) := by
    have key : ∀ {s t}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → s ≤ t → k s = k t → s = t := by
      intro s t hs ht hst e
      rcases le_total t (1 / 2) with h2 | h2
      · rw [hkl s (hst.trans h2), hkl t h2] at e
        linarith [hf.injOn ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ e]
      rcases le_total s (1 / 2) with h1 | h1
      · rw [hkl s h1, hkr t h2] at e
        have hsI : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
        have htI : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
        rcases hmeet ⟨mem_image_of_mem f hsI, e ▸ mem_image_of_mem g htI⟩ with h | h
        · have := hg.injOn htI (right_mem_Icc.2 zero_le_one) (by rw [← e, h, hgf])
          linarith [ht.2]
        · have := hf.injOn hsI (right_mem_Icc.2 zero_le_one) h
          have := hg.injOn htI (left_mem_Icc.2 zero_le_one) (by rw [← e, h, hfg])
          linarith
      · rw [hkr s h1, hkr t h2] at e
        linarith [hg.injOn ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ e]
    intro s hs t ht e
    rcases le_total s t with hst | hst
    exacts [key hs ht hst e, (key ht hs hst e.symm).symm]
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let H := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let κ : Circle → ℂ := AddCircle.liftIco 1 0 k ∘ H.symm
  have hκc : Continuous κ :=
    (AddCircle.liftIco_zero_continuous hk01 hkc).comp H.symm.continuous
  have hκi : Injective κ := by
    refine Injective.comp (fun a b e => ?_) H.symm.injective
    simp only [AddCircle.liftIco, comp_apply, domRestrict_apply] at e
    have h1 := (AddCircle.equivIco 1 0 a).2
    have h2 := (AddCircle.equivIco 1 0 b).2
    simp only [zero_add] at h1 h2
    exact (AddCircle.equivIco 1 0).injective (Subtype.ext (hki h1 h2 e))
  have hκr : range κ = k '' Ico 0 1 := by
    rw [range_comp, H.symm.surjective.range_eq, image_univ]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      have h1 := (AddCircle.equivIco 1 0 a).2
      simp only [zero_add] at h1
      exact ⟨_, h1, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t : AddCircle (1 : ℝ)), AddCircle.liftIco_zero_coe_apply ht⟩
  rw [hkimg] at hκr
  refine ⟨κ, hκc, hκi, hκr, ?_, fun x ⟨hxC, hx⟩ => ?_⟩
  · rw [hκr, inter_comm, union_inter_distrib_right]
    exact hf.finite.union hg.finite
  · rw [hκr] at hx ⊢
    rcases hx with hx | hx
    · exact (hf.change x ⟨hx, hxC⟩).imp
        (fun h => closure_mono (sdiff_subset_sdiff_left subset_union_left) h)
        fun h => closure_mono (sdiff_subset_sdiff_left subset_union_left) h
    · exact (hg.change x ⟨hx, hxC⟩).imp
        (fun h => closure_mono (sdiff_subset_sdiff_left subset_union_right) h)
        fun h => closure_mono (sdiff_subset_sdiff_left subset_union_right) h

/-- A Jordan curve in a ring that is made of an arc in either half of it has the hole inside. -/
private theorem exists_inside {R₁ R₂ : ℝ} (hR : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) {A B : Set ℂ}
    {f g : ℝ → ℂ} (hf : IsColourChangingArc A B f) (hg : IsColourChangingArc A B g)
    {p : ℂ} (hp1 : R₁ < ‖p‖) (hp2 : ‖p‖ < R₂) (hf0 : f 0 = p) (hf1 : f 1 = -p) (hg0 : g 0 = -p)
    (hg1 : g 1 = p)
    (hfI : ∀ x ∈ f '' Icc 0 1,
      x = p ∨ x = -p ∨ x ∈ {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂ ∧ 0 < (z / p).im})
    (hgI : ∀ x ∈ g '' Icc 0 1,
      x = -p ∨ x = p ∨ x ∈ {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂ ∧ (z / p).im < 0})
    {κ : Circle → ℂ} (hκc : Continuous κ) (hκi : Injective κ)
    (hγr : range κ = f '' Icc 0 1 ∪ g '' Icc 0 1) :
    (∀ x ∈ range κ, R₁ < ‖x‖ ∧ ‖x‖ < R₂) ∧
      ∃ Ω, IsOpen Ω ∧ closedBall 0 R₁ ⊆ Ω ∧ Ω ⊆ ball 0 R₂ ∧ frontier Ω = range κ := by
  have hp : p ≠ 0 := norm_pos_iff.1 (hR.trans_lt hp1)
  obtain ⟨F, hFc, -, -, hΩo, hΩb, -, hΩfr⟩ := exists_jordan_disc hκc hκi
  set Ω := F '' ball 0 1
  have hring : ∀ x ∈ range κ, R₁ < ‖x‖ ∧ ‖x‖ < R₂ := fun x hx => by
    rcases hγr.subset hx with hx | hx
    · rcases hfI x hx with rfl | rfl | h
      exacts [⟨hp1, hp2⟩, by rw [norm_neg]; exact ⟨hp1, hp2⟩, ⟨h.1, h.2.1⟩]
    · rcases hgI x hx with rfl | rfl | h
      exacts [by rw [norm_neg]; exact ⟨hp1, hp2⟩, ⟨hp1, hp2⟩, ⟨h.1, h.2.1⟩]
  have hfr : frontier Ω = range κ := hΩfr
  -- a connected set off the curve is inside or outside
  have hside : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (range κ) → (S ∩ Ω).Nonempty →
      S ⊆ Ω := fun S hS hd hne => hS.subset_left_of_subset_union hΩo
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
    (fun x hx => or_iff_not_imp_left.2 fun hxΩ hxc => disjoint_left.1 hd hx
      (hfr ▸ (hΩo.frontier_eq ▸ ⟨hxc, hxΩ⟩ : x ∈ frontier Ω))) hne
  have hout : Ω ⊆ ball 0 R₂ := fun x hx => by
    rw [mem_ball_zero_iff]
    by_contra! hxR
    have hx0 : 0 < ‖x‖ := (hR.trans_lt hR₁₂).trans_le hxR
    set L := (fun s : ℝ => s • x) '' Ici 1
    have hL : L ⊆ Ω := hside L (isPreconnected_Ici.image _ (by fun_prop))
      (disjoint_left.2 fun y ⟨s, hs, hy⟩ hyγ => by
        have := (hring y hyγ).2
        rw [← hy, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)] at this
        nlinarith [mem_Ici.1 hs]) ⟨x, ⟨1, mem_Ici.2 le_rfl, one_smul _ x⟩, hx⟩
    obtain ⟨c, hc⟩ := hΩb.subset_ball 0
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 1 ≤ s ∧ c ≤ s * ‖x‖ :=
      ⟨max 1 (c / ‖x‖), le_max_left _ _, by
        rw [← div_le_iff₀ hx0]; exact le_max_right _ _⟩
    have := mem_ball_zero_iff.1 (hc (hL ⟨s, hs, rfl⟩))
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)] at this
    linarith
  have hin : (0 : ℂ) ∈ Ω := by
    by_contra h0
    -- then the inside would lie on one side of the line
    have haxis : ∀ x ∈ Ω, (x / p).im ≠ 0 := fun x hx him => by
      have hx' : x = ((x / p).re : ℂ) * p := by
        rw [show ((x / p).re : ℂ) = x / p from Complex.ext (by simp) (by simp [him]),
          div_mul_cancel₀ _ hp]
      set a := (x / p).re
      have hxn : ‖x‖ = |a| * ‖p‖ := by
        conv_lhs => rw [hx', norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hline : ∀ J : Set ℝ, IsPreconnected J → (∀ s ∈ J, |s| ≠ 1) → a ∈ J →
          ∀ s ∈ J, (s : ℂ) * p ∈ Ω := fun J hJ hJ1 haJ s hs =>
        hside ((fun s : ℝ => (s : ℂ) * p) '' J) (hJ.image _ (by fun_prop))
          (disjoint_left.2 fun y ⟨s, hs, hy⟩ hyγ => by
            have hs0 : ((s : ℂ) * p / p).im = 0 := by simp [mul_div_cancel_right₀ _ hp]
            have hcase : (s : ℂ) * p = p ∨ (s : ℂ) * p = -p := by
              rcases hγr.subset hyγ with h | h
              · rcases hfI y h with e | e | h
                exacts [.inl (hy.trans e), .inr (hy.trans e),
                  absurd (hy ▸ h.2.2) (by rw [hs0]; exact lt_irrefl 0)]
              · rcases hgI y h with e | e | h
                exacts [.inr (hy.trans e), .inl (hy.trans e),
                  absurd (hy ▸ h.2.2) (by rw [hs0]; exact lt_irrefl 0)]
            refine hJ1 s hs ?_
            rcases hcase with e | e
            · have : (s : ℂ) = 1 := mul_right_cancel₀ hp (e.trans (one_mul p).symm)
              simp [show s = 1 by exact_mod_cast this]
            · have : (s : ℂ) = -1 := mul_right_cancel₀ hp (e.trans (neg_one_mul p).symm)
              simp [show s = -1 by exact_mod_cast this])
          ⟨x, ⟨a, haJ, hx'.symm⟩, hx⟩ ⟨s, hs, rfl⟩
      have hxR := mem_ball_zero_iff.1 (hout hx)
      have hxγ : x ∉ range κ := fun h => (hΩo.frontier_eq ▸ hfr.symm ▸ h : x ∈ closure Ω \ Ω).2 hx
      rcases lt_trichotomy |a| 1 with h | h | h
      · refine h0 ?_
        simpa using hline (Ioo (-1) 1) isPreconnected_Ioo
          (fun s hs => (abs_lt.2 hs).ne) (abs_lt.1 h) 0 (by norm_num)
      · refine hxγ (hγr.symm.subset (.inl ?_))
        rw [hx']
        rcases (abs_eq zero_le_one).1 h with e | e <;> rw [e]
        · exact ⟨0, left_mem_Icc.2 zero_le_one, by simp [hf0]⟩
        · exact ⟨1, right_mem_Icc.2 zero_le_one, by simp [hf1]⟩
      · have hpn := norm_pos_iff.2 hp
        set m := max |a| (R₂ / ‖p‖)
        have hm : R₂ ≤ m * ‖p‖ := (div_le_iff₀ hpn).1 (le_max_right _ _)
        rcases lt_abs.1 h with h' | h'
        · have := mem_ball_zero_iff.1 (hout (hline (Ioi 1) isPreconnected_Ioi
            (fun s hs => ((mem_Ioi.1 hs).trans_le (le_abs_self s)).ne') h' m
            (h.trans_le (le_max_left _ _))))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (zero_lt_one.trans (h.trans_le (le_max_left _ _)))] at this
          linarith
        · have := mem_ball_zero_iff.1 (hout (hline (Iio (-1)) isPreconnected_Iio
            (fun s hs => ((lt_neg.1 (mem_Iio.1 hs)).trans_le (neg_le_abs s)).ne') (lt_neg.1 h')
            (-m) (neg_lt_neg (h.trans_le (le_max_left _ _)))))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_pos (zero_lt_one.trans (h.trans_le (le_max_left _ _)))] at this
          linarith
    have hmid : ∀ F : ℝ → ℂ, IsColourChangingArc A B F → F 0 ≠ F 1 → (F 0 = p ∨ F 0 = -p) →
        (F 1 = p ∨ F 1 = -p) → F (1 / 2) ≠ p ∧ F (1 / 2) ≠ -p := by
      intro F hF hne h0' h1'
      have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have hn0 : F (1 / 2) ≠ F 0 := fun e => by
        have := hF.injOn hh (left_mem_Icc.2 zero_le_one) e
        norm_num at this
      have hn1 : F (1 / 2) ≠ F 1 := fun e => by
        have := hF.injOn hh (right_mem_Icc.2 zero_le_one) e
        norm_num at this
      rcases h0' with e0 | e0 <;> rcases h1' with e1 | e1
      · exact absurd (e0.trans e1.symm) hne
      · exact ⟨e0 ▸ hn0, e1 ▸ hn1⟩
      · exact ⟨e1 ▸ hn1, e0 ▸ hn0⟩
      · exact absurd (e0.trans e1.symm) hne
    have hpp : p ≠ -p := fun e => hp (self_eq_neg.1 e)
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨hfa, hfb⟩ := hmid f hf (by rw [hf0, hf1]; exact hpp) (.inl hf0) (.inr hf1)
    obtain ⟨hga, hgb⟩ := hmid g hg (by rw [hg0, hg1]; exact hpp.symm) (.inr hg0) (.inl hg1)
    have hup := (((hfI _ (mem_image_of_mem f hh)).resolve_left hfa).resolve_left hfb).2.2
    have hdown := (((hgI _ (mem_image_of_mem g hh)).resolve_left hgb).resolve_left hga).2.2
    have hpos : IsOpen {z : ℂ | 0 < (z / p).im} := isOpen_lt continuous_const (by fun_prop)
    have hneg : IsOpen {z : ℂ | (z / p).im < 0} := isOpen_lt (by fun_prop) continuous_const
    have hmem : ∀ {y}, y ∈ f '' Icc 0 1 ∪ g '' Icc 0 1 → y ∈ closure Ω := fun hy =>
      frontier_subset_closure (hfr.symm.subset (hγr.symm.subset hy))
    obtain ⟨y, hy1, hy2⟩ :=
      _root_.mem_closure_iff.1 (hmem (.inl (mem_image_of_mem f hh))) _ hpos hup
    obtain ⟨z, hz1, hz2⟩ :=
      _root_.mem_closure_iff.1 (hmem (.inr (mem_image_of_mem g hh))) _ hneg hdown
    obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Ω, (w / p).im = 0 := by
      have hΩc : IsPreconnected Ω :=
        (convex_ball (0 : ℂ) 1).isPreconnected.image F (hFc.mono ball_subset_closedBall)
      exact hΩc.intermediate_value hz2 hy2
        (by fun_prop : Continuous fun w : ℂ => (w / p).im).continuousOn
        ⟨hz1.le, hy1.le⟩
    exact haxis w hw hw0
  exact ⟨hring, Ω, hΩo, hside _ (convex_closedBall 0 R₁).isPreconnected
    (disjoint_left.2 fun x hx hxγ => (hring x hxγ).1.not_ge (mem_closedBall_zero_iff.1 hx))
    ⟨0, mem_closedBall_self hR, hin⟩, hout, hfr⟩

/-- A ring holds a Jordan curve round its hole which meets the common points of two colours
finitely often, changing colour each time, if these points have charts to the half planes. -/
theorem exists_colourChangingCircle {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) {R₁ R₂ : ℝ}
    (hR : 0 ≤ R₁) (hR₁₂ : R₁ < R₂)
    (hchart : ∀ x ∈ A ∩ B, R₁ < ‖x‖ → ‖x‖ < R₂ → ∃ φ : ℂ → ℂ, IsOpenEmbedding φ ∧ φ 0 = x ∧
      (∀ z, φ z ∈ A ↔ 0 ≤ z.im) ∧ ∀ z, φ z ∈ B ↔ z.im ≤ 0) :
    ∃ γ : sphere (0 : ℂ) 1 → ℂ, Continuous γ ∧ Injective γ ∧
      (∀ u, R₁ < ‖γ u‖ ∧ ‖γ u‖ < R₂) ∧ (A ∩ B ∩ range γ).Finite ∧
      (∀ x ∈ A ∩ B ∩ range γ, x ∈ closure (range γ \ A) ∧ x ∈ closure (range γ \ B)) ∧
      ∃ Ω, IsOpen Ω ∧ closedBall 0 R₁ ⊆ Ω ∧ Ω ⊆ ball 0 R₂ ∧ frontier Ω = range γ := by
  -- two opposite points off the common points
  set W := {z : ℂ | R₁ < ‖z‖} ∩ {z | ‖z‖ < R₂}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hdense : ∀ V : Set ℂ, IsOpen V → V ⊆ W → V.Nonempty → (V \ (A ∩ B)).Nonempty := by
    rintro V hV hVW ⟨x, hx⟩
    by_cases hxC : x ∈ A ∩ B
    swap
    · exact ⟨x, hx, hxC⟩
    obtain ⟨φ, hφ, hφ0, hφA, -⟩ := hchart x hxC (hVW hx).1 (hVW hx).2
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (hV.preimage hφ.continuous) 0
      (show φ 0 ∈ V from hφ0 ▸ hx)
    refine ⟨φ (-((r / 2 : ℝ) : ℂ) * Complex.I), hrs ?_, fun hm => ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    · have := (hφA _).1 hm.1
      simp at this
      linarith
  have hW₁ : (W \ (A ∩ B)).Nonempty := hdense W hW subset_rfl
    ⟨((R₁ + R₂) / 2 : ℝ), by
      constructor <;> simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs] <;>
        rw [abs_of_pos (by linarith)] <;> linarith⟩
  obtain ⟨p, ⟨hpn, hpC'⟩, hpC⟩ := hdense (Neg.neg ⁻¹' (W \ (A ∩ B)))
    ((hW.sdiff (hA.inter hB)).preimage continuous_neg) (fun z hz => by simpa [W] using hz.1)
    (hW₁.preimage neg_surjective)
  have hp1 : R₁ < ‖p‖ := by simpa [W] using hpn.1
  have hp2 : ‖p‖ < R₂ := by simpa [W] using hpn.2
  have hp : p ≠ 0 := norm_pos_iff.1 (hR.trans_lt hp1)
  obtain ⟨f, hf, hf0, hf1, hfI⟩ := exists_halfArc hA hB hR hchart hp1 hp2 hpC hpC'
  obtain ⟨g, hg, hg0, hg1, hgI⟩ := exists_halfArc hA hB hR hchart (p := -p) (by rwa [norm_neg])
    (by rwa [norm_neg]) hpC' (by rwa [neg_neg])
  rw [neg_neg] at hg1
  simp only [neg_neg, div_neg, Complex.neg_im, neg_pos] at hgI
  have hmeet : f '' Icc 0 1 ∩ g '' Icc 0 1 ⊆ {p, -p} := fun x ⟨h1, h2⟩ => by
    rcases hfI x h1 with e | e | h1
    · exact .inl e
    · exact .inr e
    rcases hgI x h2 with e | e | h2
    · exact .inr e
    · exact .inl e
    · exact absurd h1.2.2 (not_lt.2 h2.2.2.le)
  obtain ⟨κ, hκc, hκi, hκr, hfin, hchange⟩ := exists_circle_of_arcs hf hg (hf1.trans hg0.symm)
    (hg1.trans hf0.symm) (by rw [hf0, hf1]; exact hmeet)
  obtain ⟨hring, Ω, hΩo, hin, hout, hfr⟩ := exists_inside hR hR₁₂ hf hg hp1 hp2 hf0 hf1 hg0 hg1
    hfI hgI hκc hκi hκr
  let γ : sphere (0 : ℂ) 1 → ℂ := fun u => κ ⟨u, u.2⟩
  have hγr : range γ = range κ := Subset.antisymm (range_subset_iff.2 fun u => mem_range_self _)
    (range_subset_iff.2 fun v => ⟨⟨v, v.2⟩, rfl⟩)
  refine ⟨γ, hκc.comp (by fun_prop), fun u v e => Subtype.ext (congrArg Subtype.val (hκi e) :),
    fun u => hring _ (hγr.subset (mem_range_self u)), ?_⟩
  rw [hγr]
  exact ⟨hfin, hchange, Ω, hΩo, hin, hout, hfr⟩

end Canon

end
