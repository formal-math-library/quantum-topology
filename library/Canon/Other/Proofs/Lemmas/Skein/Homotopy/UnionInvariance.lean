import Canon.Other.Proofs.Lemmas.Skein.Homotopy.DelayHit
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SingleHit
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Unions of isotopic links have one skein class at a parameter equal to its inverse

An isotopy of a link may pass through a fixed link. In general position it does so at finitely
many moments, each a regular hit, and each changes the value of a pair invariant by its involution, so
not at all when this is the identity. The skein class
of the union is such an invariant when the parameter is equal to its inverse, so it then only
depends on the isotopy classes of the two links.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {R : Type*}
  [CommRing R] {A : Rˣ}

/-- At a parameter equal to its inverse the skein class of the union is a pair invariant. -/
lemma isPairInvariant_mk_union (hA : (A : R) = ↑A⁻¹) :
    IsPairInvariant o fun (L K : FramedLink I M) hd => SkeinModule.mk o R A (L.union K hd) where
  involutive _ := rfl
  family n m Γ Δ hΓ hΔ hd _ := by
    refine SkeinModule.mk_eq_mk_of_isIsotopic ?_
    have e : ∀ s, (hΓ.member s).union (hΔ.member s) (hd s) = (hΓ.append hΔ hd).member s :=
      fun s => by
        simp only [FramedLink.union, IsSmoothFamily.member, FramedLink.mk.injEq, heq_eq_eq,
          true_and]
        funext i t
        induction i using Fin.addCases <;> simp
    rw [e, e]
    exact (hΓ.append hΔ hd).isIsotopic
  support hd hd' h := SkeinModule.mk_eq_mk_of_isIsotopic <| FramedLink.isIsotopic_of_support_eq <|
    by rw [FramedLink.support_union, FramedLink.support_union, h]
  crossing _ _ hφ h h' _ _ _ := mk_eq_of_switched hA hφ h h'

section Invariant

variable {α : Type*} {τ : α → α} {f : ∀ L K : FramedLink I M, Disjoint L.image K.image → α}

variable {n : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A member without hits is disjoint from the link. -/
lemma disjoint_of_hits {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ)
    (K : FramedLink I M) {S : Set ℝ} {s : ℝ} (hs : s ∈ S)
    (hno : ∀ x ∈ hits Φ K.curve S, x.2.2.1 ≠ s) : Disjoint (hΦ.member s).image K.image :=
  hΦ.disjoint_member_image K fun _ _ _ _ e => hno _ (mem_hits_fract hΦ K.periodic_curve hs e) rfl

/-- A family of links that meets a fixed link only regularly changes a pair invariant by its
involution once for each hit. -/
theorem IsPairInvariant.eq_iterate_of_regular (hf : IsPairInvariant o f τ) (hE : finrank ℝ E = 3)
    (K : FramedLink I M)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ) {a b : ℝ} (hab : a ≤ b)
    (hreg : IsRegularOn Φ K.curve (Icc a b)) (ha : Disjoint (hΦ.member a).image K.image)
    (hb : Disjoint (hΦ.member b).image K.image) :
    f (hΦ.member a) K ha =
      τ^[(hits Φ K.curve (Icc a b)).ncard] (f (hΦ.member b) K hb) := by
  induction hN : (hits Φ K.curve (Icc a b)).ncard using Nat.strong_induction_on
    generalizing Φ a b with
  | h N ih =>
  -- two hits at different times split the interval
  have split : ∀ {Ψ : Fin n → ℝ × ℝ → TangentBundle I M} (hΨ : IsSmoothFamily Ψ)
      (ha' : Disjoint (hΨ.member a).image K.image) (hb' : Disjoint (hΨ.member b).image K.image),
      IsRegularOn Ψ K.curve (Icc a b) → (hits Ψ K.curve (Icc a b)).ncard ≤ N →
      ∀ x ∈ hits Ψ K.curve (Icc a b), ∀ y ∈ hits Ψ K.curve (Icc a b), x.2.2.1 < y.2.2.1 →
      f (hΨ.member a) K ha' =
        τ^[(hits Ψ K.curve (Icc a b)).ncard] (f (hΨ.member b) K hb') := by
    intro Ψ hΨ ha' hb' hr hcard x hx y hy hxy
    have hfin := finite_hits hΨ K.contMDiff_curve isCompact_Icc hr
    obtain ⟨s, hs, hnot⟩ := ((Ioo_infinite hxy).sdiff (hfin.image fun z => z.2.2.1)).nonempty
    have has : a ≤ s := hx.1.1.trans hs.1.le
    have hsb : s ≤ b := hs.2.le.trans hy.1.2
    have hd : Disjoint (hΨ.member s).image K.image :=
      disjoint_of_hits hΨ K (S := Icc a b) ⟨has, hsb⟩ fun z hz e => hnot ⟨z, hz, e⟩
    have hlt : ∀ {c d : ℝ} {z : Fin n × Fin K.numComponents × ℝ × ℝ × ℝ}, Icc c d ⊆ Icc a b →
        z ∈ hits Ψ K.curve (Icc a b) →
        z.2.2.1 ∉ Icc c d → (hits Ψ K.curve (Icc c d)).ncard < N := fun hsub hz hz' =>
      (Set.ncard_lt_ncard ((hits_mono hsub).ssubset_of_ne fun e => hz' (e.symm ▸ hz).1) hfin
        ).trans_le hcard
    have hu : hits Ψ K.curve (Icc a b) = hits Ψ K.curve (Icc a s) ∪ hits Ψ K.curve (Icc s b) := by
      ext z
      simp only [hits, ← Icc_union_Icc_eq_Icc has hsb, mem_union, mem_setOf_eq]
      tauto
    have hdis : Disjoint (hits Ψ K.curve (Icc a s)) (hits Ψ K.curve (Icc s b)) :=
      Set.disjoint_left.2 fun z h₁ h₂ => hnot ⟨z, hits_mono (Icc_subset_Icc le_rfl hsb) h₁,
        le_antisymm h₁.1.2 h₂.1.1⟩
    rw [hu, ncard_union_eq hdis (hfin.subset (hits_mono (Icc_subset_Icc le_rfl hsb)))
      (hfin.subset (hits_mono (Icc_subset_Icc has le_rfl))), Function.iterate_add_apply]
    exact (ih _ (hlt (Icc_subset_Icc le_rfl hsb) hy fun h => hs.2.not_ge h.2) hΨ has
        (hr.mono (Icc_subset_Icc le_rfl hsb)) ha' hd rfl).trans
      (congrArg _ (ih _ (hlt (Icc_subset_Icc has le_rfl) hx fun h => hs.1.not_ge h.1) hΨ hsb
        (hr.mono (Icc_subset_Icc has le_rfl)) hd hb' rfl))
  by_cases h0 : hits Φ K.curve (Icc a b) = ∅
  · rw [← hN, h0, ncard_empty]
    exact hf.eq_of_family_left hΦ K (fun s hs => disjoint_of_hits hΦ K (uIcc_of_le hab ▸ hs)
      (by simp [h0])) ha hb
  obtain ⟨⟨i₀, j₀, s₀, t₀, u₀⟩, hx⟩ := nonempty_iff_ne_empty.2 h0
  obtain ⟨hs, ht, hu, hhit⟩ := id hx
  by_cases hall : ∀ y ∈ hits Φ K.curve (Icc a b), y.2.2.1 = s₀
  swap
  · push Not at hall
    obtain ⟨y, hy, hne⟩ := hall
    rcases hne.lt_or_gt with h | h
    exacts [hN ▸ split hΦ ha hb hreg hN.le y hy _ hx h,
      hN ▸ split hΦ ha hb hreg hN.le _ hx y hy h]
  have hne : ∀ c, Disjoint (hΦ.member c).image K.image → s₀ ≠ c := fun c hc e =>
    hc.le_bot ⟨FramedLink.mem_image.2 ⟨i₀, t₀, rfl⟩,
      FramedLink.mem_image.2 ⟨j₀, u₀, show K.curve j₀ u₀ = (Φ i₀ (c, t₀)).proj from
        e ▸ hhit.symm⟩⟩
  have hs₀ : s₀ ∈ Ioo a b := ⟨hs.1.lt_of_ne (hne a ha).symm, hs.2.lt_of_ne (hne b hb)⟩
  by_cases hone : ∀ y ∈ hits Φ K.curve (Icc a b), y.1 = i₀ ∧ y.2.2.2.1 = t₀
  · -- a single hit
    set ε := min (s₀ - a) (b - s₀)
    have hε : 0 < ε := lt_min (sub_pos.2 hs₀.1) (sub_pos.2 hs₀.2)
    have hεa : a ≤ s₀ - ε := by linarith [min_le_left (s₀ - a) (b - s₀)]
    have hεb : s₀ + ε ≤ b := by linarith [min_le_right (s₀ - a) (b - s₀)]
    have honly : ∀ i s t j u, |s - s₀| ≤ ε → (Φ i (s, t)).proj = K.curve j u →
        s = s₀ ∧ i = i₀ ∧ j = j₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ ∃ k : ℤ, u = u₀ + k := by
      intro i s t j u hsε e
      obtain ⟨h1, h2⟩ := abs_le.1 hsε
      have hy := mem_hits_fract hΦ K.periodic_curve (S := Icc a b)
        ⟨by linarith, by linarith⟩ e
      obtain rfl : s = s₀ := hall _ hy
      obtain ⟨rfl, h3⟩ := hone _ hy
      change Int.fract t = t₀ at h3
      have h4 : K.curve j (Int.fract u) = K.curve j₀ u₀ :=
        (hy.2.2.2.symm.trans (by rw [h3])).trans hhit
      obtain ⟨rfl, m, hm⟩ := K.isFramedLinkBand.injective _ _ _ _ h4
      refine ⟨rfl, rfl, rfl, ⟨⌊t⌋, by rw [← h3, Int.fract_add_floor]⟩, ⟨⌊u⌋, ?_⟩⟩
      rw [show u₀ = Int.fract u from eq_of_mem_Ico_of_sub_eq_int hy.2.2.1 hu hm,
        Int.fract_add_floor]
    have free : ∀ s ∈ Icc a b, s ≠ s₀ → Disjoint (hΦ.member s).image K.image := fun s hs' hne' =>
      disjoint_of_hits hΦ K hs' fun z hz e => hne' (e.symm.trans (hall z hz))
    have g₁ : ∀ s ∈ uIcc a (s₀ - ε), Disjoint (hΦ.member s).image K.image := fun s h => by
      rw [uIcc_of_le hεa] at h
      exact free s ⟨h.1, by linarith [h.2]⟩ (by linarith [h.2] : s < s₀).ne
    have g₂ : ∀ s ∈ uIcc (s₀ + ε) b, Disjoint (hΦ.member s).image K.image := fun s h => by
      rw [uIcc_of_le hεb] at h
      exact free s ⟨by linarith [h.1], h.2⟩ (by linarith [h.1] : s₀ < s).ne'
    have hcard : (hits Φ K.curve (Icc a b)).ncard = 1 := by
      refine ncard_eq_one.2 ⟨_, eq_singleton_iff_unique_mem.2 ⟨hx, ?_⟩⟩
      rintro ⟨i, j, s, t, u⟩ hy
      obtain rfl : s = s₀ := hall _ hy
      obtain ⟨rfl, rfl⟩ := hone _ hy
      obtain ⟨rfl, m, hm⟩ :=
        K.isFramedLinkBand.injective _ _ _ _ (hy.2.2.2.symm.trans hhit)
      have hu' : u₀ = u := eq_of_mem_Ico_of_sub_eq_int hy.2.2.1 hu hm
      subst hu'
      rfl
    rw [← hN, hcard, Function.iterate_one,
      hf.eq_of_family_left hΦ K g₁ ha (g₁ _ right_mem_uIcc),
      hf.eq_of_single_hit hE hΦ K hε hhit
        (hreg i₀ j₀ (s₀, t₀, u₀) hs (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hu)) honly
        (g₁ _ right_mem_uIcc) (g₂ _ left_mem_uIcc),
      hf.eq_of_family_left hΦ K g₂ (g₂ _ left_mem_uIcc) hb]
  -- several hits at one time
  push Not at hone
  obtain ⟨y, hy, hy'⟩ := hone
  obtain ⟨Ψ, hΨ, hends, hregΨ, c, hc, himage⟩ :=
    exists_delayed hΦ K.contMDiff_curve hs₀ hreg hall (i₀ := i₀) ht
  have ea : (hΦ.member a).support = (hΨ.member a).support := by
    simp [FramedLink.support, IsSmoothFamily.member, hends]
  have eb : (hΦ.member b).support = (hΨ.member b).support := by
    simp [FramedLink.support, IsSmoothFamily.member, hends]
  have ha' : Disjoint (hΨ.member a).image K.image := by rw [FramedLink.image, ← ea]; exact ha
  have hb' : Disjoint (hΨ.member b).image K.image := by rw [FramedLink.image, ← eb]; exact hb
  have hcard : (hits Ψ K.curve (Icc a b)).ncard = (hits Φ K.curve (Icc a b)).ncard := by
    rw [himage]
    refine InjOn.ncard_image ?_
    rintro ⟨i, j, s, t, u⟩ hy₁ ⟨i', j', s', t', u'⟩ hy₂ e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, e.2.1, (hall _ hy₁).trans (hall _ hy₂).symm, e.2.2.2⟩
  rw [hf.support ha ha' ea, hf.support hb hb' eb, ← hN, ← hcard]
  refine split hΨ ha' hb' hregΨ ?_ _ (himage ▸ mem_image_of_mem _ hy)
    _ (himage ▸ mem_image_of_mem _ hx) ?_
  · rw [hcard, hN]
  · simp only [and_self, if_true]
    rw [if_neg fun h => hy' h.1 h.2]
    linarith

/-- A family of links that meets a fixed link only regularly does not change a pair invariant
with trivial involution. -/
theorem IsPairInvariant.eq_of_regular (hf : IsPairInvariant o f) (hE : finrank ℝ E = 3)
    (K : FramedLink I M)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ) {a b : ℝ} (hab : a ≤ b)
    (hreg : IsRegularOn Φ K.curve (Icc a b)) (ha : Disjoint (hΦ.member a).image K.image)
    (hb : Disjoint (hΦ.member b).image K.image) :
    f (hΦ.member a) K ha = f (hΦ.member b) K hb :=
  (hf.eq_iterate_of_regular hE K hΦ hab hreg ha hb).trans (by rw [Function.iterate_id]; rfl)

/-- A pair invariant only depends on the isotopy class of the first link. -/
theorem IsPairInvariant.eq_of_isIsotopic (hf : IsPairInvariant o f) (hE : finrank ℝ E = 3)
    {L L' : FramedLink I M} (h : L.IsIsotopic L') (K : FramedLink I M)
    (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K.image) :
    f L K hd = f L' K hd' := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := FramedLink.isIsotopic_iff_isotopyStep.1 h
  -- the family rests near its ends
  set σ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hΦ : IsSmoothFamily fun i (p : ℝ × ℝ) => Φ i (σ p.1, p.2) :=
    IsSmoothFamily.comp_time ⟨hs, hb⟩ hσ
  have rest : ∀ i (s t : ℝ), (s ≤ 1 / 3 → (Φ i (σ s, t)).proj ∉ K.image) ∧
      (2 / 3 ≤ s → (Φ i (σ s, t)).proj ∉ K.image) := fun i s t => by
    refine ⟨fun hs' => ?_, fun hs' => ?_⟩
    · rw [show σ s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h0]
      exact Set.disjoint_left.1 hd (L.proj_band_mem_image i t)
    · rw [show σ s = 1 from Real.smoothTransition.one_of_one_le (by linarith), h1]
      exact Set.disjoint_left.1 hd' (L'.proj_band_mem_image _ _)
  have hK : IsClosed K.image := (FramedLink.isCompact_image K).isClosed
  obtain ⟨Ψ, hΨ, hout, hin, hreg⟩ := exists_regular_family hE K.contMDiff_curve hΦ
    (η := 1 / 6) (by norm_num)
    (O := (Ioo (1 / 6) (5 / 6) ×ˢ univ) ×ˢ univ ∪ univ ×ˢ K.imageᶜ)
    (((isOpen_Ioo.prod isOpen_univ).prod isOpen_univ).union (isOpen_univ.prod hK.isOpen_compl))
    fun i p _ => by
      by_cases hp : p.1 ∈ Ioo (1 / 6 : ℝ) (5 / 6)
      · exact .inl ⟨⟨hp, trivial⟩, trivial⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hp
      rcases hp with hp | hp
      exacts [.inr ⟨trivial, (rest i p.1 p.2).1 (by linarith)⟩,
        .inr ⟨trivial, (rest i p.1 p.2).2 (by linarith)⟩]
  have free : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Ioo (1 / 6 : ℝ) (5 / 6) →
      Disjoint (hΨ.member s).image K.image := by
    refine fun s hs' hne => Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, ht, rfl⟩ := hΨ.mem_image_member.1 hx
    rcases hin i (s, t) ⟨hs', Ico_subset_Icc_self ht⟩ with h | h
    exacts [hne h.1.1, h.2 hx']
  have f₁ : ∀ s ∈ uIcc (0 : ℝ) (1 / 6), Disjoint (hΨ.member s).image K.image := fun s h => by
    rw [uIcc_of_le (by norm_num)] at h
    exact free s ⟨h.1, by linarith [h.2]⟩ fun h' => h'.1.not_ge h.2
  have f₂ : ∀ s ∈ uIcc (5 / 6 : ℝ) 1, Disjoint (hΨ.member s).image K.image := fun s h => by
    rw [uIcc_of_le (by norm_num)] at h
    exact free s ⟨by linarith [h.1], h.2⟩ fun h' => h'.2.not_ge h.1
  have e₀ : L.support = (hΨ.member 0).support := by
    have : ∀ i t, Ψ i (0, t) = L.band i t := fun i t => by
      rw [hout i (0, t) (by simp)]
      simp only [show σ 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num), h0]
    simp [FramedLink.support, IsSmoothFamily.member, this]
  have e₁ : L'.support = (hΨ.member 1).support := by
    have hrange : ∀ i, range (fun t => Ψ i (1, t)) = range (L'.band (e i)) := fun i => by
      have : (fun t => Ψ i (1, t)) = fun t => L'.band (e i) (if r i then -t else t) :=
          funext fun t => by
        rw [hout i (1, t) (by simp)]
        simp only [show σ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num), h1]
      rw [this]
      refine Surjective.range_comp (f := fun t : ℝ => if r i then -t else t) (fun y => ?_) _
      exact ⟨if r i then -y else y, by cases r i <;> simp⟩
    simp only [FramedLink.support, IsSmoothFamily.member, hrange]
    exact (e.surjective.iUnion_comp fun i => range (L'.band i)).symm
  rw [hf.support hd (f₁ _ left_mem_uIcc) e₀, hf.support hd' (f₂ _ right_mem_uIcc) e₁,
    hf.eq_of_family_left hΨ K f₁ _ (f₁ _ right_mem_uIcc),
    hf.eq_of_regular hE K hΨ (by norm_num : (1 / 6 : ℝ) ≤ 5 / 6)
      (fun i j q hq => hreg i j q (by norm_num; exact hq)) _ (f₂ _ left_mem_uIcc),
    hf.eq_of_family_left hΨ K f₂ _ (f₂ _ right_mem_uIcc)]

end Invariant

/-- At a parameter equal to its inverse the skein class of a union only depends on the isotopy
classes of the two links. -/
theorem mk_union_eq_of_isIsotopic (hA : (A : R) = ↑A⁻¹) (hE : finrank ℝ E = 3)
    {L L' : FramedLink I M} (h : L.IsIsotopic L') (K : FramedLink I M)
    (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K.image) :
    SkeinModule.mk o R A (L.union K hd) = SkeinModule.mk o R A (L'.union K hd') :=
  (isPairInvariant_mk_union hA).eq_of_isIsotopic hE h K hd hd'

end Canon.Skein
