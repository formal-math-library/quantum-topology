import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Across

/-!
# Strands read off labels

If over an interval of heights the segments carry labels that tell the segments at one height
apart and pass on at passing vertices, and nothing else happens there, then the labels name one
segment for each segment at a chosen height at every free height, with its colour and direction.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.exists_strand_of_labels`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L : Layout S}

/-- With no vertex or coupon between two heights the same segments go on upwards from both. -/
theorem across_iff_of_no_event {c d : ℝ} (hc : -1 ≤ c) (hcd : c ≤ d) (hd : d < 1)
    (free : ∀ a, L.height a ∉ Icc c d) (k : Fin S.numSegments) :
    (L.pos (L.lowNode k) 1 ≤ c ∧ c < L.pos (L.highNode k) 1) ↔
      (L.pos (L.lowNode k) 1 ≤ d ∧ d < L.pos (L.highNode k) 1) := by
  have key : ∀ n, L.pos n 1 ≤ c ↔ L.pos n 1 ≤ d := by
    intro n
    refine ⟨fun h => h.trans hcd, fun h => ?_⟩
    obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
    · rw [← L.height_eq] at h ⊢
      exact not_lt.1 fun hlt => free a ⟨hlt.le, h⟩
    · rcases i with i | i
      · simpa [pos] using hc
      · simp [pos] at h
        linarith
  simp only [← not_le, key]

/-- Segments above two free heights correspond with their labels, colours and directions. -/
theorem IsAdmissible.exists_equiv_of_labels (hL : L.IsAdmissible) (hR : L.IsRegular) {Λ : Type*}
    {lo hi : ℝ} (hlo : -1 ≤ lo) (hhi : hi ≤ 1) (label : Fin S.numSegments → Λ)
    (pass : ∀ a, L.height a ∈ Ioo lo hi → ∃ x k₀ k₁,
      L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ ∧ label k₀ = label k₁) :
    ∀ {c d : ℝ}, c ∈ Ioo lo hi → d ∈ Ioo lo hi → (∀ a, L.height a ≠ c) → (∀ a, L.height a ≠ d) →
      ∃ ρ : L.Across c ≃ L.Across d, ∀ k,
        label (ρ k).1 = label k.1 ∧ L.segmentEnd (ρ k).1 = L.segmentEnd k.1 := by
  classical
  suffices H : ∀ (n : ℕ) {c d : ℝ}, c ∈ Ioo lo hi → d ∈ Ioo lo hi → c ≤ d →
      (∀ a, L.height a ≠ c) → (∀ a, L.height a ≠ d) →
      (Finset.univ.filter fun a => L.height a ∈ Icc c d).card ≤ n →
      ∃ ρ : L.Across c ≃ L.Across d, ∀ k,
        label (ρ k).1 = label k.1 ∧ L.segmentEnd (ρ k).1 = L.segmentEnd k.1 by
    intro c d hc hd fc fd
    rcases le_total c d with hcd | hcd
    · exact H _ hc hd hcd fc fd le_rfl
    · obtain ⟨ρ, hρ⟩ := H _ hd hc hcd fd fc le_rfl
      refine ⟨ρ.symm, fun k => ?_⟩
      have := hρ (ρ.symm k)
      rw [ρ.apply_symm_apply] at this
      exact ⟨this.1.symm, this.2.symm⟩
  intro n
  induction n with
  | zero =>
    intro c d hc hd hcd _ _ hn
    refine ⟨Equiv.subtypeEquivRight fun k => across_iff_of_no_event (hlo.trans hc.1.le) hcd
      (hd.2.trans_le hhi) (fun a ha => ?_) k, fun k => ⟨rfl, rfl⟩⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
    exact hn (Finset.mem_univ a) ha
  | succ n ih =>
    intro c d hc hd hcd fc fd hn
    set A := Finset.univ.filter fun a => L.height a ∈ Icc c d with hA
    rcases A.eq_empty_or_nonempty with e | hne
    · exact ih hc hd hcd fc fd (by rw [← hA, e]; simp)
    obtain ⟨a, haA, hmin⟩ := A.exists_min_image L.height hne
    have ha : L.height a ∈ Icc c d := by simpa [hA] using haA
    -- a height just above the lowest event
    set next := insert d ((A.erase a).image L.height) with hnext
    have hnne : next.Nonempty := Finset.insert_nonempty _ _
    have hgt : ∀ x ∈ next, L.height a < x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha.2.lt_of_ne (fd a)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        exact (hmin b (Finset.mem_of_mem_erase hb)).lt_of_ne
          (hR.ne (Finset.ne_of_mem_erase hb).symm)
    set m := (L.height a + next.min' hnne) / 2
    have hm₁ : L.height a < m := by
      have := hgt _ (next.min'_mem hnne)
      simp only [m]
      linarith
    have hmle : ∀ x ∈ next, m < x := fun x hx => by
      have := next.min'_le x hx
      have := hgt _ (next.min'_mem hnne)
      simp only [m]
      linarith
    have hmd : m < d := hmle d (Finset.mem_insert_self _ _)
    have only : ∀ b, L.height b ∈ Icc c m → b = a := fun b hb => by
      by_contra hba
      have hbA : b ∈ A := by simp [hA, hb.1, hb.2.trans hmd.le]
      exact (hmle _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨hba, hbA⟩)))).not_ge hb.2
    have hS : L.IsSlab a c m := ⟨hlo.trans hc.1.le, hmd.le.trans (hd.2.le.trans hhi),
      ha.1.lt_of_ne (fc a).symm, hm₁, only⟩
    have hm : m ∈ Ioo lo hi := ⟨hc.1.trans_le (ha.1.trans hm₁.le), hmd.trans hd.2⟩
    have fm : ∀ b, L.height b ≠ m := fun b e => by
      obtain rfl := only b ⟨e ▸ (ha.1.trans hm₁.le), e.le⟩
      exact hm₁.ne e
    have hq : m < 1 := hm.2.trans_le hhi
    obtain ⟨x, k₀, k₁, he, hl⟩ := pass a ⟨hc.1.trans_le ha.1, ha.2.trans_lt hd.2⟩
    have step : ∀ E, L.eventAt a = E → ∀ (σ : Fin E.event.src.length ≃ Fin E.event.tgt.length),
        (∀ j, label (E.above (σ j)) = label (E.below j) ∧
          L.segmentEnd (E.above (σ j)) = L.segmentEnd (E.below j)) →
        ∃ ρ : L.Across c ≃ L.Across m, ∀ k,
          label (ρ k).1 = label k.1 ∧ L.segmentEnd (ρ k).1 = L.segmentEnd k.1 := by
      rintro E rfl σ hσ
      refine ⟨(belowEquiv hL hS).symm.trans
        ((Equiv.sumCongr (Equiv.refl _) σ).trans (aboveEquiv hL hS hq)), fun k => ?_⟩
      obtain ⟨i, rfl⟩ := (belowEquiv hL hS).surjective k
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, coe_aboveEquiv, coe_belowEquiv]
      rcases i with k | j
      exacts [⟨rfl, rfl⟩, hσ j]
    have hends := And.intro (fun j => hL.segmentEnd_below a j) fun j => hL.segmentEnd_above a j
    rw [he] at hends
    obtain ⟨ρ₁, hρ₁⟩ := step _ he (Equiv.refl _) fun j =>
      ⟨hl.symm, (hends.2 j).trans (hends.1 j).symm⟩
    obtain ⟨ρ₂, hρ₂⟩ := ih hm hd hmd.le fm fd (by
      have sub : (Finset.univ.filter fun b => L.height b ∈ Icc m d) ⊆ A.erase a := fun b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine Finset.mem_erase.2 ⟨fun e => ?_, ?_⟩
        · rw [e] at hb
          exact hm₁.not_ge hb.1
        · simp [hA, (ha.1.trans hm₁.le).trans hb.1, hb.2]
      refine (Finset.card_le_card sub).trans ?_
      rw [Finset.card_erase_of_mem haA]
      omega)
    exact ⟨ρ₁.trans ρ₂, fun k =>
      ⟨(hρ₂ _).1.trans (hρ₁ k).1, (hρ₂ _).2.trans (hρ₁ k).2⟩⟩

/-- Labels that tell segments apart and pass on name the strands over an interval. -/
theorem IsAdmissible.exists_strand_of_labels (hL : L.IsAdmissible) (hR : L.IsRegular)
    {Λ : Type*} {lo hi : ℝ} (hlo : -1 ≤ lo) (hhi : hi ≤ 1) (label : Fin S.numSegments → Λ)
    (pass : ∀ a, L.height a ∈ Ioo lo hi → ∃ x k₀ k₁,
      L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ ∧ label k₀ = label k₁)
    (unique : ∀ h ∈ Ioo lo hi, ∀ k k' : L.Crossing h, label k.1 = label k'.1 → k = k')
    {h₀ : ℝ} (hh₀ : h₀ ∈ Ioo lo hi) (hfree : ∀ a, L.height a ≠ h₀)
    {ι : Type w} (base : ι ≃ L.Across h₀) :
    ∃ strand : Fin S.numSegments → Option ι, (∀ i, strand (base i).1 = some i) ∧
      (∀ k i, strand k = some i → label k = label (base i).1) ∧
      ∀ h ∈ Ioo lo hi, (∀ a, L.height a ≠ h) →
        (∀ k : L.Across h, (strand k.1).isSome) ∧ (∀ i, ∃! k : L.Across h, strand k.1 = some i) ∧
          ∀ (k : L.Across h) i, strand k.1 = some i →
            L.acrossEnd h₀ (base i) = L.segmentEnd k.1 := by
  classical
  -- at a free height the labels tell the segments apart
  have inj : ∀ h ∈ Ioo lo hi, (∀ a, L.height a ≠ h) → ∀ k k' : L.Across h,
      label k.1 = label k'.1 → k = k' := by
    intro h hh hf
    have cross : ∀ k : L.Across h,
        (L.pos (S.node k.1 false) 1 - h) * (L.pos (S.node k.1 true) 1 - h) < 0 := fun k => by
      rw [L.crossing_iff (dir_ne_zero_across k)]
      refine ⟨k.2.1.lt_of_ne fun e => ?_, k.2.2⟩
      obtain ⟨a, ha⟩ | ⟨i, hi'⟩ := S.exists_eventNode_or_end (L.lowNode k.1)
      · exact hf a (by rw [L.height_eq, ha, e])
      · rcases i with i | i <;> simp [hi', pos] at e <;> linarith [hh.1, hh.2]
    exact fun k k' e => Subtype.ext (congrArg (fun x : L.Crossing h => x.1)
      (unique h hh ⟨k.1, cross k⟩ ⟨k'.1, cross k'⟩ e))
  let strand : Fin S.numSegments → Option ι := fun k =>
    if hk : ∃ i, label k = label (base i).1 then some hk.choose else none
  have some_iff : ∀ k i, strand k = some i ↔ label k = label (base i).1 := by
    intro k i
    constructor
    · intro e
      by_cases hk : ∃ i, label k = label (base i).1
      · simp only [strand, dif_pos hk, Option.some.injEq] at e
        exact e ▸ hk.choose_spec
      · simp only [strand, dif_neg hk, reduceCtorEq] at e
    · intro e
      have hk : ∃ i, label k = label (base i).1 := ⟨i, e⟩
      simp only [strand, dif_pos hk, Option.some.injEq]
      exact base.injective (inj h₀ hh₀ hfree _ _ (hk.choose_spec.symm.trans e))
  refine ⟨strand, fun i => (some_iff _ i).2 rfl, fun k i => (some_iff k i).1, fun h hh hf => ?_⟩
  obtain ⟨ρ, hρ⟩ := hL.exists_equiv_of_labels hR hlo hhi label pass hh₀ hh hfree hf
  have named : ∀ i, strand (ρ (base i)).1 = some i := fun i => (some_iff _ i).2 (hρ _).1
  have same : ∀ (k : L.Across h) i, strand k.1 = some i → k = ρ (base i) := fun k i e =>
    inj h hh hf _ _ (((some_iff _ i).1 e).trans (hρ (base i)).1.symm)
  refine ⟨fun k => ?_, fun i => ⟨_, named i, fun k e => same k i e⟩, fun k i e => ?_⟩
  · obtain ⟨i, rfl⟩ := (base.trans ρ).surjective k
    rw [show (base.trans ρ) i = ρ (base i) from rfl, named i]
    rfl
  · rw [same k i e]
    exact (hρ (base i)).2.symm

end Layout

end Canon.Skein.RibbonLevel

end
