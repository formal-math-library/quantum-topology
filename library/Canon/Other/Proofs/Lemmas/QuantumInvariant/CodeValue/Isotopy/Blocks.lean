import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LayoutCancel

/-!
# Blocks of crossings

A block is a set of crossings of one upper and one lower circle which follow each other without
interruption on both, in the same or in opposite orders, with alternating signs. In a planar code it
cancels down
to at most one crossing, so the value of a layout made of blocks depends only on the signed count of
each block and on the order of the blocks on the circles.

## Main results

* `Layout.IsBlockLayout.value_eq_of_weight`: two such layouts with equal counts have one value.
-/

noncomputable section

open Finset Function

namespace Canon.CodeValue

universe u

/-- Where the blocks lie: their circles and their order on each circle. -/
structure BlockData (g g' : ℕ) (K : Type*) where
  /-- The upper circle of a block. -/
  upperCircle : K → Fin g
  /-- The lower circle of a block. -/
  lowerCircle : K → Fin g'
  /-- The order of the blocks on the upper circles. -/
  upperRank : K → ℝ
  /-- The order of the blocks on the lower circles. -/
  lowerRank : K → ℝ

namespace Layout

variable {n n' g g' : ℕ} {K : Type*} [DecidableEq K]

/-- The crossings of the layout lie in blocks as described by `B`. -/
structure IsBlockLayout (L : Layout g g' n) (B : BlockData g g' K) (blk : Fin n → K) : Prop where
  /-- Positions on a circle are distinct. -/
  isSimple : L.IsSimple
  /-- A block lies on one upper circle. -/
  upperCircle_eq : ∀ p, L.upperCircle p = B.upperCircle (blk p)
  /-- A block lies on one lower circle. -/
  lowerCircle_eq : ∀ p, L.lowerCircle p = B.lowerCircle (blk p)
  /-- Different blocks are in the given order on the upper circles. -/
  upper_lt_iff : ∀ p q, L.upperCircle p = L.upperCircle q → blk p ≠ blk q →
    (L.upperTime p < L.upperTime q ↔ B.upperRank (blk p) < B.upperRank (blk q))
  /-- Different blocks are in the given order on the lower circles. -/
  lower_lt_iff : ∀ p q, L.lowerCircle p = L.lowerCircle q → blk p ≠ blk q →
    (L.lowerTime p < L.lowerTime q ↔ B.lowerRank (blk p) < B.lowerRank (blk q))
  /-- In a block the two orders agree or are opposite. -/
  monotone_or_antitone : ∀ i,
    (∀ p q, blk p = i → blk q = i → L.upperTime p < L.upperTime q →
      L.lowerTime p < L.lowerTime q) ∨
    ∀ p q, blk p = i → blk q = i → L.upperTime p < L.upperTime q →
      L.lowerTime q < L.lowerTime p
  /-- Neighbours in a block have opposite signs. -/
  alternate : ∀ p q, blk p = blk q → L.upperTime p < L.upperTime q →
    (∀ r, blk r = blk p → L.upperTime r ∉ Set.Ioo (L.upperTime p) (L.upperTime q)) →
      L.isPositive p ≠ L.isPositive q

/-- The sum of the signs in a block. -/
def weight (L : Layout g g' n) (blk : Fin n → K) (i : K) : ℤ :=
  ∑ p ∈ univ.filter (fun p => blk p = i), if L.isPositive p then 1 else -1

variable {k : Type u} [Field k] {E : CodeValue k}
variable {L : Layout g g' n} {B : BlockData g g' K} {blk : Fin n → K}

omit [DecidableEq K] in
theorem IsBlockLayout.upperCircle_blk (h : L.IsBlockLayout B blk) {p q : Fin n}
    (hpq : blk p = blk q) : L.upperCircle p = L.upperCircle q := by
  rw [h.upperCircle_eq, h.upperCircle_eq, hpq]

omit [DecidableEq K] in
theorem IsBlockLayout.lowerCircle_blk (h : L.IsBlockLayout B blk) {p q : Fin n}
    (hpq : blk p = blk q) : L.lowerCircle p = L.lowerCircle q := by
  rw [h.lowerCircle_eq, h.lowerCircle_eq, hpq]

/-- A block with two crossings loses two neighbours without changing value or counts. -/
theorem IsBlockLayout.exists_reduction (h : L.IsBlockLayout B blk) (hP : L.code.IsPlanarPair)
    (hni : ¬ Injective blk) :
    ∃ (m : ℕ) (e : Fin m → Fin n), m < n ∧ (L.comap e).IsBlockLayout B (blk ∘ e) ∧
      (∀ i, (L.comap e).weight (blk ∘ e) i = L.weight blk i) ∧
      (L.comap e).value E = L.value E ∧ (L.comap e).code.IsPlanarPair := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, blk a = blk b ∧ a ≠ b := by
    simpa [Injective] using hni
  have hlt : L.upperTime a ≠ L.upperTime b := fun ht =>
    hne (h.isSimple.1 a b (h.upperCircle_blk hab) ht)
  obtain ⟨p, q₀, hpq₀, hlt₀⟩ : ∃ p q, blk p = blk q ∧ L.upperTime p < L.upperTime q := by
    rcases hlt.lt_or_gt with h' | h'
    · exact ⟨a, b, hab, h'⟩
    · exact ⟨b, a, hab.symm, h'⟩
  obtain ⟨q, hq, hqmin⟩ := (univ.filter fun r => blk r = blk p ∧ L.upperTime p < L.upperTime r
    ).exists_min_image L.upperTime ⟨q₀, by simp [hpq₀.symm, hlt₀]⟩
  obtain ⟨hqp, hpq⟩ : blk q = blk p ∧ L.upperTime p < L.upperTime q := by simpa using hq
  have hnone : ∀ r, blk r = blk p → L.upperTime r ∉ Set.Ioo (L.upperTime p) (L.upperTime q) :=
    fun r hr hr' => absurd hr'.2 (not_lt.2 (hqmin r (by simp [hr, hr'.1])))
  have hs := h.alternate p q hqp.symm hpq hnone
  have hpq' : p ≠ q := fun he => hpq.ne (congrArg _ he)
  -- the two neighbours are neighbours on both circles
  have hu : ∀ r, L.upperCircle r = L.upperCircle p →
      L.upperTime r ∉ Set.uIoo (L.upperTime p) (L.upperTime q) := fun r hr hr' => by
    rw [Set.uIoo_of_lt hpq] at hr'
    by_cases hb : blk r = blk p
    · exact hnone r hb hr'
    · have h₁ := (h.upper_lt_iff p r hr.symm (Ne.symm hb)).1 hr'.1
      have h₂ := (h.upper_lt_iff r q (hr.trans (h.upperCircle_blk hqp.symm))
        (hqp ▸ hb)).1 hr'.2
      rw [hqp] at h₂
      exact lt_asymm h₁ h₂
  have hl : ∀ r, L.lowerCircle r = L.lowerCircle p →
      L.lowerTime r ∉ Set.uIoo (L.lowerTime p) (L.lowerTime q) := fun r hr hr' => by
    by_cases hb : blk r = blk p
    · have hrp : L.upperTime r ≠ L.upperTime p := fun ht => by
        obtain rfl := h.isSimple.1 r p (h.upperCircle_blk hb) ht
        rw [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff] at hr'
        rcases hr'.1 with h₁ | h₁ <;> rcases hr'.2 with h₂ | h₂ <;> linarith
      have hrq : L.upperTime r ≠ L.upperTime q := fun ht => by
        obtain rfl := h.isSimple.1 r q (h.upperCircle_blk (hb.trans hqp.symm)) ht
        rw [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff] at hr'
        rcases hr'.1 with h₁ | h₁ <;> rcases hr'.2 with h₂ | h₂ <;> linarith
      have hcase : L.upperTime r < L.upperTime p ∨ L.upperTime q < L.upperTime r := by
        rcases hrp.lt_or_gt with h' | h'
        · exact Or.inl h'
        · exact Or.inr ((hrq.lt_or_gt).resolve_left fun h'' => hnone r hb ⟨h', h''⟩)
      rcases h.monotone_or_antitone (blk p) with hm | hm <;> rcases hcase with h' | h'
      all_goals
        first
        | (have h₁ := hm r p hb rfl h'; have h₂ := hm p q rfl hqp hpq
           rw [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff] at hr'
           rcases hr'.1 with h₃ | h₃ <;> rcases hr'.2 with h₄ | h₄ <;> linarith)
        | (have h₁ := hm q r hqp hb h'; have h₂ := hm p q rfl hqp hpq
           rw [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff] at hr'
           rcases hr'.1 with h₃ | h₃ <;> rcases hr'.2 with h₄ | h₄ <;> linarith)
    · have hpr := h.lower_lt_iff p r hr.symm (Ne.symm hb)
      have hrp := h.lower_lt_iff r p hr hb
      have hqr := h.lower_lt_iff q r ((h.lowerCircle_blk hqp).trans hr.symm) (by rwa [hqp, ne_comm])
      have hrq := h.lower_lt_iff r q (hr.trans (h.lowerCircle_blk hqp.symm)) (by rwa [hqp])
      rw [hqp] at hqr hrq
      rw [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff] at hr'
      rcases hr'.1 with h₁ | h₁ <;> rcases hr'.2 with h₂ | h₂
      · exact lt_asymm h₁ h₂
      · exact lt_asymm (hpr.1 h₁) (hrq.1 h₂)
      · exact lt_asymm (hqr.1 h₁) (hrp.1 h₂)
      · exact lt_asymm h₁ h₂
  let S : Finset (Fin n) := {p, q}ᶜ
  let e : Fin S.card → Fin n := fun i => S.orderEmbOfFin rfl i
  have he : Injective e := (S.orderEmbOfFin rfl).injective
  have hmem : ∀ r, (∃ i, e i = r) ↔ r ≠ p ∧ r ≠ q := fun r => by
    rw [← Set.mem_range, show e = ⇑(S.orderEmbOfFin rfl) from rfl, Finset.range_orderEmbOfFin]
    simp [S, and_comm]
  have hrange : Set.range e = {p, q}ᶜ := Set.ext fun r => by
    simp [Set.mem_range, hmem, not_or]
  refine ⟨_, e, ?_, ⟨h.isSimple.comap he, fun i => h.upperCircle_eq _, fun i => h.lowerCircle_eq _,
    fun i j => h.upper_lt_iff _ _, fun i j => h.lower_lt_iff _ _, fun c => ?_, ?_⟩, fun c => ?_,
    value_cancel h.isSimple hP hpq' (h.upperCircle_blk hqp.symm) hu (h.lowerCircle_blk hqp.symm) hl
      hs he hrange⟩
  · have := Finset.card_lt_univ_of_notMem (s := S) (x := p) (by simp [S])
    simpa using this
  · exact (h.monotone_or_antitone c).imp (fun hm i j => hm _ _) (fun hm i j => hm _ _)
  · -- signs still alternate
    intro i j hij hlt hbetween
    change blk (e i) = blk (e j) at hij
    change L.upperTime (e i) < L.upperTime (e j) at hlt
    change L.isPositive (e i) ≠ L.isPositive (e j)
    obtain ⟨hip, hiq⟩ := (hmem (e i)).1 ⟨i, rfl⟩
    obtain ⟨hjp, hjq⟩ := (hmem (e j)).1 ⟨j, rfl⟩
    by_cases hmid : blk p = blk (e i) ∧ L.upperTime p ∈ Set.Ioo (L.upperTime (e i))
        (L.upperTime (e j))
    · obtain ⟨hb, hpi, hpj⟩ := hmid
      have hqj : L.upperTime q ≤ L.upperTime (e j) := not_lt.1 fun h' =>
        hnone (e j) (hij.symm.trans hb.symm) ⟨hpj, h'⟩
      have hqj' : L.upperTime q < L.upperTime (e j) := hqj.lt_of_ne fun h' =>
        hjq (h.isSimple.1 _ _ (h.upperCircle_blk ((hij.symm.trans hb.symm).trans hqp.symm))
          h'.symm)
      have h₁ := h.alternate (e i) p hb.symm hpi fun r hr hr' => by
        obtain ⟨l, rfl⟩ := (hmem r).2 ⟨fun h' => by simp [h'] at hr', fun h' => by
          subst h'; linarith [hr'.2]⟩
        exact hbetween l hr ⟨hr'.1, hr'.2.trans hpj⟩
      have h₂ := h.alternate q (e j) (hqp.trans (hb.trans hij)) hqj' fun r hr hr' => by
        obtain ⟨l, rfl⟩ := (hmem r).2 ⟨fun h' => by subst h'; linarith [hr'.1], fun h' => by
          simp [h'] at hr'⟩
        exact hbetween l (hr.trans (hqp.trans hb)) ⟨(hpi.trans hpq).trans hr'.1, hr'.2⟩
      revert h₁ h₂ hs
      cases L.isPositive (e i) <;> cases L.isPositive p <;> cases L.isPositive q <;>
        cases L.isPositive (e j) <;> simp
    · refine h.alternate _ _ hij hlt fun r hr hr' => ?_
      by_cases hr₀ : r ≠ p ∧ r ≠ q
      · obtain ⟨l, rfl⟩ := (hmem r).2 hr₀
        exact hbetween l hr hr'
      rw [not_and_or, not_not, not_not] at hr₀
      rcases hr₀ with rfl | rfl
      · exact hmid ⟨hr, hr'⟩
      · have hpi : L.upperTime (e i) ≤ L.upperTime p := not_lt.1 fun h' =>
          hnone (e i) (hr.symm.trans hqp) ⟨h', hr'.1⟩
        have hpi' : L.upperTime (e i) < L.upperTime p := hpi.lt_of_ne fun h' =>
          hip (h.isSimple.1 _ _ (h.upperCircle_blk (hr.symm.trans hqp)) h')
        exact hmid ⟨hqp.symm.trans hr, hpi', hpq.trans hr'.2⟩
  · -- the two signs cancel
    rw [weight, weight, ← sum_filter_add_sum_filter_not (univ.filter fun r => blk r = c)
      (fun r => r ≠ p ∧ r ≠ q)]
    have h0 : ∑ r ∈ (univ.filter fun r => blk r = c).filter (fun r => ¬(r ≠ p ∧ r ≠ q)),
        (if L.isPositive r then (1 : ℤ) else -1) = 0 := by
      by_cases hc : blk p = c
      · rw [show (univ.filter fun r => blk r = c).filter (fun r => ¬(r ≠ p ∧ r ≠ q)) = {p, q} by
          ext r; constructor
          · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            tauto
          · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            rintro (rfl | rfl) <;> simp [hc, hqp], sum_pair hpq']
        revert hs
        cases L.isPositive p <;> cases L.isPositive q <;> simp
      · rw [show (univ.filter fun r => blk r = c).filter (fun r => ¬(r ≠ p ∧ r ≠ q)) = ∅ by
          ext r
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not]
          intro hr h'
          by_cases hrp : r = p
          · exact hc (hrp ▸ hr)
          · exact hc (hqp.symm.trans (h' hrp ▸ hr)), sum_empty]
    rw [h0, add_zero]
    refine sum_bij (fun i _ => e i) (fun i hi => ?_) (fun i _ j _ hij => he hij) (fun r hr => ?_)
      (fun i _ => rfl)
    · simp only [mem_filter, mem_univ, true_and, comp_apply] at hi ⊢
      exact ⟨hi, (hmem (e i)).1 ⟨i, rfl⟩⟩
    · simp only [mem_filter, mem_univ, true_and] at hr
      obtain ⟨l, rfl⟩ := (hmem r).2 hr.2
      exact ⟨l, by simpa using hr.1, rfl⟩

/-- With at most one crossing a block, the counts say which blocks are occupied and with which
sign. -/
theorem weight_eq_of_injective {blk : Fin n → K} (hi : Injective blk) (p : Fin n) :
    L.weight blk (blk p) = if L.isPositive p then 1 else -1 := by
  rw [weight, show (univ.filter fun r => blk r = blk p) = {p} by
    ext r; simp [hi.eq_iff], sum_singleton]

theorem weight_eq_zero {blk : Fin n → K} {i : K} (h : ∀ p, blk p ≠ i) : L.weight blk i = 0 := by
  rw [weight, show (univ.filter fun r => blk r = i) = ∅ by ext r; simp [h r], sum_empty]

/-- Two block layouts with the same counts have the same value. -/
theorem IsBlockLayout.value_eq_of_weight {n n' : ℕ} {L : Layout g g' n} {blk : Fin n → K}
    {L' : Layout g g' n'} {blk' : Fin n' → K} (h : L.IsBlockLayout B blk)
    (h' : L'.IsBlockLayout B blk') (hP : L.code.IsPlanarPair) (hP' : L'.code.IsPlanarPair)
    (hw : ∀ i, L.weight blk i = L'.weight blk' i) : L.value E = L'.value E := by
  by_cases hi : Injective blk
  · by_cases hi' : Injective blk'
    · have hex : ∀ p, ∃ p', blk' p' = blk p := fun p => by
        by_contra hne
        push Not at hne
        have := hw (blk p)
        rw [weight_eq_of_injective hi, weight_eq_zero hne] at this
        split at this <;> simp at this
      have hex' : ∀ p', ∃ p, blk p = blk' p' := fun p' => by
        by_contra hne
        push Not at hne
        have := hw (blk' p')
        rw [weight_eq_of_injective hi', weight_eq_zero hne] at this
        split at this <;> simp at this
      choose f hf using hex
      choose f' hf' using hex'
      let e : Fin n ≃ Fin n' :=
        ⟨f, f', fun p => hi (by rw [hf', hf]), fun p => hi' (by rw [hf, hf'])⟩
      rw [← value_comap_equiv h'.isSimple e]
      refine (value_congr h.isSimple (L' := L'.comap e) ?_ ?_ ?_ ?_ ?_).symm
      · exact funext fun p => by simp [comap, e, h'.upperCircle_eq, hf, h.upperCircle_eq]
      · exact funext fun p => by simp [comap, e, h'.lowerCircle_eq, hf, h.lowerCircle_eq]
      · refine funext fun p => ?_
        have := hw (blk p)
        rw [weight_eq_of_injective hi, ← hf p, weight_eq_of_injective hi'] at this
        show L'.isPositive (f p) = L.isPositive p
        revert this
        cases L.isPositive p <;> cases L'.isPositive (f p) <;> simp
      · intro p q hc hlt
        have hne : blk p ≠ blk q := fun hb => hlt.ne (congrArg _ (hi hb))
        change L'.upperTime (f p) < L'.upperTime (f q)
        rw [h'.upper_lt_iff _ _ (by rw [h'.upperCircle_eq, h'.upperCircle_eq, hf, hf,
          ← h.upperCircle_eq, ← h.upperCircle_eq, hc]) (by rwa [hf, hf]), hf, hf]
        exact (h.upper_lt_iff p q hc hne).1 hlt
      · intro p q hc hlt
        have hne : blk p ≠ blk q := fun hb => hlt.ne (congrArg _ (hi hb))
        change L'.lowerTime (f p) < L'.lowerTime (f q)
        rw [h'.lower_lt_iff _ _ (by rw [h'.lowerCircle_eq, h'.lowerCircle_eq, hf, hf,
          ← h.lowerCircle_eq, ← h.lowerCircle_eq, hc]) (by rwa [hf, hf]), hf, hf]
        exact (h.lower_lt_iff p q hc hne).1 hlt
    · obtain ⟨m, e, hm, hb, hwe, hv, hPe⟩ := h'.exists_reduction (E := E) hP' hi'
      rw [← hv]
      exact h.value_eq_of_weight hb hP hPe fun i => (hw i).trans (hwe i).symm
  · obtain ⟨m, e, hm, hb, hwe, hv, hPe⟩ := h.exists_reduction (E := E) hP hi
    rw [← hv]
    exact hb.value_eq_of_weight h' hPe hP' fun i => (hwe i).trans (hw i)
termination_by n + n'

end Layout

end Canon.CodeValue

end
