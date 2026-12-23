import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChartStable

/-!
# Slices of a chart between shifted heights

A slice of a chart is still one when its lower height moves a little up and, where the strands go
on, its upper height moves a little up too; a cup, a cap or a coupon is one also in every smaller
slab round its event.

## Main statements

* `Canon.Skein.RibbonLevel.Chart.IsSlice.eventually_shift`
* `Canon.Skein.RibbonLevel.Chart.IsSlice.crossing_or_event`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel.Chart

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {C : Chart κ} {n : ℕ} {point : Fin n → Point} {label : Fin n → CouponLabel κ Coupon}

/-- Two strands from left to right. -/
theorem isOrdered_pair {y : ℝ} {i j : Fin C.size} :
    C.IsOrdered y [i, j] ↔ C.place i y 0 < C.place j y 0 :=
  List.pairwise_pair

/-- What holds just to the right of a time holds on short intervals from it. -/
theorem eventually_forall_Icc {P : ℝ → Prop} {c : ℝ} (h : ∀ᶠ t in 𝓝[≥] c, P t) :
    ∀ᶠ q in 𝓝[≥] c, ∀ t ∈ Icc c q, P t := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h
  filter_upwards [Icc_mem_nhdsGE hb] with q hq t ht
  exact hsub ⟨ht.1, ht.2.trans hq.2⟩

/-- A strict order of strands that go on lasts a little. -/
theorem eventually_isOrdered_right (hG : C.IsGraphs) {c : ℝ} {l : List (Fin C.size)}
    (ho : C.IsOrdered c l) (hl : ∀ i ∈ l, C.lo i ≤ c ∧ c < C.hi i) :
    ∀ᶠ q in 𝓝[≥] c, ∀ t ∈ Icc c q, C.IsOrdered t l := by
  have hc : ∀ i ∈ l, ContinuousWithinAt (fun t => C.place i t 0) (Ici c) c := fun i hi => by
    have h := (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp_continuousOn
      ((hG i).2.1.mono (Icc_subset_Icc_left (hl i hi).1)) c ⟨le_rfl, (hl i hi).2.le⟩
    exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (hl i hi).2)
  have key : ∀ i j, [i, j].Sublist l → ∀ᶠ t in 𝓝[≥] c, C.place i t 0 < C.place j t 0 :=
    fun i j hij => (hc i (hij.subset (by simp))).eventually_lt
      (hc j (hij.subset (by simp))) (List.pairwise_iff_forall_sublist.1 ho hij)
  filter_upwards [eventually_forall_Icc (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_imp_distrib_left.2 (key i j))] with q hq t ht
  exact List.pairwise_iff_forall_sublist.2 fun {i j} hij => hq t ht i j hij

/-- An order from left to right holds also a little above an interval where it holds. -/
theorem eventually_isOrdered_extend (hG : C.IsGraphs) {a c : ℝ} {l : List (Fin C.size)}
    (hac : a ≤ c) (ho : ∀ t ∈ Icc a c, C.IsOrdered t l)
    (hl : ∀ i ∈ l, C.lo i ≤ c ∧ c < C.hi i) :
    ∀ᶠ q in 𝓝[≥] c, ∀ t ∈ Icc a q, C.IsOrdered t l := by
  filter_upwards [eventually_isOrdered_right hG (ho c (right_mem_Icc.2 hac)) hl] with q hq t ht
  rcases le_total t c with h | h
  exacts [ho t ⟨ht.1, h⟩, hq t ⟨h, ht.2⟩]

/-- Just above a height no strand begins and no coupon lies that did not there. -/
theorem eventually_sparse (c : ℝ) :
    ∀ᶠ q in 𝓝[≥] c, c ≤ q ∧ (∀ i, C.lo i ≤ q → C.lo i ≤ c) ∧
      (∀ i, c < C.hi i → q ≤ C.hi i) ∧ ∀ k, point k 1 ≤ q → point k 1 ≤ c := by
  have key : ∀ r : ℝ, ∀ᶠ q in 𝓝[≥] c, r ≤ q → r ≤ c := fun r => by
    rcases le_or_gt r c with h | h
    · exact .of_forall fun _ _ => h
    · filter_upwards [Ico_mem_nhdsGE h] with q hq h' using absurd hq.2 h'.not_gt
  have key' : ∀ r : ℝ, ∀ᶠ q in 𝓝[≥] c, c < r → q ≤ r := fun r =>
    eventually_imp_distrib_left.2 fun h => by
      filter_upwards [Icc_mem_nhdsGE h] with q hq using hq.2
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => key (C.lo i),
    eventually_all.2 fun i => key' (C.hi i), eventually_all.2 fun k => key (point k 1)]
    with q h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- A slice stays one when the heights move a little up, the upper one into strands that go on. -/
theorem IsSlice.eventually_shift (hG : C.IsGraphs) {x : Slice κ Coupon} {a c : ℝ} (hac : a < c)
    (h : C.IsSlice point label x a c) (hon : ∀ i, C.lo i ≤ c → c ≤ C.hi i → c < C.hi i) :
    ∀ᶠ p in 𝓝[≥] a, ∀ᶠ q in 𝓝[≥] c, C.IsSlice point label x p q := by
  obtain ⟨A, B, hA, hB, hsp, hord, hg⟩ := h
  have hon' : ∀ i ∈ A ++ B, C.lo i ≤ c ∧ c < C.hi i := fun i hi =>
    ⟨(hsp i hi).1.trans hac.le, hon i ((hsp i hi).1.trans hac.le) (hsp i hi).2⟩
  have hspan : ∀ p q, a ≤ p → (∀ i, c < C.hi i → q ≤ C.hi i) → C.IsSpanning p q (A ++ B) :=
    fun p q hp hq i hi => ⟨(hsp i hi).1.trans hp, hq i (hon' i hi).2⟩
  have hlist : ∀ {l p q}, C.IsListed a c l → a ≤ p → (∀ i, C.lo i ≤ q → C.lo i ≤ c) →
      C.IsListed p q l := fun hl hp hq => ⟨hl.1, fun i h₁ h₂ => hl.2 i (hq i h₁) (hp.trans h₂)⟩
  have hno : ∀ {p q}, NoCoupon point a c → a ≤ p → (∀ k, point k 1 ≤ q → point k 1 ≤ c) →
      NoCoupon point p q := fun hn hp hq k hk => hn k ⟨hp.trans hk.1, hq k hk.2⟩
  have hext := eventually_isOrdered_extend hG hac.le hord hon'
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing u v o =>
    obtain ⟨i, j, hu, hv, hij, hl, hnc, ho, hp, hq, hz⟩ := hg
    have honij : ∀ k ∈ [i, j], C.lo k ≤ c ∧ c < C.hi k := fun k hk =>
      ⟨(hij k hk).1.trans hac.le, hon k ((hij k hk).1.trans hac.le) (hij k hk).2⟩
    have hcons : ∀ k ∈ [i, j], ∀ y ∈ A ++ k :: B, C.lo y ≤ c ∧ c < C.hi y := fun k hk y hy => by
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | hy
      exacts [hon' y (List.mem_append_left _ hy), honij _ hk, hon' y (List.mem_append_right _ hy)]
    have hstart : ∀ᶠ p in 𝓝[≥] a, C.place i p 0 < C.place j p 0 := by
      filter_upwards [eventually_isOrdered_right hG (l := [i, j])
        (List.pairwise_pair.2 hp) (fun k hk => ⟨(hij k hk).1,
          hac.trans_le (hij k hk).2⟩), self_mem_nhdsWithin] with p hp' hap
      exact isOrdered_pair.1 (hp' p ⟨hap, le_rfl⟩)
    filter_upwards [hstart, Ico_mem_nhdsGE hac] with p hp' hap
    filter_upwards [hext, eventually_sparse (C := C) (point := point) c,
      eventually_isOrdered_extend hG hac.le (fun t ht => (ho t ht).1) (hcons i (by simp)),
      eventually_isOrdered_extend hG hac.le (fun t ht => (ho t ht).2) (hcons j (by simp)),
      eventually_isOrdered_right hG (List.pairwise_pair.2 hq)
        (fun k hk => honij k (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
                                 exact hk.symm))]
      with q hq₁ ⟨hcq, hlo, hhi, hpt⟩ hi hj hji
    refine ⟨A, B, hA, hB, hspan p q hap.1 hhi, fun t ht => hq₁ t ⟨hap.1.trans ht.1, ht.2⟩,
      i, j, hu, hv, fun k hk => ⟨(hij k hk).1.trans hap.1, hhi k (honij k hk).2⟩,
      hlist hl hap.1 hlo, hno hnc hap.1 hpt,
      fun t ht => ⟨hi t ⟨hap.1.trans ht.1, ht.2⟩, hj t ⟨hap.1.trans ht.1, ht.2⟩⟩, hp',
      isOrdered_pair.1 (hji q ⟨hcq, le_rfl⟩), fun t ht he => ?_⟩
    rcases le_or_gt t c with h' | h'
    · exact hz t ⟨hap.1.trans ht.1, h'⟩ he
    · exact absurd he (isOrdered_pair.1 (hji t ⟨h'.le, ht.2⟩)).ne'
  | cup u =>
    obtain ⟨i, j, m, hm, hu, hv, hi, hj, hi', hj', hl, hnc, he, ho, hlt⟩ := hg
    have honij : ∀ k ∈ [i, j], C.lo k ≤ c ∧ c < C.hi k := fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      exacts [⟨hi.le.trans hm.2.le, hon _ (hi.le.trans hm.2.le) hi'⟩,
        ⟨hj.le.trans hm.2.le, hon _ (hj.le.trans hm.2.le) hj'⟩]
    have hcons : ∀ k ∈ [i, j], ∀ y ∈ A ++ k :: B, C.lo y ≤ c ∧ c < C.hi y := fun k hk y hy => by
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | hy
      exacts [hon' y (List.mem_append_left _ hy), honij _ hk, hon' y (List.mem_append_right _ hy)]
    filter_upwards [Ico_mem_nhdsGE hm.1] with p hap
    filter_upwards [hext, eventually_sparse (C := C) (point := point) c,
      eventually_isOrdered_extend hG hm.2.le (fun t ht => (ho t ht).1) (hcons i (by simp)),
      eventually_isOrdered_extend hG hm.2.le (fun t ht => (ho t ht).2) (hcons j (by simp)),
      eventually_isOrdered_right hG (List.pairwise_pair.2 (hlt c ⟨hm.2, le_rfl⟩)) honij]
      with q hq₁ ⟨hcq, hlo, hhi, hpt⟩ hoi hoj hij
    refine ⟨A, B, hA, hB, hspan p q hap.1 hhi, fun t ht => hq₁ t ⟨hap.1.trans ht.1, ht.2⟩,
      i, j, m, ⟨hap.2, hm.2.trans_le hcq⟩, hu, hv, hi, hj, hhi i (honij i (by simp)).2,
      hhi j (honij j (by simp)).2, hlist hl hap.1 hlo, hno hnc hap.1 hpt, he,
      fun t ht => ⟨hoi t ht, hoj t ht⟩, fun t ht => ?_⟩
    rcases le_or_gt t c with h' | h'
    exacts [hlt t ⟨ht.1, h'⟩, isOrdered_pair.1 (hij t ⟨h'.le, ht.2⟩)]
  | cap u =>
    obtain ⟨i, j, m, hm, hu, hv, hi, hj, hi', hj', hl, hnc, he, ho, hlt⟩ := hg
    filter_upwards [Ico_mem_nhdsGE hm.1] with p hap
    filter_upwards [hext, eventually_sparse (C := C) (point := point) c]
      with q hq₁ ⟨hcq, hlo, hhi, hpt⟩
    exact ⟨A, B, hA, hB, hspan p q hap.1 hhi, fun t ht => hq₁ t ⟨hap.1.trans ht.1, ht.2⟩,
      i, j, m, ⟨hap.2, hm.2.trans_le hcq⟩, hu, hv, hi, hj, hi'.trans hap.1, hj'.trans hap.1,
      hlist hl hap.1 hlo, hno hnc hap.1 hpt, he, fun t ht => ho t ⟨hap.1.trans ht.1, ht.2⟩,
      fun t ht => hlt t ⟨hap.1.trans ht.1, ht.2⟩⟩
  | coupon box =>
    obtain ⟨k, below, above, hlab, hk, hone, hbs, hat, hb, hab, hpl, hl, hAk, hBk, hob, hoa⟩ := hg
    have honab : ∀ y ∈ A ++ above ++ B, C.lo y ≤ c ∧ c < C.hi y := fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      exacts [hon' y (List.mem_append_left _ hy), ⟨(hab y hy).1.le.trans hk.2.le,
        hon y ((hab y hy).1.le.trans hk.2.le) (hab y hy).2⟩, hon' y (List.mem_append_right _ hy)]
    filter_upwards [Ico_mem_nhdsGE hk.1] with p hap
    filter_upwards [hext, eventually_sparse (C := C) (point := point) c,
      eventually_isOrdered_right hG (hoa c ⟨hk.2, le_rfl⟩) honab]
      with q hq₁ ⟨hcq, hlo, hhi, hpt⟩ hoc
    refine ⟨A, B, hA, hB, hspan p q hap.1 hhi, fun t ht => hq₁ t ⟨hap.1.trans ht.1, ht.2⟩,
      k, below, above, hlab, ⟨hap.2, hk.2.trans_le hcq⟩,
      fun k' hk' => hone k' ⟨hap.1.trans hk'.1, hpt k' hk'.2⟩, hbs, hat,
      fun y hy => ⟨(hb y hy).1.trans hap.1, (hb y hy).2⟩,
      fun y hy => ⟨(hab y hy).1, hhi y (honab y (by simp [hy])).2⟩, hpl, hlist hl hap.1 hlo,
      hAk, hBk, fun t ht => hob t ⟨hap.1.trans ht.1, ht.2⟩, fun t ht => ?_⟩
    rcases le_or_gt t c with h' | h'
    exacts [hoa t ⟨ht.1, h'⟩, hoc t ⟨h'.le, ht.2⟩]

/-- Two orders that differ in one strand and the order of these two strands give one order. -/
theorem IsOrdered.insert_pair {y : ℝ} {A B : List (Fin C.size)} {i j : Fin C.size}
    (h₁ : C.IsOrdered y (A ++ i :: B)) (h₂ : C.IsOrdered y (A ++ j :: B))
    (h : C.place i y 0 < C.place j y 0) : C.IsOrdered y (A ++ i :: j :: B) := by
  simp only [IsOrdered, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h₁ h₂ ⊢
  refine ⟨h₁.1, ⟨?_, h₂.2.1⟩, fun u hu => ?_⟩
  · rintro v (rfl | hv)
    exacts [h, h₁.2.1.1 v hv]
  · rintro v (rfl | rfl | hv)
    exacts [h₁.2.2 u hu v (.inl rfl), h₂.2.2 u hu v (.inl rfl), h₁.2.2 u hu v (.inr hv)]

/-- A slice is a crossing without ends and coupons inside, or one height carries all its ends
and coupons and the slice is one also in every smaller slab round that height. -/
theorem IsSlice.crossing_or_event {x : Slice κ Coupon} {a b : ℝ}
    (h : C.IsSlice point label x a b) (hlh : ∀ i, C.lo i ≤ C.hi i) :
    ((∃ u v o, x.gen = .crossing u v o) ∧
      (∀ i, C.lo i ∉ Ioo a b ∧ C.hi i ∉ Ioo a b) ∧ ∀ k, point k 1 ∉ Ioo a b) ∨
    ∃ m ∈ Ioo a b, (∀ i, (C.lo i ∈ Ioo a b → C.lo i = m) ∧ (C.hi i ∈ Ioo a b → C.hi i = m)) ∧
      (∀ k, point k 1 ∈ Ioo a b → point k 1 = m) ∧
      ((∃ i, C.lo i = m ∨ C.hi i = m) ∨ ∃ k, point k 1 = m) ∧
      (∀ p ∈ Ico a m, ∀ q ∈ Ioc m b, C.IsSlice point label x p q) ∧
      (∀ t ∈ Ico a m, C.IsWord point label [] x.src a t) ∧
      ∀ t ∈ Ioc m b, C.IsWord point label [] x.tgt t b := by
  obtain ⟨A, B, hA, hB, hsp, hord, hg⟩ := h
  have hout : ∀ k ∈ A ++ B, C.lo k ∉ Ioo a b ∧ C.hi k ∉ Ioo a b := fun k hk =>
    ⟨fun e => (hsp k hk).1.not_gt e.1, fun e => (hsp k hk).2.not_gt e.2⟩
  have listed : ∀ {l}, C.IsListed a b l → ∀ k, C.lo k ∈ Ioo a b ∨ C.hi k ∈ Ioo a b → k ∈ l :=
    fun hl k hk => hk.elim (fun e => hl.2 k e.2.le (e.1.le.trans (hlh k)))
      fun e => hl.2 k ((hlh k).trans e.2.le) e.1.le
  have hspan : ∀ {p q}, a ≤ p → q ≤ b → C.IsSpanning p q (A ++ B) := fun hp hq i hi =>
    ⟨(hsp i hi).1.trans hp, hq.trans (hsp i hi).2⟩
  have hord' : ∀ {p q}, a ≤ p → q ≤ b → ∀ t ∈ Icc p q, C.IsOrdered t (A ++ B) := fun hp hq t ht =>
    hord t ⟨hp.trans ht.1, ht.2.trans hq⟩
  have hlist : ∀ {l p q}, C.IsListed a b l → a ≤ p → q ≤ b → C.IsListed p q l := fun hl hp hq =>
    ⟨hl.1, fun i h₁ h₂ => hl.2 i (h₁.trans hq) (hp.trans h₂)⟩
  have hno : ∀ {p q}, NoCoupon point a b → a ≤ p → q ≤ b → NoCoupon point p q :=
    fun hn hp hq k hk => hn k ⟨hp.trans hk.1, hk.2.trans hq⟩
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing u v o =>
    obtain ⟨i, j, -, -, hij, hl, hnc, -⟩ := hg
    refine .inl ⟨⟨u, v, o, rfl⟩, fun k => ?_, fun k hk => hnc k ⟨hk.1.le, hk.2.le⟩⟩
    by_contra hk
    simp only [not_and_or, not_not] at hk
    have hk' := listed hl k hk
    simp only [List.mem_append, List.mem_cons] at hk'
    rcases hk' with hk' | rfl | rfl | hk'
    · exact hk.elim (hout k (List.mem_append_left _ hk')).1 (hout k (List.mem_append_left _ hk')).2
    · exact hk.elim (fun e => (hij k (by simp)).1.not_gt e.1)
        fun e => (hij k (by simp)).2.not_gt e.2
    · exact hk.elim (fun e => (hij k (by simp)).1.not_gt e.1)
        fun e => (hij k (by simp)).2.not_gt e.2
    · exact hk.elim (hout k (List.mem_append_right _ hk')).1
        (hout k (List.mem_append_right _ hk')).2
  | cup u =>
    obtain ⟨i, j, m, hm, hu, hv, hi, hj, hi', hj', hl, hnc, he, ho, hlt⟩ := hg
    refine .inr ⟨m, hm, fun k => ?_, fun k hk => absurd ⟨hk.1.le, hk.2.le⟩ (hnc k),
      .inl ⟨i, .inl hi⟩, fun p hp q hq => ⟨A, B, hA, hB, hspan hp.1 hq.2, hord' hp.1 hq.2,
        i, j, m, ⟨hp.2, hq.1⟩, hu, hv, hi, hj, hq.2.trans hi', hq.2.trans hj',
        hlist hl hp.1 hq.2, hno hnc hp.1 hq.2, he, fun t ht => ho t ⟨ht.1, ht.2.trans hq.2⟩,
        fun t ht => hlt t ⟨ht.1, ht.2.trans hq.2⟩⟩, fun t ht => ?_, fun t ht => ?_⟩
    rotate_left
    · refine ⟨hno hnc le_rfl (ht.2.le.trans hm.2.le), A ++ B, by simp [Slice.src, Generator.src,
        hA, hB], ⟨hl.1.sublist (List.Sublist.append_left
        ((List.sublist_cons_self j B).trans (List.sublist_cons_self i _)) A), fun k h₁ h₂ => ?_⟩,
        hspan le_rfl (ht.2.le.trans hm.2.le), hord' le_rfl (ht.2.le.trans hm.2.le)⟩
      have h' := hl.2 k (h₁.trans (ht.2.le.trans hm.2.le)) h₂
      simp only [List.mem_append, List.mem_cons] at h' ⊢
      rcases h' with h' | rfl | rfl | h'
      exacts [.inl h', absurd (hi ▸ h₁) ht.2.not_ge, absurd (hj ▸ h₁) ht.2.not_ge, .inr h']
    · refine ⟨hno hnc (hm.1.le.trans ht.1.le) le_rfl, A ++ i :: j :: B,
        by simp [Slice.tgt, Generator.tgt, hA, hB, hu, hv], hlist hl (hm.1.le.trans ht.1.le) le_rfl,
        fun k hk => ?_, fun s hs => IsOrdered.insert_pair
          (ho s ⟨ht.1.le.trans hs.1, hs.2⟩).1 (ho s ⟨ht.1.le.trans hs.1, hs.2⟩).2
          (hlt s ⟨ht.1.trans_le hs.1, hs.2⟩)⟩
      simp only [List.mem_append, List.mem_cons] at hk
      rcases hk with hk | rfl | rfl | hk
      exacts [hspan (hm.1.le.trans ht.1.le) le_rfl k (List.mem_append_left _ hk),
        ⟨hi.le.trans ht.1.le, hi'⟩, ⟨hj.le.trans ht.1.le, hj'⟩,
        hspan (hm.1.le.trans ht.1.le) le_rfl k (List.mem_append_right _ hk)]
    have key := listed hl k
    simp only [List.mem_append, List.mem_cons] at key
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases key (.inl e) with h' | rfl | rfl | h'
      exacts [absurd e (hout k (List.mem_append_left _ h')).1, hi, hj,
        absurd e (hout k (List.mem_append_right _ h')).1]
    · rcases key (.inr e) with h' | rfl | rfl | h'
      exacts [absurd e (hout k (List.mem_append_left _ h')).2, absurd e.2 hi'.not_gt,
        absurd e.2 hj'.not_gt, absurd e (hout k (List.mem_append_right _ h')).2]
  | cap u =>
    obtain ⟨i, j, m, hm, hu, hv, hi, hj, hi', hj', hl, hnc, he, ho, hlt⟩ := hg
    refine .inr ⟨m, hm, fun k => ?_, fun k hk => absurd ⟨hk.1.le, hk.2.le⟩ (hnc k),
      .inl ⟨i, .inr hi⟩, fun p hp q hq => ⟨A, B, hA, hB, hspan hp.1 hq.2, hord' hp.1 hq.2,
        i, j, m, ⟨hp.2, hq.1⟩, hu, hv, hi, hj, hi'.trans hp.1, hj'.trans hp.1,
        hlist hl hp.1 hq.2, hno hnc hp.1 hq.2, he, fun t ht => ho t ⟨hp.1.trans ht.1, ht.2⟩,
        fun t ht => hlt t ⟨hp.1.trans ht.1, ht.2⟩⟩, fun t ht => ?_, fun t ht => ?_⟩
    rotate_left
    · refine ⟨hno hnc le_rfl (ht.2.le.trans hm.2.le), A ++ i :: j :: B,
        by simp [Slice.src, Generator.src, hA, hB, hu, hv], hlist hl le_rfl (ht.2.le.trans hm.2.le),
        fun k hk => ?_, fun s hs => IsOrdered.insert_pair
          (ho s ⟨hs.1, hs.2.trans ht.2.le⟩).1 (ho s ⟨hs.1, hs.2.trans ht.2.le⟩).2
          (hlt s ⟨hs.1, hs.2.trans_lt ht.2⟩)⟩
      simp only [List.mem_append, List.mem_cons] at hk
      rcases hk with hk | rfl | rfl | hk
      exacts [hspan le_rfl (ht.2.le.trans hm.2.le) k (List.mem_append_left _ hk),
        ⟨hi', ht.2.le.trans hi.ge⟩, ⟨hj', ht.2.le.trans hj.ge⟩,
        hspan le_rfl (ht.2.le.trans hm.2.le) k (List.mem_append_right _ hk)]
    · refine ⟨hno hnc (hm.1.le.trans ht.1.le) le_rfl, A ++ B, by simp [Slice.tgt, Generator.tgt,
        hA, hB], ⟨hl.1.sublist (List.Sublist.append_left
        ((List.sublist_cons_self j B).trans (List.sublist_cons_self i _)) A), fun k h₁ h₂ => ?_⟩,
        hspan (hm.1.le.trans ht.1.le) le_rfl, hord' (hm.1.le.trans ht.1.le) le_rfl⟩
      have h' := hl.2 k h₁ ((hm.1.le.trans ht.1.le).trans h₂)
      simp only [List.mem_append, List.mem_cons] at h' ⊢
      rcases h' with h' | rfl | rfl | h'
      exacts [.inl h', absurd (hi ▸ h₂) ht.1.not_ge, absurd (hj ▸ h₂) ht.1.not_ge, .inr h']
    have key := listed hl k
    simp only [List.mem_append, List.mem_cons] at key
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases key (.inl e) with h' | rfl | rfl | h'
      exacts [absurd e (hout k (List.mem_append_left _ h')).1, absurd e.1 hi'.not_gt,
        absurd e.1 hj'.not_gt, absurd e (hout k (List.mem_append_right _ h')).1]
    · rcases key (.inr e) with h' | rfl | rfl | h'
      exacts [absurd e (hout k (List.mem_append_left _ h')).2, hi, hj,
        absurd e (hout k (List.mem_append_right _ h')).2]
  | coupon box =>
    obtain ⟨c, below, above, hlab, hc, hone, hbs, hat, hb, hab, hpl, hl, hAc, hBc, hob, hoa⟩ := hg
    refine .inr ⟨point c 1, hc, fun k => ?_, fun k hk => by rw [hone k ⟨hk.1.le, hk.2.le⟩],
      .inr ⟨c, rfl⟩, fun p hp q hq => ⟨A, B, hA, hB, hspan hp.1 hq.2, hord' hp.1 hq.2,
        c, below, above, hlab, ⟨hp.2, hq.1⟩,
        fun k hk => hone k ⟨hp.1.trans hk.1, hk.2.trans hq.2⟩, hbs, hat,
        fun y hy => ⟨(hb y hy).1.trans hp.1, (hb y hy).2⟩,
        fun y hy => ⟨(hab y hy).1, hq.2.trans (hab y hy).2⟩, hpl, hlist hl hp.1 hq.2, hAc, hBc,
        fun t ht => hob t ⟨hp.1.trans ht.1, ht.2⟩, fun t ht => hoa t ⟨ht.1, ht.2.trans hq.2⟩⟩,
      fun t ht => ?_, fun t ht => ?_⟩
    rotate_left
    · refine ⟨fun k hk => ?_, A ++ below ++ B, by simp [Slice.src, Generator.src, hA, hB, hbs],
        ⟨hl.1.sublist (((List.sublist_append_left (A ++ below) above)).append_right B),
          fun k h₁ h₂ => ?_⟩, fun k hk => ?_, fun s hs => hob s ⟨hs.1, hs.2.trans_lt ht.2⟩⟩
      · have := hone k ⟨hk.1, hk.2.trans (ht.2.le.trans hc.2.le)⟩
        exact ht.2.not_ge (this ▸ hk.2)
      · have h' := hl.2 k (h₁.trans (ht.2.le.trans hc.2.le)) h₂
        simp only [List.mem_append] at h' ⊢
        rcases h' with ((h' | h') | h') | h'
        exacts [.inl (.inl h'), .inl (.inr h'),
          absurd ((hab k h').1 ▸ h₁) ht.2.not_ge, .inr h']
      · simp only [List.mem_append] at hk
        rcases hk with (hk | hk) | hk
        exacts [hspan le_rfl (ht.2.le.trans hc.2.le) k (List.mem_append_left _ hk),
          ⟨(hb k hk).1, ht.2.le.trans (hb k hk).2.ge⟩,
          hspan le_rfl (ht.2.le.trans hc.2.le) k (List.mem_append_right _ hk)]
    · refine ⟨fun k hk => ?_, A ++ above ++ B, by simp [Slice.tgt, Generator.tgt, hA, hB, hat],
        ⟨hl.1.sublist ((((List.sublist_append_right below above).append_left A).trans
          (by rw [List.append_assoc])).append_right B),
          fun k h₁ h₂ => ?_⟩, fun k hk => ?_, fun s hs => hoa s ⟨ht.1.trans_le hs.1, hs.2⟩⟩
      · have := hone k ⟨(hc.1.le.trans ht.1.le).trans hk.1, hk.2⟩
        exact ht.1.not_ge (this ▸ hk.1)
      · have h' := hl.2 k h₁ ((hc.1.le.trans ht.1.le).trans h₂)
        simp only [List.mem_append] at h' ⊢
        rcases h' with ((h' | h') | h') | h'
        exacts [.inl (.inl h'), absurd ((hb k h').2 ▸ h₂) ht.1.not_ge, .inl (.inr h'), .inr h']
      · simp only [List.mem_append] at hk
        rcases hk with (hk | hk) | hk
        exacts [hspan (hc.1.le.trans ht.1.le) le_rfl k (List.mem_append_left _ hk),
          ⟨(hab k hk).1.le.trans ht.1.le, (hab k hk).2⟩,
          hspan (hc.1.le.trans ht.1.le) le_rfl k (List.mem_append_right _ hk)]
    have key := listed hl k
    simp only [List.mem_append] at key
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases key (.inl e) with ((h' | h') | h') | h'
      exacts [absurd e (hout k (List.mem_append_left _ h')).1, absurd e.1 (hb k h').1.not_gt,
        (hab k h').1, absurd e (hout k (List.mem_append_right _ h')).1]
    · rcases key (.inr e) with ((h' | h') | h') | h'
      exacts [absurd e (hout k (List.mem_append_left _ h')).2, (hb k h').2,
        absurd e.2 (hab k h').2.not_gt, absurd e (hout k (List.mem_append_right _ h')).2]

end Canon.Skein.RibbonLevel.Chart

end
