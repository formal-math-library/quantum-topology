import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSlabLayer

/-!
# The chart of a family that shows a word

When the slabs of a family at a time hold strands as a word of slices demands, the chart of the
runs of its curves shows the word, the coupons being points.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.IsDrawnWord.isWord_runChart`
-/

noncomputable section

open Set Function

namespace Canon.Skein.RibbonLevel.Strands.Family

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} {F : K.Family} {s : ℝ}

/-- Two of two agree only by being one or if both agree. -/
private theorem eq_or_eq_of_fin_two {β : Type*} {f : Fin 2 → β} :
    ∀ {i j : Fin 2}, f i = f j → i = j ∨ f 0 = f 1 := by
  simp [Fin.forall_fin_two, eq_comm]

/-- The strands of three regions between two walls that the curves avoid. -/
theorem isSlabLayer_sum {a b : ℝ} (hab : a < b) {p q : ℝ → ℝ} (hpq : ∀ y ∈ Icc a b, p y < q y)
    (hwall : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve e s t).1 1 ∈ Icc a b →
      (F.curve e s t).1 0 ≠ p ((F.curve e s t).1 1) ∧
        (F.curve e s t).1 0 ≠ q ((F.curve e s t).1 1))
    {l r : List (TangleEnd κ)} {γA : Fin l.length → ℝ → Point} {γB : Fin r.length → ℝ → Point}
    (hA : F.IsLayer s {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)} l.get (fun _ => a) (fun _ => b) γA)
    (hA' : ∀ i j, i < j → ∀ y ∈ Icc a b, γA i y 0 < γA j y 0)
    (hB : F.IsLayer s {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0} r.get (fun _ => a) (fun _ => b) γB)
    (hB' : ∀ i j, i < j → ∀ y ∈ Icc a b, γB i y 0 < γB j y 0)
    {ι : Type*} {e : ι → TangleEnd κ} {lo hi : ι → ℝ} {γ : ι → ℝ → Point}
    (hM : F.IsLayer s {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)} e lo hi γ)
    (hle : ∀ i, a ≤ lo i ∧ lo i < hi i ∧ hi i ≤ b)
    (hap : ∀ i j, ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc (lo j) (hi j) → γ i y = γ j y → i = j ∨
      y ∈ Ioo a b ∧ (y = lo i ∧ y = lo j ∨ y = hi i ∧ y = hi j ∨ ∃ c, γ i y = F.coupon c s))
    (hc : ∀ c, F.coupon c s 1 ∈ Icc a b → F.coupon c s 1 ∈ Ioo a b ∧
      (p (F.coupon c s 1) < F.coupon c s 0 ∧ F.coupon c s 0 < q (F.coupon c s 1)) ∧
      ∀ i, ∀ y ∈ Ioo (lo i) (hi i), γ i y ≠ F.coupon c s) :
    F.IsSlabLayer s a b (Sum.elim l.get (Sum.elim e r.get))
      (Sum.elim (fun _ => a) (Sum.elim lo fun _ => a))
      (Sum.elim (fun _ => b) (Sum.elim hi fun _ => b)) (Sum.elim γA (Sum.elim γ γB)) := by
  have inA : ∀ i, ∀ y ∈ Icc a b, γA i y 0 < p y := fun i y hy => by
    have := (hA.mem i y hy).1.2
    rwa [hA.height i y hy] at this
  have inB : ∀ i, ∀ y ∈ Icc a b, q y < γB i y 0 := fun i y hy => by
    have := (hB.mem i y hy).1.2
    rwa [hB.height i y hy] at this
  have inM : ∀ i, ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc a b ∧ p y < γ i y 0 ∧ γ i y 0 < q y := by
    intro i y hy
    have := (hM.mem i y hy).1
    simpa [hM.height i y hy] using this
  constructor
  · refine ⟨?_, ?_, fun e' t ht hU => ?_, ?_, ?_⟩
    · rintro (i | i | i)
      exacts [hA.continuousOn i, hM.continuousOn i, hB.continuousOn i]
    · rintro (i | i | i)
      exacts [hA.height i, hM.height i, hB.height i]
    · obtain ⟨h₁, h₂⟩ := hwall e' t ht hU
      rcases h₁.lt_or_gt with h | h
      · obtain ⟨i, y, hy, he⟩ := hA.cover e' t ht ⟨hU, h⟩
        exact ⟨.inl i, y, hy, he⟩
      rcases h₂.lt_or_gt with h' | h'
      · obtain ⟨i, y, hy, he⟩ := hM.cover e' t ht ⟨hU, h, h'⟩
        exact ⟨.inr (.inl i), y, hy, he⟩
      · obtain ⟨i, y, hy, he⟩ := hB.cover e' t ht ⟨hU, h'⟩
        exact ⟨.inr (.inr i), y, hy, he⟩
    · rintro (i | i | i) y hy
      exacts [⟨(hA.mem i y hy).1.1, (hA.mem i y hy).2⟩, ⟨(hM.mem i y hy).1.1, (hM.mem i y hy).2⟩,
        ⟨(hB.mem i y hy).1.1, (hB.mem i y hy).2⟩]
    · rintro (i | i | i)
      exacts [hA.along i, hM.along i, hB.along i]
  · rintro (i | i | i)
    exacts [le_rfl, (hle i).1, le_rfl]
  · rintro (i | i | i)
    exacts [hab, (hle i).2.1, hab]
  · rintro (i | i | i)
    exacts [le_rfl, (hle i).2.2, le_rfl]
  · rintro (i | i | i) (j | j | j) y hy hy' he <;> simp only [Sum.elim_inl, Sum.elim_inr] at *
    · refine .inl (congrArg _ ?_)
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [(hA' i j h y hy).ne (by rw [he]), (hA' j i h y hy).ne (by rw [he])]
    · exact absurd (congrArg (fun z : Point => z 0) he)
        ((inA i y hy).trans (inM j y hy').2.1).ne
    · exact absurd (congrArg (fun z : Point => z 0) he)
        ((inA i y hy).trans ((hpq y hy).trans (inB j y hy'))).ne
    · exact absurd (congrArg (fun z : Point => z 0) he)
        ((inA j y hy').trans (inM i y hy).2.1).ne'
    · exact (hap i j y hy hy' he).imp (fun h => by rw [h]) id
    · exact absurd (congrArg (fun z : Point => z 0) he)
        ((inM i y hy).2.2.trans (inB j y hy')).ne
    · exact absurd (congrArg (fun z : Point => z 0) he)
        ((inA j y hy').trans ((hpq y hy).trans (inB i y hy))).ne'
    · exact absurd (congrArg (fun z : Point => z 0) he)
        ((inM j y hy').2.2.trans (inB i y hy)).ne'
    · refine .inl (congrArg _ (congrArg _ ?_))
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [(hB' i j h y hy).ne (by rw [he]), (hB' j i h y hy).ne (by rw [he])]
  · intro c hcI
    obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := hc c hcI
    refine ⟨h₁, ?_⟩
    rintro (i | i | i) y hy e' <;> simp only [Sum.elim_inl, Sum.elim_inr] at *
    · obtain rfl : F.coupon c s 1 = y := e' ▸ hA.height i y (Ioo_subset_Icc_self hy)
      have := inA i _ (Ioo_subset_Icc_self hy)
      rw [e'] at this
      exact this.not_gt h₂
    · exact h₄ i y hy e'
    · obtain rfl : F.coupon c s 1 = y := e' ▸ hB.height i y (Ioo_subset_Icc_self hy)
      have := inB i _ (Ioo_subset_Icc_self hy)
      rw [e'] at this
      exact this.not_gt h₃

variable (hR : F.IsRibbon s)
  (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite)
include hR

/-- A drawn slice is one of the chart of runs, and no run turns at its levels. -/
theorem IsDrawnSlice.isSlice_runChart {x : SlicedTangle.Slice κ Coupon} {a c : ℝ} (ha : -1 ≤ a)
    (hac : a < c) (hc : c < 1) (h : F.IsDrawnSlice s x a c) :
    ((∀ k, (runChart hfin).hi k ≠ a) → (∀ k, (runChart hfin).lo k ≠ c) →
      (runChart hfin).IsSlice (fun i => F.coupon i s) K.label x a c) ∧
    (∀ k, (runChart hfin).hi k ≠ c) ∧ (-1 < a → ∀ k, (runChart hfin).lo k ≠ a) := by
  obtain ⟨p, q, -, -, hpq, hwall, honly, huniq, ⟨γA, hA, hA'⟩, hM, ⟨γB, hB, hB'⟩⟩ := h
  set C := runChart hfin
  -- the strands of the middle, and what they give
  have main : ∀ {ι : Type} [Finite ι] {e : ι → TangleEnd κ} {lo hi : ι → ℝ} {γ : ι → ℝ → Point},
      F.IsSlabLayer s a c (Sum.elim x.left.get (Sum.elim e x.right.get))
        (Sum.elim (fun _ => a) (Sum.elim lo fun _ => a))
        (Sum.elim (fun _ => c) (Sum.elim hi fun _ => c)) (Sum.elim γA (Sum.elim γ γB)) →
      ((∀ i, ∀ y ∈ Icc (lo i) (hi i), p y < γ i y 0 ∧ γ i y 0 < q y) →
      ∀ g, ((∀ k, C.hi k ≠ a) → (∀ k, C.lo k ≠ c) →
        ∀ (A B : List (Fin C.size)) (M : ι → Fin C.size), Injective M →
          (∀ i, C.strandEnd (M i) = e i ∧ max (C.lo (M i)) a = lo i ∧ min (C.hi (M i)) c = hi i ∧
            ∀ y ∈ Icc (lo i) (hi i), C.place (M i) y = γ i y) →
          C.IsSpanning a c (A ++ B) →
          (∀ y ∈ Icc a c, ∀ L : List ι, (∀ i ∈ L, y ∈ Icc (lo i) (hi i)) →
            L.Pairwise (fun i j => γ i y 0 < γ j y 0) → C.IsOrdered y (A ++ L.map M ++ B)) →
          (∀ L : List ι, L.Nodup → (∀ i, i ∈ L) → C.IsListed a c (A ++ L.map M ++ B)) →
          (∀ y ∈ Icc a c, (∀ k ∈ A, C.place k y 0 < p y) ∧ ∀ k ∈ B, q y < C.place k y 0) →
          C.IsGenerator (fun i => F.coupon i s) K.label a c A B g) →
      ((∀ k, C.hi k ≠ a) → (∀ k, C.lo k ≠ c) →
        C.IsSlice (fun i => F.coupon i s) K.label ⟨x.left, g, x.right⟩ a c) ∧
      (∀ k, C.hi k ≠ c) ∧ (-1 < a → ∀ k, C.lo k ≠ a)) := by
    intro ι _ e lo hi γ hS hmid g hg
    obtain ⟨r, hinj, hr, hrange⟩ := hS.exists_strand hR hac ha hc.le hfin
    refine ⟨fun hna hnc => ?_, fun k => (hS.ne_boundary hR hac ha hc.le hfin k).1 hc,
      fun ha1 k => (hS.ne_boundary hR hac ha hc.le hfin k).2 ha1⟩
    have hside : ∀ i, (i.isLeft ∨ ∃ j, i = .inr (.inr j)) → C.lo (r i) ≤ a ∧ c ≤ C.hi (r i) ∧
        ∀ y ∈ Icc a c, C.place (r i) y = Sum.elim γA (Sum.elim γ γB) i y := by
      intro i hi'
      obtain ⟨-, h₁, h₂, h₃⟩ := hr i
      rcases i with i | i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] at h₁ h₂ h₃ ⊢
      · exact ⟨(le_max_left _ _).trans h₁.le, h₂.ge.trans (min_le_left _ _), h₃⟩
      · simp at hi'
      · exact ⟨(le_max_left _ _).trans h₁.le, h₂.ge.trans (min_le_left _ _), h₃⟩
    set A := List.ofFn fun i => r (.inl i)
    set B := List.ofFn fun i => r (.inr (.inr i))
    have hAp : ∀ y ∈ Icc a c, (∀ k ∈ A, C.place k y 0 < p y) ∧ ∀ k ∈ B, q y < C.place k y 0 := by
      intro y hy
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
      · rw [(hside _ (.inl rfl)).2.2 y hy, Sum.elim_inl]
        have := (hA.mem i y hy).1.2
        rwa [hA.height i y hy] at this
      · rw [(hside _ (.inr ⟨i, rfl⟩)).2.2 y hy, Sum.elim_inr, Sum.elim_inr]
        have := (hB.mem i y hy).1.2
        rwa [hB.height i y hy] at this
    have hord : ∀ y ∈ Icc a c, ∀ L : List ι, (∀ i ∈ L, y ∈ Icc (lo i) (hi i)) →
        L.Pairwise (fun i j => γ i y 0 < γ j y 0) →
        C.IsOrdered y (A ++ (L.map fun i => r (.inr (.inl i))) ++ B) := by
      intro y hy L hL hLo
      have hval : ∀ i ∈ L, C.place (r (.inr (.inl i))) y 0 = γ i y 0 := fun i hi' => by
        rw [(hr (.inr (.inl i))).2.2.2 y (hL i hi')]; rfl
      obtain ⟨hAy, hBy⟩ := hAp y hy
      simp only [Chart.IsOrdered, List.pairwise_append, List.mem_append, List.mem_map, A, B,
        List.pairwise_ofFn, List.pairwise_map]
      refine ⟨⟨fun i j hij => ?_, (List.Pairwise.and_mem.1 hLo).imp fun {i j} h => ?_, ?_⟩,
        fun i j hij => ?_, ?_⟩
      · rw [(hside _ (.inl rfl)).2.2 y hy, (hside _ (.inl rfl)).2.2 y hy]
        exact hA' i j hij y hy
      · rw [hval i h.1, hval j h.2.1]; exact h.2.2
      · rintro k hk _ ⟨i, hi', rfl⟩
        exact (hAy k hk).trans (hval i hi' ▸ (hmid i y (hL i hi')).1)
      · rw [(hside _ (.inr ⟨_, rfl⟩)).2.2 y hy, (hside _ (.inr ⟨_, rfl⟩)).2.2 y hy]
        exact hB' i j hij y hy
      · rintro k (hk | ⟨i, hi', rfl⟩) k' hk'
        · exact ((hAy k hk).trans (hpq y hy)).trans (hBy k' hk')
        · exact (hval i hi' ▸ (hmid i y (hL i hi')).2).trans (hBy k' hk')
    have hlist : ∀ L : List ι, L.Nodup → (∀ i, i ∈ L) →
        C.IsListed a c (A ++ (L.map fun i => r (.inr (.inl i))) ++ B) := by
      intro L hn hmem
      refine ⟨?_, fun k h₁ h₂ => ?_⟩
      · have e : A ++ (L.map fun i => r (.inr (.inl i))) ++ B =
            ((List.ofFn fun i => Sum.inl i) ++ (L.map fun i => Sum.inr (Sum.inl i)) ++
              List.ofFn fun i => Sum.inr (Sum.inr i)).map r := by
          simp [A, B, List.map_ofFn, Function.comp_def]
        rw [e]
        refine List.Nodup.map hinj ?_
        refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_ofFn.2 Sum.inl_injective,
          hn.map (Sum.inr_injective.comp Sum.inl_injective), by simp⟩,
          List.nodup_ofFn.2 (Sum.inr_injective.comp Sum.inr_injective), by simp⟩
      · obtain ⟨i, rfl⟩ := hrange k (h₁.lt_of_ne (hnc k)) (h₂.lt_of_ne' (hna k))
        simp only [List.mem_append, List.mem_map, A, B, List.mem_ofFn]
        rcases i with i | i | i
        exacts [.inl (.inl ⟨i, rfl⟩), .inl (.inr ⟨i, hmem i, rfl⟩), .inr ⟨i, rfl⟩]
    have hspan : C.IsSpanning a c (A ++ B) := fun k hk => by
      rcases List.mem_append.1 hk with hk | hk <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
      exacts [⟨(hside _ (.inl rfl)).1, (hside _ (.inl rfl)).2.1⟩,
        ⟨(hside _ (.inr ⟨i, rfl⟩)).1, (hside _ (.inr ⟨i, rfl⟩)).2.1⟩]
    refine ⟨A, B, ?_, ?_, fun k hk => ?_, fun y hy => ?_,
      hg hna hnc A B (fun i => r (.inr (.inl i))) (fun i j e => by simpa using hinj e)
        (fun i => hr (.inr (.inl i))) (fun k hk => ?_) hord hlist hAp⟩
    · exact (List.map_ofFn ..).trans
        ((congrArg List.ofFn (funext fun i => (hr (.inl i)).1)).trans (List.ofFn_get _))
    · exact (List.map_ofFn ..).trans
        ((congrArg List.ofFn (funext fun i => (hr (.inr (.inr i))).1)).trans (List.ofFn_get _))
    · exact hspan k hk
    · simpa using hord y hy [] (by simp) List.Pairwise.nil
    · exact hspan k hk
  obtain ⟨xl, g, xr⟩ := x
  dsimp only at hA hB hM honly main
  cases g with
  | crossing u v o =>
    obtain ⟨γ, m, hm, hl, h₁, h₂, he, hz⟩ := hM
    have hno : ∀ k, F.coupon k s 1 ∉ Icc a c := fun k hk => by
      obtain ⟨src, tgt, box, e⟩ := honly k hk
      simp at e
    have hz' : γ 0 m 2 ≠ γ 1 m 2 := fun e => by cases o <;> simp [e] at hz
    have hmid : ∀ i, ∀ y ∈ Icc a c, p y < γ i y 0 ∧ γ i y 0 < q y := fun i y hy => by
      have := (hl.mem i y hy).1.2
      rwa [hl.height i y hy] at this
    have hS := isSlabLayer_sum hac hpq hwall hA hA' hB hB' hl
      (fun _ => ⟨le_rfl, hac, le_rfl⟩)
      (fun i j y hy _ e => .inl <| (eq_or_eq_of_fin_two (f := (γ · y)) e).resolve_right fun e => by
        rcases lt_trichotomy y m with hy' | rfl | hy'
        exacts [(h₁ y ⟨hy.1, hy'⟩).ne (by rw [e]), hz' (by rw [e]),
          (h₂ y ⟨hy', hy.2⟩).ne' (by rw [e])])
      fun k hk => absurd hk (hno k)
    refine main hS hmid _ fun hna hnc A B M hM' hMr _ hord hlist _ => ?_
    obtain ⟨hu, hlo₀, hhi₀, hp₀⟩ := hMr 0
    obtain ⟨hv, hlo₁, hhi₁, hp₁⟩ := hMr 1
    refine ⟨M 0, M 1, hu, hv, ?_, ?_, hno, fun y hy => ⟨?_, ?_⟩, ?_, ?_, fun y hy e => ?_⟩
    · simp only [Chart.IsSpanning, List.mem_cons, List.not_mem_nil, or_false]
      rintro k (rfl | rfl)
      exacts [⟨(le_max_left _ _).trans hlo₀.le, hhi₀.ge.trans (min_le_left _ _)⟩,
        ⟨(le_max_left _ _).trans hlo₁.le, hhi₁.ge.trans (min_le_left _ _)⟩]
    · simpa using hlist [0, 1] (by simp) (fun i => by fin_cases i <;> simp)
    · simpa using hord y hy [0] (by simpa using hy) (List.pairwise_singleton _ _)
    · simpa using hord y hy [1] (by simpa using hy) (List.pairwise_singleton _ _)
    · rw [hp₀ a (left_mem_Icc.2 hac.le), hp₁ a (left_mem_Icc.2 hac.le)]
      exact h₁ a ⟨le_rfl, hm.1⟩
    · rw [hp₀ c (right_mem_Icc.2 hac.le), hp₁ c (right_mem_Icc.2 hac.le)]
      exact h₂ c ⟨hm.2, le_rfl⟩
    · rw [hp₀ y hy, hp₁ y hy] at e ⊢
      rcases lt_trichotomy y m with hy' | rfl | hy'
      · exact absurd (by rw [e]) (h₁ y ⟨hy.1, hy'⟩).ne
      · exact hz
      · exact absurd (by rw [e]) (h₂ y ⟨hy', hy.2⟩).ne'
  | cup u =>
    obtain ⟨γ, m, hm, hl, he, hlt⟩ := hM
    have hno : ∀ k, F.coupon k s 1 ∉ Icc a c := fun k hk => by
      obtain ⟨src, tgt, box, e⟩ := honly k hk
      simp at e
    have hmid : ∀ i, ∀ y ∈ Icc m c, p y < γ i y 0 ∧ γ i y 0 < q y := fun i y hy => by
      have := (hl.mem i y hy).1.2
      rwa [hl.height i y hy] at this
    have hS := isSlabLayer_sum hac hpq hwall hA hA' hB hB' hl
      (fun _ => ⟨hm.1.le, hm.2, le_rfl⟩)
      (fun i j y hy _ e => by
        rcases hy.1.eq_or_lt with rfl | hy'
        · exact .inr ⟨hm, .inl ⟨rfl, rfl⟩⟩
        · exact .inl ((eq_or_eq_of_fin_two (f := (γ · y)) e).resolve_right fun e =>
            (hlt y ⟨hy', hy.2⟩).ne (by rw [e])))
      fun k hk => absurd hk (hno k)
    refine main hS hmid _ fun hna hnc A B M hM' hMr _ hord hlist _ => ?_
    obtain ⟨hu, hlo₀, hhi₀, hp₀⟩ := hMr 0
    obtain ⟨hv, hlo₁, hhi₁, hp₁⟩ := hMr 1
    have hlo : ∀ {z}, max z a = m → z = m := fun {z} e => by
      rcases max_choice z a with h' | h' <;> rw [h'] at e
      exacts [e, absurd e hm.1.ne]
    refine ⟨M 0, M 1, m, hm, hu, hv, hlo hlo₀, hlo hlo₁, hhi₀.ge.trans (min_le_left _ _),
      hhi₁.ge.trans (min_le_left _ _), ?_, hno, ?_, fun y hy => ⟨?_, ?_⟩, fun y hy => ?_⟩
    · simpa using hlist [0, 1] (by simp) (fun i => by fin_cases i <;> simp)
    · rw [hp₀ m ⟨le_rfl, hm.2.le⟩, hp₁ m ⟨le_rfl, hm.2.le⟩, he]
    · simpa using hord y ⟨hm.1.le.trans hy.1, hy.2⟩ [0] (by simpa using hy)
        (List.pairwise_singleton _ _)
    · simpa using hord y ⟨hm.1.le.trans hy.1, hy.2⟩ [1] (by simpa using hy)
        (List.pairwise_singleton _ _)
    · rw [hp₀ y (Ioc_subset_Icc_self hy), hp₁ y (Ioc_subset_Icc_self hy)]
      exact hlt y hy
  | cap u =>
    obtain ⟨γ, m, hm, hl, he, hlt⟩ := hM
    have hno : ∀ k, F.coupon k s 1 ∉ Icc a c := fun k hk => by
      obtain ⟨src, tgt, box, e⟩ := honly k hk
      simp at e
    have hmid : ∀ i, ∀ y ∈ Icc a m, p y < γ i y 0 ∧ γ i y 0 < q y := fun i y hy => by
      have := (hl.mem i y hy).1.2
      rwa [hl.height i y hy] at this
    have hS := isSlabLayer_sum hac hpq hwall hA hA' hB hB' hl
      (fun _ => ⟨le_rfl, hm.1, hm.2.le⟩)
      (fun i j y hy _ e => by
        rcases hy.2.eq_or_lt with rfl | hy'
        · exact .inr ⟨hm, .inr (.inl ⟨rfl, rfl⟩)⟩
        · exact .inl ((eq_or_eq_of_fin_two (f := (γ · y)) e).resolve_right fun e =>
            (hlt y ⟨hy.1, hy'⟩).ne (by rw [e])))
      fun k hk => absurd hk (hno k)
    refine main hS hmid _ fun hna hnc A B M hM' hMr _ hord hlist _ => ?_
    obtain ⟨hu, hlo₀, hhi₀, hp₀⟩ := hMr 0
    obtain ⟨hv, hlo₁, hhi₁, hp₁⟩ := hMr 1
    have hhi : ∀ {z}, min z c = m → z = m := fun {z} e => by
      rcases min_choice z c with h' | h' <;> rw [h'] at e
      exacts [e, absurd e hm.2.ne']
    refine ⟨M 0, M 1, m, hm, hu, hv, hhi hhi₀, hhi hhi₁, (le_max_left _ _).trans hlo₀.le,
      (le_max_left _ _).trans hlo₁.le, ?_, hno, ?_, fun y hy => ⟨?_, ?_⟩, fun y hy => ?_⟩
    · simpa using hlist [0, 1] (by simp) (fun i => by fin_cases i <;> simp)
    · rw [hp₀ m ⟨hm.1.le, le_rfl⟩, hp₁ m ⟨hm.1.le, le_rfl⟩, he]
    · simpa using hord y ⟨hy.1, hy.2.trans hm.2.le⟩ [0] (by simpa using hy)
        (List.pairwise_singleton _ _)
    · simpa using hord y ⟨hy.1, hy.2.trans hm.2.le⟩ [1] (by simpa using hy)
        (List.pairwise_singleton _ _)
    · rw [hp₀ y (Ico_subset_Icc_self hy), hp₁ y (Ico_subset_Icc_self hy)]
      exact hlt y hy
  | @coupon src tgt box =>
    obtain ⟨k, γ, hlab, hkU, hkm, hl, hmeet, hb', ha'⟩ := hM
    set m := F.coupon k s 1
    have hmid : ∀ i, ∀ y ∈ Icc (Sum.elim (fun _ => a) (fun _ => m) i)
        (Sum.elim (fun _ => m) (fun _ => c) i), p y < γ i y 0 ∧ γ i y 0 < q y := fun i y hy => by
      have := (hl.mem i y hy).1.2
      rwa [hl.height i y hy] at this
    have hS := isSlabLayer_sum hac hpq hwall hA hA' hB hB' hl
      (fun i => by
        rcases i with i | i
        exacts [⟨le_rfl, hkm.1, hkm.2.le⟩, ⟨hkm.1.le, hkm.2, le_rfl⟩])
      (fun i j y hy hy' e => by
        by_cases hym : y = m
        · subst hym
          exact .inr ⟨hkm, .inr (.inr ⟨k, hmeet i⟩)⟩
        refine .inl ?_
        rcases i with i | i <;> rcases j with j | j <;>
          simp only [Sum.elim_inl, Sum.elim_inr] at hy hy'
        · refine congrArg _ ?_
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          exacts [(hb' i j h y ⟨hy.1, hy.2.lt_of_ne hym⟩).ne (by rw [e]),
            (hb' j i h y ⟨hy.1, hy.2.lt_of_ne hym⟩).ne (by rw [e])]
        · exact absurd (le_antisymm hy.2 hy'.1) hym
        · exact absurd (le_antisymm hy'.2 hy.1) hym
        · refine congrArg _ ?_
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          exacts [(ha' i j h y ⟨hy.1.lt_of_ne' hym, hy.2⟩).ne (by rw [e]),
            (ha' j i h y ⟨hy.1.lt_of_ne' hym, hy.2⟩).ne (by rw [e])])
      fun k' hk' => by
        obtain rfl := huniq k' k hk' (Ioo_subset_Icc_self hkm)
        refine ⟨hkm, hkU.2, fun i y hy e => ?_⟩
        have := hl.height i y (Ioo_subset_Icc_self hy)
        rw [e] at this
        change m = y at this
        rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, mem_Ioo] at hy <;>
          linarith [hy.1, hy.2]
    refine main hS hmid _ fun hna hnc A B M hM' hMr hAB hord hlist hAp => ?_
    have hlo : ∀ {z}, max z a = m → z = m := fun {z} e => by
      rcases max_choice z a with h' | h' <;> rw [h'] at e
      exacts [e, absurd e hkm.1.ne]
    have hhi : ∀ {z}, min z c = m → z = m := fun {z} e => by
      rcases min_choice z c with h' | h' <;> rw [h'] at e
      exacts [e, absurd e hkm.2.ne']
    refine ⟨k, List.ofFn fun i => M (.inl i), List.ofFn fun i => M (.inr i), hlab, hkm,
      fun k' hk' => huniq k' k hk' (Ioo_subset_Icc_self hkm), ?_, ?_, fun y hy => ?_,
      fun y hy => ?_, fun y hy => ?_, ?_, fun z hz => ?_, fun z hz => ?_, fun y hy => ?_,
      fun y hy => ?_⟩
    · exact (List.map_ofFn ..).trans
        ((congrArg List.ofFn (funext fun i => (hMr (.inl i)).1)).trans (List.ofFn_get _))
    · exact (List.map_ofFn ..).trans
        ((congrArg List.ofFn (funext fun i => (hMr (.inr i)).1)).trans (List.ofFn_get _))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact ⟨(le_max_left _ _).trans (hMr (.inl i)).2.1.le, hhi (hMr (.inl i)).2.2.1⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact ⟨hlo (hMr (.inr i)).2.1, (hMr (.inr i)).2.2.1.ge.trans (min_le_left _ _)⟩
    · rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      · exact ((hMr (.inl i)).2.2.2 m ⟨hkm.1.le, le_rfl⟩).trans (hmeet _)
      · exact ((hMr (.inr i)).2.2.2 m ⟨le_rfl, hkm.2.le⟩).trans (hmeet _)
    · have := hlist ((List.ofFn Sum.inl) ++ List.ofFn Sum.inr)
        (by simp [List.nodup_append, List.nodup_ofFn, Sum.inl_injective, Sum.inr_injective])
        (fun i => by rcases i with i | i <;> simp [List.mem_ofFn])
      simpa [List.map_ofFn, Function.comp_def] using this
    · exact ((hAp m (Ioo_subset_Icc_self hkm)).1 z hz).trans hkU.2.1
    · exact hkU.2.2.trans ((hAp m (Ioo_subset_Icc_self hkm)).2 z hz)
    · have := hord y ⟨hy.1, hy.2.le.trans hkm.2.le⟩ (List.ofFn Sum.inl)
        (by simp only [List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact ⟨hy.1, hy.2.le⟩)
        (List.pairwise_ofFn.2 fun i j h => hb' i j h y hy)
      simpa [List.map_ofFn, Function.comp_def] using this
    · have := hord y ⟨hkm.1.le.trans hy.1.le, hy.2⟩ (List.ofFn Sum.inr)
        (by simp only [List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact ⟨hy.1.le, hy.2⟩)
        (List.pairwise_ofFn.2 fun i j h => ha' i j h y hy)
      simpa [List.map_ofFn, Function.comp_def] using this

/-- The chart of runs of a family that shows a word shows it. -/
theorem IsDrawnWord.isWord_runChart : ∀ {w : List (SlicedTangle.Slice κ Coupon)}
    {l : List (TangleEnd κ)} {a : ℝ}, -1 ≤ a → a < 1 → F.IsDrawnWord s w l a 1 →
    (∀ k, (runChart hfin).hi k ≠ a) →
    (runChart hfin).IsWord (fun i => F.coupon i s) K.label w l a 1 ∧
      (-1 < a → ∀ k, (runChart hfin).lo k ≠ a)
  | [], l, a, ha, ha1, ⟨⟨γ, hγ, hord⟩, hno⟩, hna => by
    have hS : F.IsSlabLayer s a 1 l.get (fun _ => a) (fun _ => 1) γ :=
      { hγ with
        le_lo := fun _ => le_rfl
        lo_lt := fun _ => ha1
        hi_le := fun _ => le_rfl
        apart := fun i j y hy _ e => .inl (by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          exacts [(hord i j h y hy).ne (by rw [e]), (hord j i h y hy).ne (by rw [e])])
        coupon := fun c hc => absurd hc (hno c) }
    obtain ⟨r, hinj, hr, hrange⟩ := hS.exists_strand hR ha1 ha le_rfl hfin
    refine ⟨⟨hno, List.ofFn r, ?_, ⟨List.nodup_ofFn.2 hinj, fun k h₁ h₂ => ?_⟩, fun k hk => ?_,
      fun y hy => ?_⟩, fun ha' k => (hS.ne_boundary hR ha1 ha le_rfl hfin k).2 ha'⟩
    · exact (List.map_ofFn ..).trans
        ((congrArg List.ofFn (funext fun i => (hr i).1)).trans (List.ofFn_get _))
    · refine List.mem_ofFn.2 (hrange k (h₁.lt_of_ne fun e => ?_) (h₂.lt_of_ne' (hna k)))
      obtain ⟨t, ht, hty, -⟩ := ((runEquiv hfin).symm k).exists_param
        (right_mem_Icc.2 ((runEquiv hfin).symm k).lo_lt_hi.le)
      have := (hR.height_mem _ fun hr' => ((runEquiv hfin).symm k).subset_domain hr' ht).2
      rw [← Run.path, hty] at this
      exact this.not_gt (e ▸ (isGraphs_runChart hfin).2 k : (1 : ℝ) < (runChart hfin).hi k)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
      exact ⟨(le_max_left _ _).trans (hr i).2.1.le, (hr i).2.2.1.ge.trans (min_le_left _ _)⟩
    · refine List.pairwise_ofFn.2 fun i j hij => ?_
      rw [(hr i).2.2.2 y hy, (hr j).2.2.2 y hy]
      exact hord i j hij y hy
  | x :: w, l, a, ha, _, ⟨c, hc, hx, hw⟩, hna => by
    obtain ⟨hs, hhi, hlo⟩ := hx.isSlice_runChart hR hfin ha hc.1 hc.2
    obtain ⟨hrest, hloc⟩ := hw.isWord_runChart (ha.trans hc.1.le) hc.2 hhi
    exact ⟨⟨c, hc, hs hna (hloc (ha.trans_lt hc.1)), hrest⟩, hlo⟩

end Canon.Skein.RibbonLevel.Strands.Family

end
